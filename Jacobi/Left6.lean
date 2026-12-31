import Jacobi.Col6

/-!
# The circuit on the side of the degrees (Theorem 6)

The circuit `U_L` acts on the input with the label `k` and the coins `c`. In the branch `1` it does nothing. In the
branch `0` it prepares the main one-hot register with the amplitudes of the cosine-sine part, and the rest with the
amplitudes of the remainder: the class of the degree in the local and the global one-hot registers, and the free digits
in a uniform superposition. We describe the circuit through the rows of its adjoint, from the input onwards.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

namespace T6

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

local notation "Z" => Reg m W C₀ C ιE KQ

attribute [local simp] upd_ne upd_mk upd_one last_ne_castSucc iE loE omE olE ogE datE oneE dq mq lq gq fq bq kq iOf_def jOf_def

/-! ### The controls of the layers -/

/-- The size of the class of degrees of a triple -/
def sizeD (g : TG m C₀ C) : ℕ := m + 1 + g.2.2.2.1 - g.2.1 - C₀

/-- The triples whose class of degrees exists -/
def validL (g : TG m C₀ C) : Prop := (g.2.1 : ℕ) + C₀ ≤ m + 1 + g.2.2.2.1 ∧ sizeD g ≤ m + 1

instance : DecidablePred (validL (m := m) (C₀ := C₀) (C := C)) := fun g => by unfold validL; infer_instance

/-- The class of degrees of a triple -/
def keyLg (g : TG m C₀ C) : Fin (m + 2) × Fin 2 × Fin (2 ^ C) := (Fin.ofNat (m + 2) (sizeD g), g.2.2.2.2.1, g.2.2.2.2.2)

/-- The local index of a triple on the side of the degrees: the sign, the offset and the leading digits of the position -/
def dLg (g : TG m C₀ C) : TL C₀ C := (g.1, g.2.2.2.1, g.2.2.1)

/-- The key of the main one-hot register: the branch and the class of the degree -/
def keyL1 (y : Bits Z) : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) := (brOf y, clD C (jOf y))

/-- The key of the local one-hot register: the branch, `[OM = 0]` and the class of the degree -/
def keyL2 (y : Bits Z) : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) := (brOf y, omz y, clD C (jOf y))

/-- The class of the degree -/
def keyLP (y : Bits Z) : Fin (m + 2) × Fin 2 × Fin (2 ^ C) := clD C (jOf y)

/-- The digit `u` of the smallest degree in the class of a triple -/
def patL (g : TG m C₀ C) (u : Fin (m + 1)) : Fin 2 :=
  Fin.ofNat 2 (canD C (sizeD g, g.2.2.2.2.1.val, g.2.2.2.2.2.val) / 2 ^ (u : ℕ))

/-- The free digits of the class of degrees of a triple -/
def freeL (g : TG m C₀ C) (u : Fin (m + 1)) : Prop := 1 ≤ (u : ℕ) ∧ (u : ℕ) + C < sizeD g

instance (u : Fin (m + 1)) : DecidablePred (freeL (C₀ := C₀) (C := C) · u) := fun g => by unfold freeL; infer_instance

def G3 (g : TG m C₀ C) (y : Bits Z) : Fin 2 := if validL g then ind keyLP (keyLg g) y * y (lq (dLg g)) else 0
def G4 (d : TL C₀ C) (y : Bits Z) : Fin 2 :=
  ∑ g ∈ univ.filter (fun g => validL g ∧ dLg g = d), ind keyLP (keyLg g) y * y (gq g)
def G5 (u : Fin (m + 1)) (y : Bits Z) : Fin 2 := ∑ g, y (gq g) * patL g u
def G6 (u : Fin (m + 1)) (y : Bits Z) : Fin 2 := ∑ g ∈ univ.filter (freeL · u), y (gq g)
def G8 (_ : Fin 1) (y : Bits Z) : Fin 2 := mainOf y * slotOf y * loz y

/-! ### The controls do not depend on the targets -/

lemma hkeyL1 (v : Bits (TM ιE)) (y : Bits Z) : keyL1 (upd (omE m W C₀ C ιE KQ) v y) = keyL1 y := by
  simp [keyL1, brOf]

lemma hkeyL2 (v : Bits (TL C₀ C)) (y : Bits Z) : keyL2 (upd (olE m W C₀ C ιE KQ) v y) = keyL2 y := by
  simp [keyL2, brOf, omz]

lemma hkeyLP_og (v : Bits (TG m C₀ C)) (y : Bits Z) : keyLP (upd (ogE m W C₀ C ιE KQ) v y) = keyLP y := by
  simp [keyLP]

lemma hkeyLP_ol (v : Bits (TL C₀ C)) (y : Bits Z) : keyLP (upd (olE m W C₀ C ιE KQ) v y) = keyLP y := by
  simp [keyLP]

lemma hG3 (g : TG m C₀ C) (v : Bits (TG m C₀ C)) (y : Bits Z) : G3 g (upd (ogE m W C₀ C ιE KQ) v y) = G3 g y := by
  simp only [G3, ind, hkeyLP_og]; simp

lemma hG4 (d : TL C₀ C) (v : Bits (TL C₀ C)) (y : Bits Z) : G4 d (upd (olE m W C₀ C ιE KQ) v y) = G4 d y := by
  simp only [G4, ind, hkeyLP_ol]; simp

lemma hG5 (u : Fin (m + 1)) (v : Bits (Fin (m + 1))) (y : Bits Z) : G5 u (upd (loE m W C₀ C ιE KQ) v y) = G5 u y := by
  simp [G5]

lemma hG6 (u : Fin (m + 1)) (v : Bits (Fin (m + 1))) (y : Bits Z) : G6 u (upd (loE m W C₀ C ιE KQ) v y) = G6 u y := by
  simp [G6]

lemma hG8 (t : Fin 1) (v : Bits (Fin 1)) (y : Bits Z) : G8 t (upd (oneE m W C₀ C ιE KQ (fq 1)) v y) = G8 t y := by
  simp [G8, mainOf, slotOf, loz]

/-! ### The costs of the controls -/

section Costs

/-- The indicators of the class of the degree -/
lemma comp_ind_jOf : Comp (wires Z) ((m + 1) * 3 + (m + 1 + 1) * 2 * 2 ^ C * (3 * C + 8))
    (Set.range (ind fun y : Bits Z => clD C (jOf y))) :=
  comp_clD C hcZ (l := jOf) fun _ => wire _

lemma comp_keyL1 : Comp (wires Z) (2 + ((m + 1) * 3 + (m + 1 + 1) * 2 * 2 ^ C * (3 * C + 8)) +
    Fintype.card (Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))))
    (Set.range (ind (keyL1 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)))) :=
  comp_ind_pair hcZ (comp_ind_q bq) comp_ind_jOf

lemma comp_keyL2 : Comp (wires Z) (2 + (Fintype.card (TM ιE) + 2 + ((m + 1) * 3 + (m + 1 + 1) * 2 * 2 ^ C * (3 * C + 8)) +
      Fintype.card (Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)))) + Fintype.card (Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))))
    (Set.range (ind (keyL2 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)))) :=
  comp_ind_pair hcZ (comp_ind_q bq) (comp_ind_pair hcZ comp_ind_omz comp_ind_jOf)

lemma comp_G3 : Comp (wires Z) (((m + 1) * 3 + (m + 1 + 1) * 2 * 2 ^ C * (3 * C + 8)) + Fintype.card (TG m C₀ C))
    (Set.range (G3 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  refine comp_ind_jOf.bind fun F' hF hG => ?_
  have h := Comp.range (F := F') (k := 1) (f := G3 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)) fun g => by
    by_cases hv : validL g
    · have e : G3 (W := W) (ιE := ιE) (KQ := KQ) g = fun y => ind keyLP (keyLg g) y * y (lq (dLg g)) := funext fun y => by simp [G3, hv]
      rw [e]; exact step_mul (hcZ.mono hF) (hG ⟨keyLg g, rfl⟩) (hF (wire (lq (dLg g))))
    · have e : G3 (W := W) (ιE := ιE) (KQ := KQ) g = fun _ => 0 := funext fun y => by simp [G3, hv]
      rw [e]; exact (Comp.var (hcZ.mono hF).1).mono subset_rfl (Nat.zero_le _) subset_rfl
  rwa [mul_one] at h

lemma comp_G4 : Comp (wires Z) (((m + 1) * 3 + (m + 1 + 1) * 2 * 2 ^ C * (3 * C + 8)) +
    (Fintype.card (TG m C₀ C) + Fintype.card (TG m C₀ C))) (Set.range (G4 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  refine comp_ind_jOf.bind fun F' hF hG => ?_
  have h1 : Comp F' (Fintype.card (TG m C₀ C) * 1) (Set.range fun g (y : Bits Z) => ind keyLP (keyLg g) y * y (gq g)) :=
    Comp.range fun g => step_mul (hcZ.mono hF) (hG ⟨keyLg g, rfl⟩) (hF (wire (gq g)))
  rw [mul_one] at h1
  refine h1.bind fun F'' hF' hG' => ?_
  have h2 := comp_family (F := F'') (G4 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))
    (fun d => (univ.filter (fun g : TG m C₀ C => validL g ∧ dLg g = d)).card) fun d =>
      comp_sum_set (hcZ.mono (hF.trans hF')) (fun g (y : Bits Z) => ind keyLP (keyLg g) y * y (gq g)) _ fun g _ => hG' ⟨g, rfl⟩
  refine h2.mono subset_rfl ?_ subset_rfl
  calc ∑ d, (univ.filter (fun g : TG m C₀ C => validL g ∧ dLg g = d)).card ≤ ∑ d, (univ.filter (fun g : TG m C₀ C => dLg g = d)).card :=
        sum_le_sum fun d _ => card_le_card fun g hg => by simp only [mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.2⟩
    _ = Fintype.card (TG m C₀ C) := by
        rw [← card_eq_sum_card_fiberwise fun (g : TG m C₀ C) _ => mem_coe.2 (mem_univ (dLg g)), card_univ]

lemma G5_eq (u : Fin (m + 1)) :
    G5 (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) u = fun y => ∑ g ∈ univ.filter (patL · u = 1), y (gq g) := by
  funext y
  rw [G5, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  rcases two (patL g u) with h | h <;> simp [h]

/-- The smallest degree of a class has at most `C + 1` digits `1`. -/
lemma card_patL (g : TG m C₀ C) : (univ.filter (patL g · = 1)).card ≤ C + 1 := by
  set s := sizeD g
  set a := s - C
  set b := g.2.2.2.2.1.val
  set t := g.2.2.2.2.2.val
  have ht : t < 2 ^ C := g.2.2.2.2.2.2
  have hb : b < 2 := g.2.2.2.2.1.2
  have key : ∀ u : Fin (m + 1), patL g u = 1 → (u : ℕ) = 0 ∨ (a ≤ u ∧ (u : ℕ) < a + C) := by
    intro u hu
    rw [patL, Fin.ext_iff, Fin.val_ofNat, Fin.val_one] at hu
    change canD C (s, b, t) / 2 ^ (u : ℕ) % 2 = 1 at hu
    rcases Nat.eq_zero_or_pos (u : ℕ) with h0 | hpos
    · exact .inl h0
    right
    by_contra hc
    unfold canD at hu
    split_ifs at hu with hs <;> dsimp only at hu hs
    · -- the class is a single degree with fewer than `C + 1` digits
      have h1 : a = 0 := by simp only [a]; omega
      have h2 : t / 2 ^ (u : ℕ) = 0 := Nat.div_eq_of_lt (ht.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp only [h2] at hu; omega
    · rw [show s - C = a from rfl] at hu
      have hlt : t * 2 ^ a + b < 2 ^ (a + C) := by
        have : t * 2 ^ a + b < (t + 1) * 2 ^ a := by
          have : 2 ≤ 2 ^ a := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by simp only [a]; omega)
          nlinarith
        calc _ < (t + 1) * 2 ^ a := this
          _ ≤ 2 ^ C * 2 ^ a := Nat.mul_le_mul_right _ ht
          _ = _ := by rw [pow_add, mul_comm]
      rcases lt_or_ge (u : ℕ) a with h1 | h1
      · -- below the leading digits, only the digit `0` is set
        have : (t * 2 ^ a + b) / 2 ^ (u : ℕ) % 2 = 0 := by
          rw [show a = (a - u) + u by omega, pow_add, ← mul_assoc, Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity),
            Nat.div_eq_of_lt (by
              calc b < 2 := hb
                _ ≤ 2 ^ (u : ℕ) := by calc 2 = 2 ^ 1 := by norm_num
                                            _ ≤ 2 ^ (u : ℕ) := Nat.pow_le_pow_right (by norm_num) hpos), zero_add]
          rw [show a - u = (a - u - 1) + 1 by omega, pow_succ, ← mul_assoc, Nat.mul_mod_left]
        omega
      · have : (t * 2 ^ a + b) / 2 ^ (u : ℕ) = 0 :=
          Nat.div_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
        omega
  have hsub : univ.filter (patL g · = 1) ⊆ {0} ∪ (univ.filter fun u : Fin (m + 1) => a ≤ u ∧ (u : ℕ) < a + C) := by
    intro u hu
    rw [mem_filter] at hu
    rw [mem_union, mem_singleton, mem_filter]
    rcases key u hu.2 with h | h
    · exact .inl (Fin.ext h)
    · exact .inr ⟨mem_univ _, h⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton, add_comm]
  refine Nat.add_le_add_right ?_ 1
  have : (univ.filter fun u : Fin (m + 1) => a ≤ u ∧ (u : ℕ) < a + C).card ≤ (range C).card :=
    card_le_card_of_injOn (fun u => (u : ℕ) - a) (fun u hu => by simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu; simp; omega)
      (fun u hu u' hu' h => by simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu hu'; exact Fin.ext (by simp at h; omega))
  simpa using this

lemma comp_G5 : Comp (wires Z) ((C + 1) * Fintype.card (TG m C₀ C)) (Set.range (G5 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  have h := comp_family (F := wires Z) (G5 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)) (fun u => (univ.filter (patL · u = 1)).card)
    fun u => by rw [G5_eq]; exact comp_sum_set hcZ _ _ fun g _ => wire (gq g)
  refine h.mono subset_rfl ?_ subset_rfl
  calc ∑ u, (univ.filter (patL · u = 1)).card = ∑ u : Fin (m + 1), ∑ g : TG m C₀ C, if patL g u = 1 then 1 else 0 := by simp [sum_boole]
    _ = ∑ g : TG m C₀ C, (univ.filter (patL g · = 1)).card := by rw [sum_comm]; simp [sum_boole]
    _ ≤ ∑ _g : TG m C₀ C, (C + 1) := sum_le_sum fun g _ => card_patL g
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- The sum of the global qubits whose class of degrees has size at least `s` -/
def geD (s : ℕ) (y : Bits Z) : Fin 2 := ∑ g ∈ univ.filter (fun g : TG m C₀ C => s ≤ sizeD g), y (gq g)

lemma G6_eq (u : Fin (m + 1)) : G6 (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) u =
    if 1 ≤ (u : ℕ) then geD ((u : ℕ) + C + 1) else fun _ => 0 := by
  funext y
  split_ifs with h
  · simp only [G6, geD, freeL, h, true_and]; congr 1
  · refine sum_eq_zero fun g hg => ?_
    rw [mem_filter] at hg; exact absurd hg.2.1 h

lemma geD_succ (s : ℕ) (y : Bits Z) : geD s y = geD (s + 1) y + ∑ g ∈ univ.filter (fun g : TG m C₀ C => sizeD g = s), y (gq g) := by
  rw [geD, geD, ← sum_union]
  · congr 1; ext g; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · exact disjoint_filter.2 fun g _ h1 h2 => by omega

lemma sizeD_le (g : TG m C₀ C) : sizeD g ≤ m + 1 + 2 * C₀ := by
  have := g.2.2.2.1.2; unfold sizeD; omega

lemma geD_large {s : ℕ} (hs : m + 2 + 2 * C₀ ≤ s) : geD (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) s = fun _ => 0 := by
  funext y
  refine sum_eq_zero fun g hg => ?_
  rw [mem_filter] at hg
  exact absurd hg.2 (by have := sizeD_le g; omega)

/-- The number of triples with a given size `s ≥ 1` of the class of degrees -/
lemma card_sizeD {s : ℕ} (hs : 1 ≤ s) : (univ.filter fun g : TG m C₀ C => sizeD g = s).card ≤
    Fintype.card (Fin 2 × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)) := by
  rw [← card_univ]
  exact card_le_card_of_injOn (fun g => (g.1, g.2.2)) (fun _ _ => mem_coe.2 (mem_univ _)) fun g hg g' hg' h => by
    have hg1 : sizeD g = s := by simpa using hg
    have hg2 : sizeD g' = s := by simpa using hg'
    simp only [sizeD] at hg1 hg2
    simp only [Prod.mk.injEq] at h
    have h1 : (g.2.2.2.1 : ℕ) = g'.2.2.2.1 := congrArg (fun x => (x.2.1 : ℕ)) h.2
    exact Prod.ext h.1 (Prod.ext (Fin.ext (by omega)) h.2)

lemma comp_G6 : Comp (wires Z) ((m + 2 + 2 * C₀) * (Fintype.card (Fin 2 × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)) + 1))
    (Set.range (G6 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  set M := m + 2 + 2 * C₀
  have h := Comp.loop (F := wires Z) (k := Fintype.card (Fin 2 × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)) + 1)
    (f := fun i => geD (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) (M - i)) M fun i hi G hG hG' => by
    rcases i with _ | i
    · rw [Nat.sub_zero, geD_large le_rfl]; exact (Comp.var (hG hcZ.1)).mono subset_rfl (Nat.zero_le _) subset_rfl
    · have e : (fun y => geD (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) (M - (i + 1)) y) =
          fun y => geD (M - i) y + ∑ g ∈ univ.filter (fun g : TG m C₀ C => sizeD g = M - (i + 1)), y (gq g) := by
        funext y; rw [geD_succ, show M - (i + 1) + 1 = M - i by omega]
      rw [show geD (M - (i + 1)) = fun y => geD (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) (M - (i + 1)) y from rfl, e]
      exact (Comp.add (hcZ.mono hG) (.var (hG' i (by omega)))
        ((comp_sum_set (hcZ.mono hG) (fun g (y : Bits Z) => y (gq g)) _ fun g _ => hG (wire _)).mono subset_rfl
          (card_sizeD (by omega)) subset_rfl)).mono subset_rfl (by omega) subset_rfl
  refine (h.trans (Comp.of_subset (k := 0) (G := Set.range (G6 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) ?_)).mono
    subset_rfl (by omega) Set.subset_union_right
  rintro _ ⟨u, rfl⟩
  rw [G6_eq]
  split_ifs with hu
  · rcases le_or_gt ((u : ℕ) + C + 1) M with h1 | h1
    · exact .inr ⟨M - (u + C + 1), by omega, by rw [show M - (M - (u + C + 1)) = u + C + 1 by omega]⟩
    · rw [geD_large h1.le]; exact .inl hcZ.1
  · exact .inl hcZ.1

lemma comp_G8 : Comp (wires Z) (Fintype.card (Fin 2 × ιE) + (m + 1) + 2)
    (Set.range (G8 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) :=
  ((comp_mainOf.mul hcZ (.var (wire slotQ))).mul hcZ comp_loz).mono subset_rfl (by omega) (by rintro _ ⟨u, rfl⟩; rfl)

end Costs

/-! ### The circuit -/

section Circuit

/-- The qubits that the circuit on the side of the degrees changes -/
def SL : Set Z := Set.range (datE m W C₀ C ιE KQ) ∪ Set.range (omE m W C₀ C ιE KQ) ∪ Set.range (olE m W C₀ C ιE KQ) ∪
  Set.range (ogE m W C₀ C ιE KQ) ∪ {fq 1}

variable (m W C₀ C ιE KQ) in
/-- The layers of the circuit on the side of the degrees, with the rules for the rows of products with their adjoints -/
structure LL (A : unitaryGroup (Fin 2) ℂ) (aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ)
    (wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ) (sg : Bits Z → ℕ) where
  (L1 L2 L3 L4 L5 L6 L7 L8 L9 : Matrix (Bits Z) (Bits Z) ℂ)
  r1 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z (y : Bits Z), y ∘ omE m W C₀ C ιE KQ = 0 → (L1ᴴ * B) y z =
    (∑ c, (aL (keyL1 y) c : ℂ) * B (upd (omE m W C₀ C ιE KQ) (ohT c) y) z) + (√(1 - ∑ c, aL (keyL1 y) c ^ 2) : ℂ) * B y z
  r2 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z (y : Bits Z), y ∘ olE m W C₀ C ιE KQ = 0 → (L2ᴴ * B) y z =
    (∑ d, (wL (keyL2 y) d : ℂ) * B (upd (olE m W C₀ C ιE KQ) (ohT d) y) z) + (√(1 - ∑ d, wL (keyL2 y) d ^ 2) : ℂ) * B y z
  r3 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L3ᴴ * B) y z = B (upd (ogE m W C₀ C ιE KQ) (fun t => y (ogE m W C₀ C ιE KQ t) + G3 t y) y) z
  r4 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L4ᴴ * B) y z = B (upd (olE m W C₀ C ιE KQ) (fun t => y (olE m W C₀ C ιE KQ t) + G4 t y) y) z
  r5 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L5ᴴ * B) y z = B (upd (loE m W C₀ C ιE KQ) (fun t => y (loE m W C₀ C ιE KQ t) + G5 t y) y) z
  r6 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L6ᴴ * B) y z = ∑ v : Bits (Fin (m + 1)),
    (∏ t, cond A (G6 t y) (y (loE m W C₀ C ιE KQ t)) (v t)) * B (upd (loE m W C₀ C ιE KQ) v y) z
  r7 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L7ᴴ * B) y z =
    B (upd (oneE m W C₀ C ιE KQ slotQ) (fun t => y (oneE m W C₀ C ιE KQ slotQ t) + F10 t y) y) z
  r8 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L8ᴴ * B) y z =
    B (upd (oneE m W C₀ C ιE KQ (fq 1)) (fun t => y (oneE m W C₀ C ιE KQ (fq 1) t) + G8 t y) y) z
  r9 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L9ᴴ * B) y z = (-1) ^ sg y * B y z
  o1 : Only (Set.range (omE m W C₀ C ιE KQ)) L1
  o2 : Only (Set.range (olE m W C₀ C ιE KQ)) L2
  o3 : Only (Set.range (ogE m W C₀ C ιE KQ)) L3
  o4 : Only (Set.range (olE m W C₀ C ιE KQ)) L4
  o5 : Only (Set.range (loE m W C₀ C ιE KQ)) L5
  o6 : Only (Set.range (loE m W C₀ C ιE KQ)) L6
  o7 : Only (Set.range (oneE m W C₀ C ιE KQ slotQ)) L7
  o8 : Only (Set.range (oneE m W C₀ C ιE KQ (fq 1))) L8
  o9 : ∀ S, Only S L9

variable {A : unitaryGroup (Fin 2) ℂ} {aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ}
  {wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ} {sg : Bits (Reg m W C₀ C ιE KQ) → ℕ}

namespace LL

/-- The circuit -/
def circ (U : LL m W C₀ C ιE KQ A aL wL sg) : Matrix (Bits Z) (Bits Z) ℂ :=
  U.L9 * (U.L8 * (U.L7 * (U.L6 * (U.L5 * (U.L4 * (U.L3 * (U.L2 * U.L1)))))))

lemma only (U : LL m W C₀ C ιE KQ A aL wL sg) : Only SL U.circ := by
  have hD (r : Set Z) (h : r ⊆ Set.range (datE m W C₀ C ιE KQ)) : r ⊆ SL := fun q hq => .inl (.inl (.inl (.inl (h hq))))
  refine (U.o9 _).mul ((U.o8.mono ?_).mul ((U.o7.mono (hD _ ?_)).mul ((U.o6.mono (hD _ ?_)).mul ((U.o5.mono (hD _ ?_)).mul
    ((U.o4.mono ?_).mul ((U.o3.mono ?_).mul ((U.o2.mono ?_).mul (U.o1.mono ?_))))))))
  all_goals first
    | (rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)
    | (rintro _ ⟨t, rfl⟩; exact .inr rfl)
    | (rintro _ ⟨t, rfl⟩; exact .inl (.inr ⟨t, rfl⟩))
    | (rintro _ ⟨t, rfl⟩; exact .inl (.inl (.inr ⟨t, rfl⟩)))
    | (rintro _ ⟨t, rfl⟩; exact .inl (.inl (.inl (.inr ⟨t, rfl⟩))))

end LL

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- **The circuit on the side of the degrees** with its gate count -/
theorem exists_LL (hA : IsHad A) (haL : ∀ κ, ∑ c, aL κ c ^ 2 ≤ 1) (hwL : ∀ κ, ∑ d, wL κ d ^ 2 ≤ 1) {T : Type} [Fintype T]
    (Fs : T → Bits Z → Fin 2) {ks : ℕ} (hcs : Comp (wires Z) ks (Set.range Fs)) :
    ∃ U : LL m W C₀ C ιE KQ A aL wL fun y => ∑ t, (Fs t y : ℕ), Exact (m + 2) U.circ 0
      ((8 * (10 ^ 7 * ((m + 1) * QR C₀ C ιE)) + 100 * Fintype.card KQ + (2 * (1 + 6 * ks) + 3 * Fintype.card T) : ℕ) : ℝ)
        (WRb m C₀ C ιE KQ ks) := by
  obtain ⟨L1, e1, o1, -, r1⟩ := exists_ohT (m := m + 2) (omE m W C₀ C ιE KQ) keyL1 hkeyL1 comp_keyL1 aL haL
  obtain ⟨L2, e2, o2, -, r2⟩ := exists_ohT (m := m + 2) (olE m W C₀ C ιE KQ) keyL2 hkeyL2 comp_keyL2 wL hwL
  obtain ⟨L3, e3, o3, r3⟩ := exists_xorT (m := m + 2) (ogE m W C₀ C ιE KQ) G3 hG3 comp_G3
  obtain ⟨L4, e4, o4, r4⟩ := exists_xorT (m := m + 2) (olE m W C₀ C ιE KQ) G4 hG4 comp_G4
  obtain ⟨L5, e5, o5, r5⟩ := exists_xorT (m := m + 2) (loE m W C₀ C ιE KQ) G5 hG5 comp_G5
  obtain ⟨L6, e6, o6, s6, r6⟩ := exists_had (m := m + 2) hA (loE m W C₀ C ιE KQ) G6 hG6 comp_G6
  obtain ⟨L7, e7, o7, r7⟩ := exists_xorT (m := m + 2) (oneE m W C₀ C ιE KQ slotQ) F10 hF10 comp_F10
  obtain ⟨L8, e8, o8, r8⟩ := exists_xorT (m := m + 2) (oneE m W C₀ C ιE KQ (fq 1)) G8 hG8 comp_G8
  obtain ⟨L9, e9, o9, s9, r9⟩ := exists_signT (m := m + 2) Fs hcs
  have s3 := xor_selfAdjoint hG3 r3
  have s4 := xor_selfAdjoint hG4 r4
  have s5 := xor_selfAdjoint hG5 r5
  have s7 := xor_selfAdjoint hF10 r7
  have s8 := xor_selfAdjoint hG8 r8
  refine ⟨⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, r1, r2, fun B y z => by rw [s3]; exact r3 B y z,
    fun B y z => by rw [s4]; exact r4 B y z, fun B y z => by rw [s5]; exact r5 B y z, fun B y z => by rw [s6]; exact r6 B y z,
    fun B y z => by rw [s7]; exact r7 B y z, fun B y z => by rw [s8]; exact r8 B y z, fun B y z => by rw [s9]; exact r9 B y z,
    o1, o2, o3, o4, o5, o6, o7, o8, o9⟩, ?_⟩
  have E1 := e1.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E2 := e2.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E3 := e3.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E4 := e4.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E5 := e5.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E6 := e6.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E7 := e7.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) + 100 * Fintype.card KQ : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks)
    (Nat.cast_le.2 (by costb)) (by costb)
  have E8 := e8.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E9 := e9.mono (g' := ((2 * (1 + 6 * ks) + 3 * Fintype.card T : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) le_rfl (by unfold WRb; omega)
  refine (((((((((E1.mul E2).mul E3).mul E4).mul E5).mul E6).mul E7).mul E8).mul E9).mono ?_ le_rfl)
  push_cast
  linarith

end Circuit

end T6

end Jacobi
