import Jacobi.Reg6

/-!
# The circuit on the side of the positions (Theorem 6)

The circuit `U_R` acts on the input `zst j c`. In the branch `1` it does nothing. In the branch `0` it prepares the main
one-hot register with the amplitudes of the cosine-sine part, and the rest with the amplitudes of the remainder: the sign of
the label in the top digit, the class of the position in the local and the global one-hot registers, and the free digits
in a uniform superposition.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

/-! ### Rules for states with updated registers -/

section Upd

variable {Z R : Type*}

lemma upd_ne {r : R ↪ Z} (v : Bits R) (y : Bits Z) (q : Z) (h : ∀ a, r a ≠ q) : upd r v y q = y q := upd_apply_of h v y

lemma upd_mk {f : R → Z} {hf : Function.Injective f} (v : Bits R) (y : Bits Z) (a : R) : upd ⟨f, hf⟩ v y (f a) = v a :=
  upd_apply ⟨f, hf⟩ v y a

lemma upd_one {q : Z} {hf : Function.Injective fun _ : Fin 1 => q} (v : Bits (Fin 1)) (y : Bits Z) : upd ⟨fun _ => q, hf⟩ v y q = v 0 :=
  upd_apply ⟨fun _ => q, hf⟩ v y 0

lemma last_ne_castSucc {n : ℕ} (i : Fin n) : Fin.last n ≠ i.castSucc := (Fin.castSucc_ne_last i).symm

end Upd

/-! ### Layers that do nothing on a column -/

section Pass

variable {Z R : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]

lemma xor_pass {d : R ↪ Z} {F : R → Bits Z → Fin 2} (hF : ∀ t v y, F t (upd d v y) = F t y) {K B : Matrix (Bits Z) (Bits Z) ℂ}
    (hK : ∀ y z, (K * B) y z = B (upd d (fun t => y (d t) + F t y) y) z) {z : Bits Z} (hB : ∀ x, B x z ≠ 0 → ∀ t, F t x = 0)
    (y : Bits Z) : (K * B) y z = B y z := by
  rw [hK]
  by_cases h : ∀ t, F t y = 0
  · simp only [h, add_zero]; exact congrArg (B · z) (upd_self d y)
  · push Not at h
    obtain ⟨t, ht⟩ := h
    rw [show B y z = 0 from by_contra fun h' => ht (hB y h' t)]
    by_contra h'
    exact ht ((hF t _ y).symm.trans (hB _ h' t))

lemma had_pass {s : ℕ} {A : unitaryGroup (Fin 2) ℂ} {d : Fin s ↪ Z} {F : Fin s → Bits Z → Fin 2} (hF : ∀ t v y, F t (upd d v y) = F t y)
    {K B : Matrix (Bits Z) (Bits Z) ℂ} (hK : ∀ y z, (K * B) y z = ∑ v : Bits (Fin s), (∏ t, cond A (F t y) (y (d t)) (v t)) * B (upd d v y) z)
    {z : Bits Z} (hB : ∀ x, B x z ≠ 0 → ∀ t, F t x = 0) (y : Bits Z) : (K * B) y z = B y z := by
  rw [hK]
  by_cases h : ∀ t, F t y = 0
  · simp only [h]; exact sum_had_zero d B y z
  · push Not at h
    obtain ⟨t, ht⟩ := h
    rw [show B y z = 0 from by_contra fun h' => ht (hB y h' t)]
    refine sum_eq_zero fun v _ => ?_
    rw [show B (upd d v y) z = 0 from by_contra fun h' => ht ((hF t v y).symm.trans (hB _ h' t)), mul_zero]

lemma oh_pass {T K : Type*} [Fintype T] [DecidableEq T] {o : T ↪ Z} {key : Bits Z → K} (hkey : ∀ v y, key (upd o v y) = key y)
    {v : K → T → ℝ} {U B : Matrix (Bits Z) (Bits Z) ℂ} {z : Bits Z}
    (hU : (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
      ((∑ c, if y ∘ o = ohT c then (v (key y) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) else 0) *
        B (upd o 0 y) z)
    (hB : ∀ x, B x z ≠ 0 → x ∘ o = 0 ∧ v (key x) = 0) (y : Bits Z) : (U * B) y z = B y z := by
  rw [hU fun x hx => (hB x hx).1]
  by_cases hy : y ∘ o = 0
  · have h1 : upd o 0 y = y := by rw [← hy, upd_self]
    rw [h1, ite_eq_left hy]
    have h2 : ∀ c, y ∘ o ≠ ohT c := fun c h => by have := congrFun h c; rw [hy] at this; simp at this
    simp only [h2, ite_false, sum_const_zero, zero_add]
    by_cases hz : B y z = 0
    · rw [hz, mul_zero]
    · simp [(hB y hz).2]
  · rw [show B y z = 0 from by_contra fun h' => hy (hB y h').1, ite_eq_right hy, add_zero]
    by_cases hz : B (upd o 0 y) z = 0
    · rw [hz, mul_zero]
    · have h2 := (hB _ hz).2
      rw [hkey] at h2
      simp [h2]

lemma sign_pass {T : Type*} [Fintype T] {F : T → Bits Z → Fin 2} {K B : Matrix (Bits Z) (Bits Z) ℂ}
    (hK : ∀ y z, (K * B) y z = (-1) ^ (∑ t, (F t y : ℕ)) * B y z) {z : Bits Z} (hB : ∀ x, B x z ≠ 0 → ∀ t, F t x = 0) (y : Bits Z) :
    (K * B) y z = B y z := by
  rw [hK]
  by_cases hz : B y z = 0
  · rw [hz, mul_zero]
  · simp [hB y hz]

/-- A layer of controlled NOT gates is its own adjoint. -/
lemma xor_selfAdjoint {d : R ↪ Z} {F : R → Bits Z → Fin 2} (hF : ∀ t v y, F t (upd d v y) = F t y) {K : Matrix (Bits Z) (Bits Z) ℂ}
    (hK : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (K * B) y z = B (upd d (fun t => y (d t) + F t y) y) z) : Kᴴ = K := by
  have hK1 (y z : Bits Z) : K y z = if upd d (fun t => y (d t) + F t y) y = z then 1 else 0 := by
    rw [← Matrix.mul_one K, hK, Matrix.one_apply]
  have key (y z : Bits Z) (h : upd d (fun t => y (d t) + F t y) y = z) : upd d (fun t => z (d t) + F t z) z = y := by
    subst h
    have e : (fun t => upd d (fun t => y (d t) + F t y) y (d t) + F t (upd d (fun t => y (d t) + F t y) y)) = y ∘ d := by
      funext t; rw [upd_apply, hF, add_assoc, two_add, add_zero]; rfl
    rw [e, upd_upd, upd_self]
  ext y z
  rw [conjTranspose_apply, hK1, hK1]
  by_cases h : upd d (fun t => z (d t) + F t z) z = y
  · rw [ite_eq_left h, ite_eq_left (key z y h), star_one]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (key y z h'), star_zero]

end Pass

/-! ### Layers of signs indexed by a finite type -/

section SignT

variable {Z T : Type*} [Fintype Z] [DecidableEq Z] [Fintype T] {m k : ℕ}

theorem exists_signT (F : T → Bits Z → Fin 2) (hc : Comp (wires Z) k (Set.range F)) :
    ∃ K : Matrix (Bits Z) (Bits Z) ℂ, Exact m K 0 (2 * (1 + 6 * k) + 3 * Fintype.card T : ℕ) (2 + k) ∧ (∀ S, Only S K) ∧ Kᴴ = K ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (K * B) y z = (-1) ^ (∑ t, (F t y : ℕ)) * B y z := by
  set e := Fintype.equivFin T
  obtain ⟨K, h1, h2, h3, h4⟩ := exists_sign (m := m) (fun i => F (e.symm i))
    (hc.mono subset_rfl le_rfl (Set.range_subset_iff.2 fun i => ⟨_, rfl⟩))
  refine ⟨K, h1, h2, h3, fun B y z => ?_⟩
  rw [h4, e.symm.sum_comp fun t => (F t y : ℕ)]

end SignT

namespace T6

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

local notation "Z" => Reg m W C₀ C ιE KQ

instance decReg : DecidableEq Z :=
  have : DecidableEq (TM ιE ⊕ (TL C₀ C ⊕ (TG m C₀ C ⊕ Fin 2))) := @instDecidableEqSum _ _ inferInstance inferInstance
  @instDecidableEqSum _ _ (@instDecidableEqSum _ _ inferInstance this) inferInstance

attribute [local simp] upd_ne upd_mk upd_one last_ne_castSucc iE loE omE olE ogE datE oneE dq mq lq gq fq bq kq

lemma iOf_def (y : Bits Z) : iOf y = fun u => y (dq u.castSucc.castSucc) := rfl
lemma jOf_def (y : Bits Z) : jOf y = fun u => y (dq u.castSucc) := rfl

attribute [local simp] iOf_def jOf_def

/-! ### The controls of the layers -/

/-- The slot qubit -/
def slotQ : Z := dq (Fin.last (m + 1))
/-- The top digit of the label -/
def topQ : Z := dq (Fin.last m).castSucc

/-- Branch `0` and `OM = 0` -/
def ctl0 (y : Bits Z) : Fin 2 := (1 + brOf y) * omz y

/-- The key of the main one-hot register: branch, top digit, class of the unfolded label -/
def keyR1 (y : Bits Z) : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) := (brOf y, topOf y, clP C (unf (jOf y)))

/-- The key of the local one-hot register: branch, `[OM = 0]`, sign, class of the position -/
def keyR4 (y : Bits Z) : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) := (brOf y, omz y, topOf y, clP C (iOf y))

/-- The sign and the class of the position -/
def keyRP (y : Bits Z) : Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) := (topOf y, clP C (iOf y))

/-- The sign and the class of positions of a triple -/
def keyRg (g : TG m C₀ C) : Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) := (g.1, (g.2.1, g.2.2.1))

/-- The local index of a triple on the side of the positions -/
def dRg (g : TG m C₀ C) : TL C₀ C := (g.2.2.2.2.1, g.2.2.2.1, g.2.2.2.2.2)

/-- The digit `u` of the smallest label of the class of positions of a triple, with the sign as the top digit -/
def patR (g : TG m C₀ C) (u : Fin (m + 1)) : Fin 2 :=
  if (u : ℕ) = m then g.1 else Fin.ofNat 2 (g.2.2.1.val * 2 ^ (g.2.1.val - C) / 2 ^ (u : ℕ))

def F2 (_ : Fin m) (y : Bits Z) : Fin 2 := ctl0 y * topOf y
def F3 (_ : Fin 1) (y : Bits Z) : Fin 2 := ctl0 y
def F5a (g : TG m C₀ C) (y : Bits Z) : Fin 2 := ind keyRP (keyRg g) y * y (lq (dRg g))
def F5b (d : TL C₀ C) (y : Bits Z) : Fin 2 := ∑ g ∈ univ.filter (dRg · = d), ind keyRP (keyRg g) y * y (gq g)
def F6 (u : Fin (m + 1)) (y : Bits Z) : Fin 2 := ∑ g, y (gq g) * patR g u
def F7 (u : Fin m) (y : Bits Z) : Fin 2 := ∑ g ∈ univ.filter (fun g : TG m C₀ C => (u : ℕ) + C < g.2.1), y (gq g)
def F8 (_ : Fin 1) (y : Bits Z) : Fin 2 := (1 + brOf y) * omz y * (1 + ogn y * loz y)
def F9 (_ : Fin (m + 1)) (y : Bits Z) : Fin 2 := ogn y
def F10 (_ : Fin 1) (y : Bits Z) : Fin 2 := sOM y + w0 y * mainOf y

/-! ### The controls do not depend on the targets -/

lemma hF2 (u : Fin m) (v : Bits (Fin m)) (y : Bits Z) : F2 u (upd (iE m W C₀ C ιE KQ) v y) = F2 u y := by
  simp [F2, ctl0, omz, brOf, topOf]

lemma hF3 (t : Fin 1) (v : Bits (Fin 1)) (y : Bits Z) : F3 t (upd (oneE m W C₀ C ιE KQ topQ) v y) = F3 t y := by
  simp [F3, ctl0, omz, brOf, topQ]

lemma hkeyR1 (v : Bits (TM ιE)) (y : Bits Z) : keyR1 (upd (omE m W C₀ C ιE KQ) v y) = keyR1 y := by
  simp [keyR1, brOf, topOf]

lemma hkeyR4 (v : Bits (TL C₀ C)) (y : Bits Z) : keyR4 (upd (olE m W C₀ C ιE KQ) v y) = keyR4 y := by
  simp [keyR4, brOf, topOf, omz]

lemma hkeyRP_og (v : Bits (TG m C₀ C)) (y : Bits Z) : keyRP (upd (ogE m W C₀ C ιE KQ) v y) = keyRP y := by
  simp [keyRP, topOf]

lemma hkeyRP_ol (v : Bits (TL C₀ C)) (y : Bits Z) : keyRP (upd (olE m W C₀ C ιE KQ) v y) = keyRP y := by
  simp [keyRP, topOf]

lemma hF5a (g : TG m C₀ C) (v : Bits (TG m C₀ C)) (y : Bits Z) : F5a g (upd (ogE m W C₀ C ιE KQ) v y) = F5a g y := by
  rw [F5a, F5a, ind, ind, hkeyRP_og]; simp

lemma hF5b (d : TL C₀ C) (v : Bits (TL C₀ C)) (y : Bits Z) : F5b d (upd (olE m W C₀ C ιE KQ) v y) = F5b d y := by
  simp only [F5b, ind, hkeyRP_ol]; simp

lemma hF6 (u : Fin (m + 1)) (v : Bits (Fin (m + 1))) (y : Bits Z) : F6 u (upd (loE m W C₀ C ιE KQ) v y) = F6 u y := by
  simp [F6]

lemma hF7 (u : Fin m) (v : Bits (Fin m)) (y : Bits Z) : F7 u (upd (iE m W C₀ C ιE KQ) v y) = F7 u y := by
  simp [F7]

lemma hF8 (t : Fin 1) (v : Bits (Fin 1)) (y : Bits Z) : F8 t (upd (oneE m W C₀ C ιE KQ (fq 0)) v y) = F8 t y := by
  simp [F8, omz, brOf, ogn, loz]

lemma hF9 (t : Fin (m + 1)) (v : Bits (Fin (m + 1))) (y : Bits Z) : F9 t (upd (loE m W C₀ C ιE KQ) v y) = F9 t y := by
  simp [F9, ogn]

lemma hF10 (t : Fin 1) (v : Bits (Fin 1)) (y : Bits Z) : F10 t (upd (oneE m W C₀ C ιE KQ slotQ) v y) = F10 t y := by
  simp [F10, sOM, w0, wN, mainOf, slotQ]

/-! ### The costs of the controls -/

section Costs

lemma hcZ : HasConst (wires Z) := wires_const _

/-- The indicators of a qubit -/
lemma comp_ind_q (q : Z) : Comp (wires Z) 2 (Set.range (ind fun y : Bits Z => y q)) := comp_ind_bit hcZ (wire q)

/-- The indicators of the class of the position -/
lemma comp_ind_iOf : Comp (wires Z) (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5)) (Set.range (ind fun y : Bits Z => clP C (iOf y))) :=
  comp_clP C hcZ (l := iOf) fun _ => wire _

/-- The indicators of the class of the unfolded label -/
lemma comp_ind_unf :
    Comp (wires Z) (m + (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5))) (Set.range (ind fun y : Bits Z => clP C (unf (jOf y)))) := by
  have h1 : Comp (wires Z) (Fintype.card (Fin m) * 1) (Set.range fun (u : Fin m) (y : Bits Z) => y (dq u.castSucc.castSucc) + y topQ) :=
    Comp.range fun u => (Comp.add hcZ (.var (wire _)) (.var (wire _))).mono subset_rfl (by norm_num) subset_rfl
  rw [Fintype.card_fin, mul_one] at h1
  exact h1.bind fun F' hF hG => comp_clP C (hcZ.mono hF) (l := fun y : Bits Z => unf (jOf y)) fun u => hG ⟨u, rfl⟩

/-- The indicators of `[OM = 0]` -/
lemma comp_ind_omz : Comp (wires Z) (Fintype.card (TM ιE) + 2) (Set.range (ind (omz (m := m) (W := W) (C₀ := C₀) (C := C) (KQ := KQ)))) :=
  comp_omz.bind fun _ hF hG => comp_ind_bit (hcZ.mono hF) (hG rfl)

lemma comp_keyR1 : Comp (wires Z) (2 + (2 + (m + (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5))) + Fintype.card (Fin 2 × (Fin (m + 1) × Fin (2 ^ C))))
    + Fintype.card (Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))))
    (Set.range (ind (keyR1 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)))) :=
  comp_ind_pair hcZ (comp_ind_q bq) (comp_ind_pair hcZ (comp_ind_q topQ) comp_ind_unf)

lemma comp_keyRP : Comp (wires Z) (2 + (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5)) + Fintype.card (Fin 2 × (Fin (m + 1) × Fin (2 ^ C))))
    (Set.range (ind (keyRP (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)))) :=
  comp_ind_pair hcZ (comp_ind_q topQ) comp_ind_iOf

lemma comp_keyR4 : Comp (wires Z) (2 + (Fintype.card (TM ιE) + 2 + (2 + (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5)) +
      Fintype.card (Fin 2 × (Fin (m + 1) × Fin (2 ^ C)))) + Fintype.card (Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))))
      + Fintype.card (Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))))
    (Set.range (ind (keyR4 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)))) :=
  comp_ind_pair hcZ (comp_ind_q bq) (comp_ind_pair hcZ comp_ind_omz comp_keyRP)

lemma comp_ctl0 : Comp (wires Z) (Fintype.card (TM ιE) + 2) {ctl0 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)} :=
  ((Comp.add hcZ (.var hcZ.2) (.var (wire bq))).mul hcZ comp_omz).mono subset_rfl (by omega) subset_rfl

lemma comp_F2 : Comp (wires Z) (Fintype.card (TM ιE) + 3) (Set.range (F2 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) :=
  (comp_ctl0.mul hcZ (.var (wire topQ))).mono subset_rfl (by omega) (by rintro _ ⟨u, rfl⟩; rfl)

lemma comp_F3 : Comp (wires Z) (Fintype.card (TM ιE) + 2) (Set.range (F3 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) :=
  comp_ctl0.mono subset_rfl le_rfl (by rintro _ ⟨u, rfl⟩; rfl)

lemma comp_F5a : Comp (wires Z) (2 + (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5)) + Fintype.card (Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) +
    Fintype.card (TG m C₀ C)) (Set.range (F5a (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) :=
  comp_keyRP.bind fun F' hF hG => (Comp.range fun g => step_mul (hcZ.mono hF) (hG ⟨keyRg g, rfl⟩) (hF (wire (lq (dRg g))))).mono
    subset_rfl (by rw [mul_one]) subset_rfl

lemma comp_F5b : Comp (wires Z) (2 + (m * 3 + (m + 1) * 2 ^ C * (3 * C + 5)) + Fintype.card (Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) +
    (Fintype.card (TG m C₀ C) + Fintype.card (TG m C₀ C))) (Set.range (F5b (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  refine comp_keyRP.bind fun F' hF hG => ?_
  have h1 : Comp F' (Fintype.card (TG m C₀ C) * 1) (Set.range fun g (y : Bits Z) => ind keyRP (keyRg g) y * y (gq g)) :=
    Comp.range fun g => step_mul (hcZ.mono hF) (hG ⟨keyRg g, rfl⟩) (hF (wire (gq g)))
  rw [mul_one] at h1
  refine h1.bind fun F'' hF' hG' => ?_
  have h2 := comp_family (F := F'') (F5b (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))
    (fun d => (univ.filter (dRg · = d)).card) fun d =>
      comp_sum_set (hcZ.mono (hF.trans hF')) (fun g (y : Bits Z) => ind keyRP (keyRg g) y * y (gq g)) _ fun g _ => hG' ⟨g, rfl⟩
  rwa [← card_eq_sum_card_fiberwise fun g _ => mem_coe.2 (mem_univ (dRg g)), card_univ] at h2

lemma F6_eq (u : Fin (m + 1)) :
    F6 (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) u = fun y => ∑ g ∈ univ.filter (patR · u = 1), y (gq g) := by
  funext y
  rw [F6, sum_filter]
  refine sum_congr rfl fun g _ => ?_
  rcases two (patR g u) with h | h <;> simp [h]

/-- Each triple meets at most `C + 1` digits. -/
lemma card_patR (g : TG m C₀ C) : (univ.filter (patR g · = 1)).card ≤ C + 1 := by
  set a := g.2.1.val - C
  have hsub : univ.filter (patR g · = 1) ⊆ {Fin.last m} ∪ (univ.filter fun u : Fin (m + 1) => a ≤ u ∧ (u : ℕ) < a + C) := by
    intro u hu
    rw [mem_filter] at hu
    rw [mem_union, mem_singleton, mem_filter]
    by_cases h : (u : ℕ) = m
    · exact .inl (Fin.ext (by simpa using h))
    · refine .inr ⟨mem_univ _, ?_⟩
      have hu' := hu.2
      rw [patR, ite_eq_right h, Fin.ext_iff, Fin.val_ofNat, Fin.val_one] at hu'
      change g.2.2.1.val * 2 ^ a / 2 ^ (u : ℕ) % 2 = 1 at hu'
      by_contra hc
      push Not at hc
      have hlt : g.2.2.1.val * 2 ^ a < 2 ^ (a + C) := by rw [pow_add, mul_comm]; exact Nat.mul_lt_mul_of_pos_left g.2.2.1.2 (by positivity)
      rcases lt_or_ge (u : ℕ) a with h1 | h1
      · have : g.2.2.1.val * 2 ^ a / 2 ^ (u : ℕ) % 2 = 0 := by
          rw [show a = (a - u) + u by omega, pow_add, ← mul_assoc, Nat.mul_div_cancel _ (by positivity)]
          rw [show a - u = (a - u - 1) + 1 by omega, pow_succ, ← mul_assoc, Nat.mul_mod_left]
        omega
      · have : g.2.2.1.val * 2 ^ a / 2 ^ (u : ℕ) = 0 := Nat.div_eq_of_lt (hlt.trans_le (Nat.pow_le_pow_right (by norm_num) (hc h1)))
        omega
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_singleton, add_comm]
  refine Nat.add_le_add_right ?_ 1
  have : (univ.filter fun u : Fin (m + 1) => a ≤ u ∧ (u : ℕ) < a + C).card ≤ (range C).card :=
    card_le_card_of_injOn (fun u => (u : ℕ) - a) (fun u hu => by simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu; simp; omega)
      (fun u hu u' hu' h => by simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hu hu'; exact Fin.ext (by simp at h; omega))
  simpa using this

lemma comp_F6 : Comp (wires Z) ((C + 1) * Fintype.card (TG m C₀ C)) (Set.range (F6 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  have h := comp_family (F := wires Z) (F6 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)) (fun u => (univ.filter (patR · u = 1)).card)
    fun u => by rw [F6_eq]; exact comp_sum_set hcZ _ _ fun g _ => wire (gq g)
  refine h.mono subset_rfl ?_ subset_rfl
  calc ∑ u, (univ.filter (patR · u = 1)).card = ∑ u : Fin (m + 1), ∑ g : TG m C₀ C, if patR g u = 1 then 1 else 0 := by simp [sum_boole]
    _ = ∑ g : TG m C₀ C, (univ.filter (patR g · = 1)).card := by rw [sum_comm]; simp [sum_boole]
    _ ≤ ∑ _g : TG m C₀ C, (C + 1) := sum_le_sum fun g _ => card_patR g
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

/-- The sum of the global qubits whose class of positions has size at least `s` -/
def geS (s : ℕ) (y : Bits Z) : Fin 2 := ∑ g ∈ univ.filter (fun g : TG m C₀ C => s ≤ g.2.1), y (gq g)

lemma F7_eq (u : Fin m) : F7 (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) u = geS ((u : ℕ) + C + 1) := by
  funext y
  simp only [F7, geS]
  congr 1

lemma geS_succ (s : ℕ) (y : Bits Z) : geS s y = geS (s + 1) y + ∑ g ∈ univ.filter (fun g : TG m C₀ C => (g.2.1 : ℕ) = s), y (gq g) := by
  rw [geS, geS, ← sum_union]
  · congr 1; ext g; simp only [mem_filter, mem_univ, true_and, mem_union]; omega
  · exact disjoint_filter.2 fun g _ h1 h2 => by omega

lemma geS_large {s : ℕ} (hs : m + 1 ≤ s) : geS (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) s = fun _ => 0 := by
  funext y
  refine sum_eq_zero fun g hg => ?_
  rw [mem_filter] at hg
  exact absurd hg.2 (by have := g.2.1.2; omega)

/-- The number of triples with a given size of the class of positions -/
lemma card_size (s : ℕ) : (univ.filter fun g : TG m C₀ C => (g.2.1 : ℕ) = s).card ≤
    Fintype.card (Fin 2 × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)) := by
  rw [← card_univ]
  exact card_le_card_of_injOn (fun g => (g.1, g.2.2)) (fun _ _ => mem_coe.2 (mem_univ _)) fun g hg g' hg' h => by
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.1 (Prod.ext (Fin.ext (hg.trans hg'.symm)) h.2)

lemma comp_F7 : Comp (wires Z) ((m + 2) * (Fintype.card (Fin 2 × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)) + 1))
    (Set.range (F7 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  have h := Comp.loop (F := wires Z) (k := Fintype.card (Fin 2 × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)) + 1)
    (f := fun i => geS (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) (m + 1 - i)) (m + 2) fun i hi G hG hG' => by
    rcases i with _ | i
    · rw [Nat.sub_zero, geS_large le_rfl]; exact (Comp.var (hG hcZ.1)).mono subset_rfl (Nat.zero_le _) subset_rfl
    · have e : (fun y => geS (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) (m + 1 - (i + 1)) y) =
          fun y => geS (m + 1 - i) y + ∑ g ∈ univ.filter (fun g : TG m C₀ C => (g.2.1 : ℕ) = m - i), y (gq g) := by
        funext y; rw [geS_succ, show m + 1 - (i + 1) + 1 = m + 1 - i by omega, show m + 1 - (i + 1) = m - i by omega]
      rw [show geS (m + 1 - (i + 1)) = fun y => geS (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) (m + 1 - (i + 1)) y from rfl, e]
      exact (Comp.add (hcZ.mono hG) (.var (hG' i (by omega)))
        ((comp_sum_set (hcZ.mono hG) (fun g (y : Bits Z) => y (gq g)) _ fun g _ => hG (wire _)).mono subset_rfl (card_size _) subset_rfl)).mono
          subset_rfl (by omega) subset_rfl
  refine h.mono subset_rfl le_rfl ?_
  rintro _ ⟨u, rfl⟩
  rw [F7_eq]
  rcases le_or_gt ((u : ℕ) + C + 1) (m + 1) with h1 | h1
  · exact ⟨m + 1 - (u + C + 1), by omega, by rw [show m + 1 - (m + 1 - (u + C + 1)) = u + C + 1 by omega]⟩
  · exact ⟨0, by omega, by rw [geS_large h1.le, Nat.sub_zero, geS_large le_rfl]⟩

lemma comp_F8 : Comp (wires Z) (Fintype.card (TM ιE) + Fintype.card (TG m C₀ C) + m + 6)
    (Set.range (F8 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) :=
  ((((Comp.add hcZ (.var hcZ.2) (.var (wire bq))).mul hcZ comp_omz).mul hcZ (Comp.add hcZ (.var hcZ.2) (comp_ogn.mul hcZ comp_loz))).mono
    subset_rfl (by omega) (by rintro _ ⟨u, rfl⟩; rfl))

lemma comp_F9 : Comp (wires Z) (Fintype.card (TG m C₀ C)) (Set.range (F9 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) :=
  comp_ogn.mono subset_rfl le_rfl (by rintro _ ⟨u, rfl⟩; rfl)

lemma comp_F10 : Comp (wires Z) (Fintype.card ιE + (2 * Fintype.card KQ + 2 + Fintype.card (Fin 2 × ιE) + 1) + 1)
    (Set.range (F10 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ))) := by
  have hw : Comp (wires Z) (2 * Fintype.card KQ + 2) {w0 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)} :=
    comp_w.mono subset_rfl le_rfl (by simp)
  exact (Comp.add hcZ comp_sOM (hw.mul hcZ comp_mainOf)).mono subset_rfl le_rfl (by rintro _ ⟨u, rfl⟩; rfl)

end Costs

/-! ### The circuit -/

section Circuit

/-- The factor that bounds the costs of the layers -/
def QR (C₀ C : ℕ) (ιE : Type) [Fintype ιE] : ℕ := (Fintype.card ιE + 1) ^ 2 * (C + 1) * (2 ^ C + 1) ^ 2 * (C₀ + 1) ^ 2

/-- The bound on the number of ancillas -/
def WRb (m C₀ C : ℕ) (ιE KQ : Type) [Fintype ιE] [Fintype KQ] (ks : ℕ) : ℕ :=
  10 ^ 7 * ((m + 1) * QR C₀ C ιE) + 100 * Fintype.card KQ + 2 + ks

/-- The qubits that the circuit changes -/
def SR : Set Z := Set.range (datE m W C₀ C ιE KQ) ∪ Set.range (omE m W C₀ C ιE KQ) ∪ Set.range (olE m W C₀ C ιE KQ) ∪
  Set.range (ogE m W C₀ C ιE KQ) ∪ {fq 0}

lemma card_TM : Fintype.card (TM ιE) = 2 * Fintype.card ιE + 1 := by simp [Fintype.card_option, Fintype.card_prod]
lemma card_TL : Fintype.card (TL C₀ C) = 2 * ((2 * C₀ + 1) * 2 ^ C) := by simp [Fintype.card_prod]
lemma card_TG : Fintype.card (TG m C₀ C) = 2 * ((m + 1) * (2 ^ C * ((2 * C₀ + 1) * (2 * 2 ^ C)))) := by simp [Fintype.card_prod]

macro "costb" : tactic => `(tactic| (simp only [card_TM, card_TL, card_TG, Fintype.card_prod, Fintype.card_fin, QR, WRb]; ring_nf; omega))

lemma dat_mem (t : Fin (m + 2)) : (dq t : Z) ∈ SR := .inl (.inl (.inl (.inl ⟨t, rfl⟩)))

variable (m W C₀ C ιE KQ) in
/-- The layers of the circuit on the side of the positions, with the rules for the rows of products -/
structure RL (A : unitaryGroup (Fin 2) ℂ) (aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ)
    (wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ) (sg : Bits Z → ℕ) where
  (L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 L11 L12 : Matrix (Bits Z) (Bits Z) ℂ)
  r1 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z, (∀ x, B x z ≠ 0 → x ∘ omE m W C₀ C ιE KQ = 0) → ∀ y, (L1 * B) y z =
    ((∑ c, if y ∘ omE m W C₀ C ιE KQ = ohT c then (aR (keyR1 y) c : ℂ) else 0) +
      if y ∘ omE m W C₀ C ιE KQ = 0 then (√(1 - ∑ c, aR (keyR1 y) c ^ 2) : ℂ) else 0) * B (upd (omE m W C₀ C ιE KQ) 0 y) z
  r2 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L2 * B) y z = B (upd (iE m W C₀ C ιE KQ) (fun t => y (iE m W C₀ C ιE KQ t) + F2 t y) y) z
  r3 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L3 * B) y z = ∑ v : Bits (Fin 1),
    (∏ t, cond A (F3 t y) (y (oneE m W C₀ C ιE KQ topQ t)) (v t)) * B (upd (oneE m W C₀ C ιE KQ topQ) v y) z
  r4 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z, (∀ x, B x z ≠ 0 → x ∘ olE m W C₀ C ιE KQ = 0) → ∀ y, (L4 * B) y z =
    ((∑ c, if y ∘ olE m W C₀ C ιE KQ = ohT c then (wR (keyR4 y) c : ℂ) else 0) +
      if y ∘ olE m W C₀ C ιE KQ = 0 then (√(1 - ∑ c, wR (keyR4 y) c ^ 2) : ℂ) else 0) * B (upd (olE m W C₀ C ιE KQ) 0 y) z
  r5 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L5 * B) y z = B (upd (ogE m W C₀ C ιE KQ) (fun t => y (ogE m W C₀ C ιE KQ t) + F5a t y) y) z
  r6 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L6 * B) y z = B (upd (olE m W C₀ C ιE KQ) (fun t => y (olE m W C₀ C ιE KQ t) + F5b t y) y) z
  r7 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L7 * B) y z = B (upd (loE m W C₀ C ιE KQ) (fun t => y (loE m W C₀ C ιE KQ t) + F6 t y) y) z
  r8 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L8 * B) y z = ∑ v : Bits (Fin m),
    (∏ t, cond A (F7 t y) (y (iE m W C₀ C ιE KQ t)) (v t)) * B (upd (iE m W C₀ C ιE KQ) v y) z
  r9 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L9 * B) y z =
    B (upd (oneE m W C₀ C ιE KQ (fq 0)) (fun t => y (oneE m W C₀ C ιE KQ (fq 0) t) + F8 t y) y) z
  r10 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L10 * B) y z = ∑ v : Bits (Fin (m + 1)),
    (∏ t, cond A (F9 t y) (y (loE m W C₀ C ιE KQ t)) (v t)) * B (upd (loE m W C₀ C ιE KQ) v y) z
  r11 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L11 * B) y z =
    B (upd (oneE m W C₀ C ιE KQ slotQ) (fun t => y (oneE m W C₀ C ιE KQ slotQ t) + F10 t y) y) z
  r12 : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (L12 * B) y z = (-1) ^ sg y * B y z
  o1 : Only (Set.range (omE m W C₀ C ιE KQ)) L1
  o2 : Only (Set.range (iE m W C₀ C ιE KQ)) L2
  o3 : Only (Set.range (oneE m W C₀ C ιE KQ topQ)) L3
  o4 : Only (Set.range (olE m W C₀ C ιE KQ)) L4
  o5 : Only (Set.range (ogE m W C₀ C ιE KQ)) L5
  o6 : Only (Set.range (olE m W C₀ C ιE KQ)) L6
  o7 : Only (Set.range (loE m W C₀ C ιE KQ)) L7
  o8 : Only (Set.range (iE m W C₀ C ιE KQ)) L8
  o9 : Only (Set.range (oneE m W C₀ C ιE KQ (fq 0))) L9
  o10 : Only (Set.range (loE m W C₀ C ιE KQ)) L10
  o11 : Only (Set.range (oneE m W C₀ C ιE KQ slotQ)) L11
  o12 : ∀ S, Only S L12

variable {A : unitaryGroup (Fin 2) ℂ} {aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ}
  {wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ} {sg : Bits (Reg m W C₀ C ιE KQ) → ℕ}

namespace RL

/-- The circuit -/
def circ (R : RL m W C₀ C ιE KQ A aR wR sg) : Matrix (Bits Z) (Bits Z) ℂ :=
  R.L12 * (R.L11 * (R.L10 * (R.L9 * (R.L8 * (R.L7 * (R.L6 * (R.L5 * (R.L4 * (R.L3 * (R.L2 * R.L1))))))))))

lemma only (R : RL m W C₀ C ιE KQ A aR wR sg) : Only SR R.circ := by
  have hD (r : Set Z) (h : r ⊆ Set.range (datE m W C₀ C ιE KQ)) : r ⊆ SR := fun q hq => .inl (.inl (.inl (.inl (h hq))))
  refine (R.o12 _).mul ((R.o11.mono (hD _ ?_)).mul ((R.o10.mono (hD _ ?_)).mul ((R.o9.mono ?_).mul ((R.o8.mono (hD _ ?_)).mul
    ((R.o7.mono (hD _ ?_)).mul ((R.o6.mono ?_).mul ((R.o5.mono ?_).mul ((R.o4.mono ?_).mul ((R.o3.mono (hD _ ?_)).mul
    ((R.o2.mono (hD _ ?_)).mul (R.o1.mono ?_)))))))))))
  all_goals first
    | (rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)
    | (rintro _ ⟨t, rfl⟩; exact .inr rfl)
    | (rintro _ ⟨t, rfl⟩; exact .inl (.inr ⟨t, rfl⟩))
    | (rintro _ ⟨t, rfl⟩; exact .inl (.inl (.inr ⟨t, rfl⟩)))
    | (rintro _ ⟨t, rfl⟩; exact .inl (.inl (.inl (.inr ⟨t, rfl⟩))))

end RL

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
/-- **The circuit on the side of the positions** with its gate count -/
theorem exists_RL (hA : IsHad A) (haR : ∀ κ, ∑ c, aR κ c ^ 2 ≤ 1) (hwR : ∀ κ, ∑ d, wR κ d ^ 2 ≤ 1) {T : Type} [Fintype T]
    (Fs : T → Bits Z → Fin 2) {ks : ℕ} (hcs : Comp (wires Z) ks (Set.range Fs)) :
    ∃ R : RL m W C₀ C ιE KQ A aR wR fun y => ∑ t, (Fs t y : ℕ), Exact (m + 2) R.circ 0
      ((11 * (10 ^ 7 * ((m + 1) * QR C₀ C ιE)) + 100 * Fintype.card KQ + (2 * (1 + 6 * ks) + 3 * Fintype.card T) : ℕ) : ℝ)
        (WRb m C₀ C ιE KQ ks) := by
  obtain ⟨L1, e1, o1, r1, -⟩ := exists_ohT (m := m + 2) (omE m W C₀ C ιE KQ) keyR1 hkeyR1 comp_keyR1 aR haR
  obtain ⟨L2, e2, o2, r2⟩ := exists_xorT (m := m + 2) (iE m W C₀ C ιE KQ) F2 hF2 comp_F2
  obtain ⟨L3, e3, o3, -, r3⟩ := exists_had (m := m + 2) hA (oneE m W C₀ C ιE KQ topQ) F3 hF3 comp_F3
  obtain ⟨L4, e4, o4, r4, -⟩ := exists_ohT (m := m + 2) (olE m W C₀ C ιE KQ) keyR4 hkeyR4 comp_keyR4 wR hwR
  obtain ⟨L5, e5, o5, r5⟩ := exists_xorT (m := m + 2) (ogE m W C₀ C ιE KQ) F5a hF5a comp_F5a
  obtain ⟨L6, e6, o6, r6⟩ := exists_xorT (m := m + 2) (olE m W C₀ C ιE KQ) F5b hF5b comp_F5b
  obtain ⟨L7, e7, o7, r7⟩ := exists_xorT (m := m + 2) (loE m W C₀ C ιE KQ) F6 hF6 comp_F6
  obtain ⟨L8, e8, o8, -, r8⟩ := exists_had (m := m + 2) hA (iE m W C₀ C ιE KQ) F7 hF7 comp_F7
  obtain ⟨L9, e9, o9, r9⟩ := exists_xorT (m := m + 2) (oneE m W C₀ C ιE KQ (fq 0)) F8 hF8 comp_F8
  obtain ⟨L10, e10, o10, -, r10⟩ := exists_had (m := m + 2) hA (loE m W C₀ C ιE KQ) F9 hF9 comp_F9
  obtain ⟨L11, e11, o11, r11⟩ := exists_xorT (m := m + 2) (oneE m W C₀ C ιE KQ slotQ) F10 hF10 comp_F10
  obtain ⟨L12, e12, o12, -, r12⟩ := exists_signT (m := m + 2) Fs hcs
  refine ⟨⟨L1, L2, L3, L4, L5, L6, L7, L8, L9, L10, L11, L12, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, o1, o2, o3, o4, o5, o6,
    o7, o8, o9, o10, o11, o12⟩, ?_⟩
  have E1 := e1.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E2 := e2.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E3 := e3.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E4 := e4.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E5 := e5.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E6 := e6.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E7 := e7.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E8 := e8.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E9 := e9.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E10 := e10.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) (Nat.cast_le.2 (by costb)) (by costb)
  have E11 := e11.mono (g' := ((10 ^ 7 * ((m + 1) * QR C₀ C ιE) + 100 * Fintype.card KQ : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks)
    (Nat.cast_le.2 (by costb)) (by costb)
  have E12 := e12.mono (g' := ((2 * (1 + 6 * ks) + 3 * Fintype.card T : ℕ) : ℝ)) (w' := WRb m C₀ C ιE KQ ks) le_rfl (by unfold WRb; omega)
  refine ((((((((((((E1.mul E2).mul E3).mul E4).mul E5).mul E6).mul E7).mul E8).mul E9).mul E10).mul E11).mul E12).mono ?_ le_rfl)
  push_cast
  linarith

end Circuit

end T6

end Jacobi
