import Jacobi.Block6

/-!
# The signs of the main part in the circuit of Theorem 6

The coin `q` of the phases shows `1` with a small chance. The sign layers of both sides multiply each such coin by
`z_q = ± 1`, a product of a fixed sign and of the signs of two digits. A further sign `ε(s, w)` on the main slot `s`
turns the sum over both slots into the real part of `i ^ w` times the wave, where `w` is the number of coins that show `1`.
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

namespace T6

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

local notation "Z" => Reg m W C₀ C ιE KQ

section Signs

variable (sq : KQ → Fin 2) (oL oR : KQ → Option (Fin (m + 1)))

/-- The signs on the side of the positions: `ε(s, w)` for the main part, and the sign of each coin that shows `1` -/
def FsR : Option KQ → Bits Z → Fin 2
  | none, y => mainOf y * (w1 y + w0 y * (1 + sOM y))
  | some q, y => y (kq q) * (mainOf y * (sq q + digo (jOf y) (oR q)))

/-- The signs on the side of the degrees: the sign of each coin that shows `1` -/
def FsL (q : KQ) (y : Bits Z) : Fin 2 := y (kq q) * (mainOf y * digo (jOf y) (oL q))

/-- The sign `z_q` of the coin `q` at the entry `(k, j)` -/
def zq (k j : Bits (Fin (m + 1))) (q : KQ) : ℝ := sg (sq q) * (sg (digo k (oL q)) * sg (digo j (oR q)))

/-- The sign `ε(s, w)` of the main slot `s` when `w` coins show `1` -/
def epsS (s : Fin 2) (w : ℕ) : ℝ := sg (Fin.ofNat 2 (w / 2) + Fin.ofNat 2 w * (1 + s))

variable {sq oL oR}

lemma sum_FsR_eq_zero {y : Bits Z} (h : mainOf y = 0) : ∑ t, (FsR sq oR t y : ℕ) = 0 := by
  simp [Fintype.sum_option, FsR, h]

lemma sum_FsL_eq_zero {y : Bits Z} (h : mainOf y = 0) : ∑ q, (FsL oL q y : ℕ) = 0 := by
  simp [FsL, h]

/-! #### Costs -/

lemma const_mem (b : Fin 2) : (fun _ : Bits Z => b) ∈ wires Z := by
  rcases two b with rfl | rfl
  exacts [(wires_const Z).1, (wires_const Z).2]

lemma digo_mem (o : Option (Fin (m + 1))) : (fun y : Bits Z => digo (jOf y) o) ∈ wires Z := by
  cases o with
  | none => exact (wires_const Z).1
  | some u => exact wire (dq u.castSucc)

/-- The controls that both sign layers share -/
lemma comp_base : Comp (wires Z) (Fintype.card (Fin 2 × ιE) + Fintype.card ιE + (2 * Fintype.card KQ + 2))
    ({mainOf} ∪ {sOM} ∪ {w0, w1} : Set (Bits Z → Fin 2)) :=
  (comp_mainOf.union comp_sOM).union comp_w

lemma comp_FsR : Comp (wires Z) (Fintype.card (Fin 2 × ιE) + Fintype.card ιE + (2 * Fintype.card KQ + 2) + 4 * (Fintype.card KQ + 1))
    (Set.range (FsR (W := W) (C₀ := C₀) (C := C) (ιE := ιE) sq oR)) := by
  set G : Set (Bits Z → Fin 2) := {mainOf} ∪ {sOM} ∪ {w0, w1}
  have h : HasConst (wires Z ∪ G) := (wires_const Z).mono Set.subset_union_left
  have hm : (mainOf : Bits Z → Fin 2) ∈ wires Z ∪ G := .inr (.inl (.inl rfl))
  have hs : (sOM : Bits Z → Fin 2) ∈ wires Z ∪ G := .inr (.inl (.inr rfl))
  have h0 : (w0 : Bits Z → Fin 2) ∈ wires Z ∪ G := .inr (.inr (.inl rfl))
  have h1 : (w1 : Bits Z → Fin 2) ∈ wires Z ∪ G := .inr (.inr (.inr rfl))
  have hc : ∀ t, Comp (wires Z ∪ G) 4 {FsR sq oR t} := by
    rintro (_ | q)
    · exact ((Comp.var hm).mul h ((Comp.var h1).add h ((Comp.var h0).mul h ((Comp.var h.2).add h (Comp.var hs))))).mono
        subset_rfl (by norm_num) subset_rfl
    · exact ((Comp.var (Or.inl (wire (kq q)))).mul h ((Comp.var hm).mul h ((Comp.var (Or.inl (const_mem (sq q)))).add h
        (Comp.var (Or.inl (digo_mem (oR q))))))).mono subset_rfl (by norm_num) subset_rfl
  refine (comp_base.trans (comp_family _ (fun _ => 4) hc)).mono subset_rfl (le_of_eq ?_) Set.subset_union_right
  simp [Fintype.card_option, mul_comm]

lemma comp_FsL : Comp (wires Z) (Fintype.card (Fin 2 × ιE) + Fintype.card ιE + (2 * Fintype.card KQ + 2) + 2 * Fintype.card KQ)
    (Set.range (FsL (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ) oL)) := by
  set G : Set (Bits Z → Fin 2) := {mainOf} ∪ {sOM} ∪ {w0, w1}
  have h : HasConst (wires Z ∪ G) := (wires_const Z).mono Set.subset_union_left
  have hm : (mainOf : Bits Z → Fin 2) ∈ wires Z ∪ G := .inr (.inl (.inl rfl))
  have hc : ∀ q, Comp (wires Z ∪ G) 2 {FsL oL q} := fun q =>
    ((Comp.var (Or.inl (wire (kq q)))).mul h ((Comp.var hm).mul h (Comp.var (Or.inl (digo_mem (oL q)))))).mono subset_rfl (by norm_num) subset_rfl
  refine (comp_base.trans (comp_family _ (fun _ => 2) hc)).mono subset_rfl (le_of_eq ?_) Set.subset_union_right
  simp [mul_comm]

/-! #### The signs on the main states -/

lemma neg_one_pow_val (b : Fin 2) : (-1 : ℂ) ^ (b : ℕ) = (sg b : ℝ) := by
  rcases two b with rfl | rfl <;> simp [sg]

@[simp] lemma mkS_kq {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
    {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)} (q : KQ) : mkS i t s a o p g f₀ f₁ c (kq q) = c (.inr q) := rfl

@[simp] lemma mkL_kq {k : Bits (Fin (m + 1))} {s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
    {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)} (q : KQ) : mkL k s a o p g f₀ f₁ c (kq q) = c (.inr q) := rfl

@[simp] lemma w1_mkS {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
    {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)} :
    w1 (mkS i t s a o p g f₀ f₁ c) = Fin.ofNat 2 ((∑ q, (c (.inr q)).val) / 2) := rfl

lemma sum_ohT_some (x : Fin 2 × ιE) : ∑ v : Fin 2 × ιE, ohT (some x : TM ιE) (some v) = 1 := by
  rw [Fintype.sum_eq_single x fun v hv => by simp [hv]]; simp

lemma sum_ohT_some_one (s : Fin 2) (v : ιE) : ∑ x : ιE, ohT (some (s, v) : TM ιE) (some (1, x)) = s := by
  rw [Fintype.sum_eq_single v fun x hx => by simp [hx]]
  rcases two s with rfl | rfl <;> simp

lemma slotM_some (s : Fin 2) (v : ιE) (c : Bits (Coins m W ∅ ⊕ KQ)) :
    slotM (some (s, v)) c = s + Fin.ofNat 2 (∑ q, (c (.inr q)).val) := by
  rw [slotM, sum_ohT_some_one, sum_ohT_some, mul_one]

/-- **The signs of both sides on a main state** -/
lemma neg_one_pow_signs (k j : Bits (Fin (m + 1))) (s : Fin 2) (v : ιE) (c : Bits (Coins m W ∅ ⊕ KQ)) (s' : Fin 2) :
    (-1 : ℂ) ^ (∑ q, (FsL oL q (mkL k s' 0 (ohT (some (s, v))) (0 : Bits (TL C₀ C)) (0 : Bits (TG m C₀ C)) 0 0 c) : ℕ) +
      ∑ t, (FsR sq oR t (mkS (fun u => j u.castSucc) (j (Fin.last m)) s' 0 (ohT (some (s, v))) (0 : Bits (TL C₀ C)) (0 : Bits (TG m C₀ C)) 0 0 c) : ℕ)) =
    ((epsS s (∑ q, (c (.inr q)).val) * ∏ q, (if c (.inr q) = 1 then zq sq oL oR k j q else 1) : ℝ) : ℂ) := by
  have hj : (Fin.snoc (fun u => j u.castSucc) (j (Fin.last m)) : Bits (Fin (m + 1))) = j := Fin.snoc_init_self j
  simp only [FsL, FsR, mainOf_mkL, mainOf_mkS, jOf_mkL, jOf_mkS, sOM_mkS, w0_mkS, w1_mkS, mkS_kq, mkL_kq, sum_ohT_some,
    sum_ohT_some_one, hj, one_mul, Fintype.sum_option, pow_add, ← prod_pow_eq_pow_sum, neg_one_pow_val]
  push_cast
  rw [epsS, mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun q _ => ?_
  rcases two (c (.inr q)) with h | h
  · simp [h, sg]
  · simp [h, sg_add, zq]; ring

/-! #### The main part as a real part -/

lemma I_pow_eq (w : ℕ) : Complex.I ^ w = Complex.I ^ ((Fin.ofNat 2 w : Fin 2).val + 2 * (Fin.ofNat 2 (w / 2) : Fin 2).val) := by
  have h1 : w = 4 * (w / 4) + ((Fin.ofNat 2 w : Fin 2).val + 2 * (Fin.ofNat 2 (w / 2) : Fin 2).val) := by
    simp only [Fin.val_ofNat]; omega
  conv_lhs => rw [h1, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

lemma prod_I_mul (c : KQ → Fin 2) (z : KQ → ℝ) :
    ∏ q, (if c q = 1 then Complex.I * (z q : ℂ) else 1) = Complex.I ^ (∑ q, (c q).val) * ((∏ q, if c q = 1 then z q else 1 : ℝ) : ℂ) := by
  rw [← prod_pow_eq_pow_sum, Complex.ofReal_prod, ← prod_mul_distrib]
  refine prod_congr rfl fun q _ => ?_
  rcases two (c q) with h | h <;> simp [h]

/-- **The main part of the block for given coins** is the real part of the product of `X_0 - i X_1`, of the wave
`C_0 + i S_1` and of the product of `i z_q` over the coins that show `1`. -/
lemma main_sum (aL' aR' : TM ιE → ℝ) (h0 : aL' none = 0) (k j : Bits (Fin (m + 1))) (c : Bits (Coins m W ∅ ⊕ KQ)) :
    (∑ c₀, (aL' c₀ : ℂ) * (aR' c₀ : ℂ) * if LL.flagM c₀ c k = 0 then (-1) ^ (∑ q, (FsL oL q (mkL k (slotM c₀ c) 0 (ohT c₀) (0 : Bits (TL C₀ C)) (0 : Bits (TG m C₀ C)) 0 0 c) : ℕ) +
        ∑ t, (FsR sq oR t (mkS (fun u => j u.castSucc) (j (Fin.last m)) (slotM c₀ c) 0 (ohT c₀) (0 : Bits (TL C₀ C)) (0 : Bits (TG m C₀ C)) 0 0 c) : ℕ)) *
          (cs (m + 1) (slotM c₀ c) (label k) (label j) : ℂ) else 0) =
      (((((∑ v, aL' (some (0, v)) * aR' (some (0, v)) : ℝ) : ℂ) - Complex.I * ((∑ v, aL' (some (1, v)) * aR' (some (1, v)) : ℝ) : ℂ)) *
        ((cs (m + 1) 0 (label k) (label j) : ℂ) + Complex.I * (if k = 0 then 0 else (cs (m + 1) 1 (label k) (label j) : ℂ))) *
          ∏ q, if c (.inr q) = 1 then Complex.I * (zq sq oL oR k j q : ℂ) else 1).re : ℂ) := by
  have hf (s : Fin 2) (v : ιE) : LL.flagM (some (s, v)) c k = (s + Fin.ofNat 2 (∑ q, (c (.inr q)).val)) * if k = 0 then 1 else 0 := by
    rw [LL.flagM, sum_ohT_some, one_mul, slotM_some, prod_one_add_eq]
  rw [Fintype.sum_option, h0, Complex.ofReal_zero, zero_mul, zero_mul, zero_add, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [hf, slotM_some, neg_one_pow_signs, prod_I_mul (fun q => c (.inr q)), epsS]
  rw [I_pow_eq]
  have hs (s : Fin 2) (f : ℂ) : ∑ v, (aL' (some (s, v)) : ℂ) * (aR' (some (s, v)) : ℂ) * f =
      ((∑ v, aL' (some (s, v)) * aR' (some (s, v)) : ℝ) : ℂ) * f := by
    push_cast; rw [Finset.sum_mul]
  rw [hs, hs]
  obtain ⟨G, hG⟩ : ∃ G : Fin 2 → ℝ, ∀ t, cs (m + 1) t (label k) (label j) = G t := ⟨_, fun _ => rfl⟩
  simp only [hG]
  generalize ∑ v, aL' (some (0, v)) * aR' (some (0, v)) = X0
  generalize ∑ v, aL' (some (1, v)) * aR' (some (1, v)) = X1
  generalize (∏ q, if c (.inr q) = 1 then zq sq oL oR k j q else 1 : ℝ) = z
  generalize Fin.ofNat 2 ((∑ q, (c (.inr q)).val) / 2) = b
  generalize Fin.ofNat 2 (∑ q, (c (.inr q)).val) = a
  apply Complex.ext <;> by_cases hk : k = 0 <;> rcases two a with rfl | rfl <;> rcases two b with rfl | rfl <;>
    simp [hk, sg, pow_succ, Complex.mul_re, Complex.mul_im] <;> ring

end Signs

end T6

end Jacobi
