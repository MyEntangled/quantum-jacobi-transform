import Jacobi.Whole6
import Jacobi.Rest6
import Jacobi.Count6
import Jacobi.Groups

/-!
# The weights of the circuit of Theorem 6
-/

open Finset Matrix

noncomputable section

namespace Jacobi

namespace T6

/-! ### The groups of phases -/

section Groups

variable {m G C : ℕ}

/-- The number of low digits that the groups of phases forget -/
def lowL (m G : ℕ) : ℕ := m + 1 - G

/-- The top digits of a label -/
def topB (m G : ℕ) (k : Bits (Fin (m + 1))) : Bits (Fin (m + 1 - lowL m G)) := fun v => k ⟨lowL m G + v, by omega⟩

/-- The label with the top digits `γ` and the digits `0` below -/
def extB (m G : ℕ) (γ : Bits (Fin (m + 1 - lowL m G))) : Bits (Fin (m + 1)) :=
  fun u => if h : lowL m G ≤ (u : ℕ) then γ ⟨u - lowL m G, by omega⟩ else 0

lemma extB_topB (k : Bits (Fin (m + 1))) : extB m G (topB m G k) = hiPart (lowL m G) k := funext fun u => by
  unfold extB topB hiPart
  split_ifs with h
  · congr 1; ext; simp only; omega
  · rfl

lemma topB_surj : Function.Surjective (topB m G) := fun γ => ⟨extB m G γ, funext fun v => by
  simp only [topB, extB, show lowL m G ≤ lowL m G + (v : ℕ) by omega, dite_true]
  congr 1; ext; simp⟩

lemma card_topB : Fintype.card (Bits (Fin (m + 1 - lowL m G))) ≤ 2 ^ G := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  exact Nat.pow_le_pow_right two_pos (by unfold lowL; omega)

/-- The group of a class of degrees: the top digits of its smallest label -/
def grpL (a : Fin (m + 2) × Fin 2 × Fin (2 ^ C)) : Bits (Fin (m + 1 - lowL m G)) :=
  fun v => Fin.ofNat 2 (canD C (a.1.val, a.2.1.val, a.2.2.val) / 2 ^ (lowL m G + (v : ℕ)))

lemma bit_eq_ofNat {n : ℕ} (x : Bits (Fin n)) (u : Fin n) : x u = Fin.ofNat 2 (label x / 2 ^ (u : ℕ)) :=
  Fin.ext (by rw [digit_label, Fin.val_ofNat])

lemma grpL_clD (hGC : G ≤ C) (k : Bits (Fin (m + 1))) : grpL (G := G) (clD C k) = topB m G k := funext fun v => by
  rw [grpL, topB, bit_eq_ofNat k, ← keyD_label, ofNat_div_eq, ofNat_div_eq, testBit_canD]
  have h1 : (label k).size ≤ m + 1 := Nat.size_le.2 (label_lt k)
  have h2 : (label k).size ≤ lowL m G + (v : ℕ) + C := by unfold lowL; omega
  simp [h2]

/-- The group of a class of positions with the top digit `e`: the top digits of the label of its smallest position -/
def grpR (x : Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) : Bits (Fin (m + 1 - lowL m G)) :=
  fun v => if lowL m G + (v : ℕ) < m then Fin.ofNat 2 (canP C (x.2.1.val, x.2.2.val) / 2 ^ (lowL m G + (v : ℕ))) + x.1 else x.1

lemma grpR_clP (hGC : G ≤ C + 1) (j : Bits (Fin (m + 1))) :
    grpR (G := G) (j (Fin.last m), clP C (unf j)) = topB m G j := funext fun v => by
  rw [grpR, topB]
  split_ifs with h
  · have h1 : j ⟨lowL m G + v, by omega⟩ = unf j ⟨lowL m G + v, h⟩ + j (Fin.last m) := by
      rw [unf, add_add_self2]; rfl
    rw [h1, bit_eq_ofNat (unf j), ← keyP_label, ofNat_div_eq, ofNat_div_eq, testBit_canP]
    have h2 : (label (unf j)).size ≤ m := Nat.size_le.2 (label_lt _)
    have h3 : (label (unf j)).size ≤ lowL m G + (v : ℕ) + C := by unfold lowL; omega
    simp [h3]
  · exact congrArg j (Fin.ext (by simp only [Fin.val_last]; omega))

end Groups

/-! ### The encoding on the groups -/

section Enc

variable {α β : ℝ} {m G : ℕ}

/-- The phase on the groups -/
def phiG (α β : ℝ) (m G : ℕ) (γ γ' : Bits (Fin (m + 1 - lowL m G))) : ℝ :=
  a α β (2 ^ (m + 1)) (label (extB m G γ)) * b α β (2 ^ (m + 1)) (label (extB m G γ'))

/-- The group of a label -/
def gK (m G : ℕ) (k : Fin (2 ^ (m + 1))) : Bits (Fin (m + 1 - lowL m G)) := topB m G (finFunctionFinEquiv.symm k)

lemma gK_surj : Function.Surjective (gK m G) := topB_surj.comp finFunctionFinEquiv.symm.surjective

/-- The constant of the error of the phases on the groups -/
def cPh (α β : ℝ) : ℝ := 8 * Real.pi * |ρ α β| + 2 * |χ α| + 1

lemma cPh_pos : 0 < cPh α β := by unfold cPh; positivity

lemma label_symm {n : ℕ} (k : Fin (2 ^ n)) : label (finFunctionFinEquiv.symm k) = k := by
  simp [label]

lemma pow_lowL_le (m G : ℕ) : ((2 : ℝ) ^ lowL m G - 1) / 2 ^ (m + 1) ≤ 1 / 2 ^ G := by
  by_cases h : G ≤ m + 1
  · have e : (2 : ℝ) ^ lowL m G * 2 ^ G = 2 ^ (m + 1) := by rw [← pow_add]; congr 1; unfold lowL; omega
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← e]
    nlinarith [(by positivity : (0 : ℝ) < 2 ^ G)]
  · rw [show lowL m G = 0 by unfold lowL; omega, pow_zero, sub_self, zero_div]; positivity

/-- The phases on the groups are close to the phases. -/
lemma phiG_sub (hα : -1 < α) (hβ : -1 < β) (k j : Fin (2 ^ (m + 1))) :
    |phiG α β m G (gK m G k) (gK m G j) - a α β (2 ^ (m + 1)) k * b α β (2 ^ (m + 1)) j| ≤ cPh α β / 2 ^ G := by
  have hν : (2 : ℝ) ^ (m + 1) / 2 ≤ ν α β (2 ^ (m + 1) : ℕ) := by simpa using ν_ge hα hβ (N := 2 ^ (m + 1)) Nat.one_le_two_pow
  have h1 := phase_split (L := lowL m G) (ν_pos' hν).ne' (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm j)
  rw [label_symm, label_symm] at h1
  rw [phiG, gK, gK, extB_topB, extB_topB, h1, sub_add_cancel_left, abs_neg]
  have h2 : ∀ q, |θraw α β (m + 1) (lowL m G) q * (sg (digo (finFunctionFinEquiv.symm k) q.2.1) *
      sg (digo (finFunctionFinEquiv.symm j) q.2.2))| = |θraw α β (m + 1) (lowL m G) q| := fun q => by
    rw [abs_mul, abs_mul]
    rcases sg_eq_or (digo (finFunctionFinEquiv.symm k) q.2.1) with h | h <;>
      rcases sg_eq_or (digo (finFunctionFinEquiv.symm j) q.2.2) with h' | h' <;> simp [h, h']
  have h3 := sum_abs_θraw_le hν (α := α) (β := β) (L := lowL m G)
  have h4 := pow_lowL_le m G
  have h5 : 8 * Real.pi * |ρ α β| + 2 * |χ α| ≤ cPh α β := by unfold cPh; linarith
  calc _ ≤ ∑ q, |θraw α β (m + 1) (lowL m G) q| := (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun q _ => h2 q))
    _ ≤ _ := h3
    _ ≤ cPh α β * (1 / 2 ^ G) := mul_le_mul h5 h4 (div_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) (n := lowL m G) one_le_two]) (by positivity)) cPh_pos.le
    _ = _ := by ring

/-- **The encoding on the groups of phases** -/
lemma exists_enc6 (hα : -1 < α) (hβ : -1 < β) (m G : ℕ) {d : ℕ} {X Y : Fin (2 ^ (m + 1)) → Fin 2 → Fin d → ℝ}
    (hXY : ∀ k j, ∑ c, X k 0 c * Y j 0 c = Real.cos (a α β (2 ^ (m + 1)) k * b α β (2 ^ (m + 1)) j) ∧
      ∑ c, X k 1 c * Y j 1 c = -Real.sin (a α β (2 ^ (m + 1)) k * b α β (2 ^ (m + 1)) j)) :
    ∃ (ι : Type) (_ : Fintype ι) (X' Y' : Bits (Fin (m + 1 - lowL m G)) → Fin 2 → ι → ℝ),
      Fintype.card ι ≤ 4 * 2 ^ G * (2 ^ G + 1) ∧ Enc X' Y' (phiG α β m G) ∧
      (∀ k, ssq (X' (gK m G k)) ≤ (1 + 2 * cPh α β / √(2 ^ G)) * ssq (X k)) ∧
      ∀ j, ssq (Y' (gK m G j)) ≤ (1 + 2 * cPh α β / √(2 ^ G)) * ssq (Y j) := by
  obtain ⟨ι, hι, X', Y', h1, h2, h3, h4⟩ := exists_group_enc (gK m G) (gK m G) gK_surj gK_surj (φ := fun k j =>
    a α β (2 ^ (m + 1)) k * b α β (2 ^ (m + 1)) j) hXY (phiG α β m G) (by have := cPh_pos (α := α) (β := β); positivity)
    (fun k j => phiG_sub hα hβ k j)
  have hc := card_topB (m := m) (G := G)
  have h5 : 1 + 2 * (√(Fintype.card (Bits (Fin (m + 1 - lowL m G)))) * (cPh α β / 2 ^ G)) ≤ 1 + 2 * cPh α β / √(2 ^ G) := by
    have h6 : √(Fintype.card (Bits (Fin (m + 1 - lowL m G)))) ≤ √(2 ^ G) := Real.sqrt_le_sqrt (by exact_mod_cast hc)
    have h9 := cPh_pos (α := α) (β := β)
    have h10 : √(Fintype.card (Bits (Fin (m + 1 - lowL m G)))) * (cPh α β / 2 ^ G) ≤ cPh α β / √(2 ^ G) :=
      calc _ ≤ √(2 ^ G) * (cPh α β / 2 ^ G) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = cPh α β * (√(2 ^ G) / 2 ^ G) := by ring
        _ = cPh α β / √(2 ^ G) := by rw [Real.sqrt_div_self', mul_one_div]
    have h11 : 2 * cPh α β / √(2 ^ G) = 2 * (cPh α β / √(2 ^ G)) := by ring
    rw [h11]
    linarith
  refine ⟨ι, hι, X', Y', h1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc) (Nat.add_le_add_right hc _)), h2,
    fun k => (h3 k).trans (mul_le_mul_of_nonneg_right h5 (ssq_nonneg _)), fun j => (h4 j).trans (mul_le_mul_of_nonneg_right h5 (ssq_nonneg _))⟩

end Enc

/-! ### Sums of squares -/

section Sums

lemma sum_TM {ι : Type} [Fintype ι] (f : TM ι → ℝ) : ∑ c, f c = f none + ∑ s, ∑ v, f (some (s, v)) := by
  rw [Fintype.sum_option, Fintype.sum_prod_type]

lemma sum_sq_div_sqrt_le {T : Type*} (S : Finset T) (f : T → ℝ) {c D : ℝ} (hc : c ^ 2 ≤ 1) (h : ∑ t ∈ S, f t ^ 2 ≤ D) :
    ∑ t ∈ S, (c * f t / √D) ^ 2 ≤ 1 := by
  rcases le_or_gt D 0 with hD | hD
  · simp [Real.sqrt_eq_zero'.2 hD]
  · have e : ∑ t ∈ S, (c * f t / √D) ^ 2 = c ^ 2 * (∑ t ∈ S, f t ^ 2) / D := by
      rw [Finset.mul_sum, Finset.sum_div]
      refine sum_congr rfl fun t _ => ?_
      rw [div_pow, Real.sq_sqrt hD.le, mul_pow]
    rw [e, div_le_one hD]
    calc c ^ 2 * ∑ t ∈ S, f t ^ 2 ≤ 1 * ∑ t ∈ S, f t ^ 2 := mul_le_mul_of_nonneg_right hc (sum_nonneg fun t _ => sq_nonneg _)
      _ ≤ D := by rw [one_mul]; exact h

/-- A sum over the valid points is a sum over their images. -/
lemma sum_ite_image {D B : Type*} [Fintype D] [DecidableEq B] (V : D → Prop) [DecidablePred V] (ψ : D → B)
    (hψ : ∀ d d', V d → V d' → ψ d = ψ d' → d = d') (F : B → ℝ) :
    ∑ d, (if V d then F (ψ d) else 0) = ∑ b ∈ (univ.filter V).image ψ, F b := by
  rw [← Finset.sum_filter, Finset.sum_image fun d hd d' hd' h => hψ d d' (mem_filter.1 hd).2 (mem_filter.1 hd').2 h]

lemma sum_image_le_prod {B : Type*} [DecidableEq B] (S : Finset (Fin 2 × B)) (F : Fin 2 → B → ℝ) (hF : ∀ σ b, 0 ≤ F σ b) :
    ∑ x ∈ S, F x.1 x.2 ≤ ∑ σ, ∑ b ∈ S.image Prod.snd, F σ b := by
  rw [← Finset.sum_product' (f := F)]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hF _ _
  exact mem_product.2 ⟨mem_univ _, mem_image.2 ⟨x, hx, rfl⟩⟩

end Sums

/-! ### The weights of the slots -/

section Weights

variable {α β : ℝ} {m C₀ C G : ℕ} {ι : Type} [Fintype ι] (Λ κc ε : ℝ)
  (X' Y' : Bits (Fin (m + 1 - lowL m G)) → Fin 2 → ι → ℝ) (Q : Fin 2 → Fin (2 ^ (m + 1) / 2) → Fin (2 ^ (m + 1)) → ℝ)

/-- The larger squared norm of the two vectors of a class of positions -/
def Amax (b : Fin (m + 1) × Fin (2 ^ C)) : ℝ := max (ssq (Y' (grpR (G := G) (0, b)))) (ssq (Y' (grpR (G := G) (1, b))))

/-- The weights of the main slots on the side of the degrees -/
def aL6 (κ : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) (c : TM ι) : ℝ :=
  if κ.1 = 0 then c.elim 0 fun sv => X' (grpL (G := G) κ.2) sv.1 sv.2 / √Λ else 0

/-- The weights of the main slots and of the margin on the side of the positions -/
def aR6 (κ : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) (c : TM ι) : ℝ :=
  if κ.1 = 0 then c.elim (√((Amax Y' κ.2.2 - ssq (Y' (grpR (G := G) κ.2))) / Λ)) fun sv => Y' (grpR (G := G) κ.2) sv.1 sv.2 / √Λ
  else 0

/-- The size of the class of positions that goes with a class of degrees of size `s` and the offset `o` -/
def sP (m C₀ s o : ℕ) : ℕ := m + 1 + o - C₀ - s

/-- The weights of the local partners on the side of the degrees -/
def wL6 (κ : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) (d : TL C₀ C) : ℝ :=
  if κ.1 = 0 ∧ κ.2.1 = 1 ∧ C₀ + (κ.2.2.1 : ℕ) ≤ m + 1 + d.2.1 ∧ sP m C₀ κ.2.2.1 d.2.1 ≤ m then
    κc * fL α β C (m + 1) C₀ ε Q ((κ.2.2.1 : ℕ), (κ.2.2.2.1 : ℕ), (κ.2.2.2.2 : ℕ)) d.1 (sP m C₀ κ.2.2.1 d.2.1, (d.2.2 : ℕ)) /
      √(Λ - ssq (X' (grpL (G := G) κ.2.2)))
  else 0

/-- The weights of the local partners on the side of the positions -/
def wR6 (κ : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) (d : TL C₀ C) : ℝ :=
  if κ.1 = 0 ∧ κ.2.1 = 1 ∧ 0 < num (ιP C (2 ^ (m + 1) / 2)) ((κ.2.2.2.1 : ℕ), (κ.2.2.2.2 : ℕ)) ∧
      (κ.2.2.2.1 : ℕ) + C₀ ≤ m + 1 + d.2.1 ∧ sP m C₀ κ.2.2.2.1 d.2.1 ≤ m + 1 then
    fR C (m + 1) C₀ ε Q κ.2.2.1 ((κ.2.2.2.1 : ℕ), (κ.2.2.2.2 : ℕ)) (sP m C₀ κ.2.2.2.1 d.2.1, (d.1 : ℕ), (d.2.2 : ℕ)) /
      √(Λ - Amax Y' κ.2.2.2)
  else 0

variable {Λ κc ε X' Y' Q}

lemma sum_aL6 (hΛ : 0 < Λ) (hX : ∀ γ, ssq (X' γ) ≤ Λ) (κ : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) :
    ∑ c, aL6 (G := G) Λ X' κ c ^ 2 ≤ 1 := by
  rw [sum_TM]
  by_cases h : κ.1 = 0
  · simp only [aL6, h, ite_true, Option.elim, div_pow, Real.sq_sqrt hΛ.le]
    have e : ∑ s, ∑ v, X' (grpL (G := G) κ.2) s v ^ 2 / Λ = ssq (X' (grpL (G := G) κ.2)) / Λ := by
      simp only [ssq, Finset.sum_div]
    rw [e, zero_pow two_ne_zero, zero_add, div_le_one hΛ]
    exact hX _
  · simp [aL6, h]

lemma Amax_ge (b : Fin (m + 1) × Fin (2 ^ C)) (e : Fin 2) : ssq (Y' (grpR (G := G) (e, b))) ≤ Amax (G := G) Y' b := by
  rcases two e with rfl | rfl
  exacts [le_max_left _ _, le_max_right _ _]

lemma sum_aR6 (hΛ : 0 < Λ) (κ : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) :
    ∑ c, aR6 (G := G) Λ Y' κ c ^ 2 = if κ.1 = 0 then Amax (G := G) Y' κ.2.2 / Λ else 0 := by
  rw [sum_TM]
  by_cases h : κ.1 = 0
  · have h1 : ssq (Y' (grpR (G := G) κ.2)) ≤ Amax (G := G) Y' κ.2.2 := Amax_ge κ.2.2 κ.2.1
    simp only [aR6, h, ite_true, Option.elim, div_pow, Real.sq_sqrt hΛ.le]
    have e : ∑ s, ∑ v, Y' (grpR (G := G) κ.2) s v ^ 2 / Λ = ssq (Y' (grpR (G := G) κ.2)) / Λ := by
      simp only [ssq, Finset.sum_div]
    rw [Real.sq_sqrt (div_nonneg (by linarith) hΛ.le), e, ← add_div, sub_add_cancel]
  · simp [aR6, h]

lemma sum_aR6_le (hΛ : 0 < Λ) (hY : ∀ γ, ssq (Y' γ) ≤ Λ) (κ : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) :
    ∑ c, aR6 (G := G) Λ Y' κ c ^ 2 ≤ 1 := by
  rw [sum_aR6 hΛ]
  split_ifs
  · rw [div_le_one hΛ]
    exact max_le (hY _) (hY _)
  · exact zero_le_one

lemma clD_symm (k : Fin (2 ^ (m + 1))) (a : Fin (m + 2) × Fin 2 × Fin (2 ^ C))
    (h : keyD C k = ((a.1 : ℕ), (a.2.1 : ℕ), (a.2.2 : ℕ))) : clD C (finFunctionFinEquiv.symm k) = a := by
  have h1 := keyD_label C (finFunctionFinEquiv.symm k)
  rw [label_symm, h] at h1
  simp only [Prod.mk.injEq] at h1
  exact Prod.ext (Fin.ext h1.1.symm) (Prod.ext (Fin.ext h1.2.1.symm) (Fin.ext h1.2.2.symm))

lemma fL_eq_zero {Q : Fin 2 → Fin (2 ^ (m + 1) / 2) → Fin (2 ^ (m + 1)) → ℝ} {a : ℕ × ℕ × ℕ}
    (h : num (κD C (2 ^ (m + 1))) a = 0) (σ : Fin 2) (b : ℕ × ℕ) : fL α β C (m + 1) C₀ ε Q a σ b = 0 := by
  simp [fL, Jacobi.wL, h]

lemma fR_eq_zero {Q : Fin 2 → Fin (2 ^ (m + 1) / 2) → Fin (2 ^ (m + 1)) → ℝ} {a : ℕ × ℕ × ℕ}
    (h : num (κD C (2 ^ (m + 1))) a = 0) (σ : Fin 2) (b : ℕ × ℕ) : fR C (m + 1) C₀ ε Q σ b a = 0 := by
  simp [fR, Jacobi.wR, h]

variable {d : ℕ} {X : Fin (2 ^ (m + 1)) → Fin 2 → Fin d → ℝ} {P : Fin (2 ^ (m + 1)) → Fin 2 → Fin (2 ^ (m + 1) / 2) → ℝ}
  {Λa τ : ℝ}

/-- All vectors on the groups are in the budget. -/
lemma ssq_X'_le (hP : ∀ k σ i, 0 ≤ P k σ i) (hB : ∀ k, ssq (X k) + ∑ σ, ∑ i, P k σ i ≤ Λa) (hτ : 0 ≤ τ)
    (hX' : ∀ k, ssq (X' (gK m G k)) ≤ (1 + τ) * ssq (X k)) (γ : Bits (Fin (m + 1 - lowL m G))) : ssq (X' γ) ≤ (1 + τ) * Λa := by
  obtain ⟨k, rfl⟩ := gK_surj (m := m) (G := G) γ
  have h1 : 0 ≤ ∑ σ, ∑ i, P k σ i := sum_nonneg fun σ _ => sum_nonneg fun i _ => hP k σ i
  refine (hX' k).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith [hB k]

/-- **The weights of the local partners on the side of the degrees are in the budget.** -/
lemma sum_wL6_le (hκc : κc ^ 2 ≤ 1) (hε : 0 ≤ ε) (hGC : G ≤ C) (hP : ∀ k σ i, 0 ≤ P k σ i)
    (hB : ∀ k, ssq (X k) + ∑ σ, ∑ i, P k σ i ≤ Λa) (hτ : 0 ≤ τ) (hX' : ∀ k, ssq (X' (gK m G k)) ≤ (1 + τ) * ssq (X k))
    (hfL : ∀ (k : Fin (2 ^ (m + 1))) (T : Finset (ℕ × ℕ)), ∑ σ, ∑ b ∈ T, fL α β C (m + 1) C₀ ε Q (keyD C k) σ b ^ 2 ≤
      (∑ k' ∈ univ.filter (κD C (2 ^ (m + 1)) · = keyD C k), ∑ σ, ∑ i, P k' σ i) / num (κD C (2 ^ (m + 1))) (keyD C k) +
        2 * ε * 2 ^ C₀)
    (hΛ : (1 + τ) * Λa + 2 * ε * 2 ^ C₀ ≤ Λ) (κ : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) :
    ∑ d, wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q κ d ^ 2 ≤ 1 := by
  by_cases hκ : κ.1 = 0 ∧ κ.2.1 = 1
  swap
  · have h0 : ∀ d, wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q κ d = 0 := fun d => by
      unfold wL6; rw [ite_eq_right]; intro h; exact absurd ⟨h.1, h.2.1⟩ hκ
    simp [h0]
  set a := κ.2.2
  set a' : ℕ × ℕ × ℕ := ((a.1 : ℕ), (a.2.1 : ℕ), (a.2.2 : ℕ))
  set D := Λ - ssq (X' (grpL (G := G) a))
  set V : TL C₀ C → Prop := fun d => C₀ + (a.1 : ℕ) ≤ m + 1 + d.2.1 ∧ sP m C₀ a.1 d.2.1 ≤ m
  set ψ : TL C₀ C → Fin 2 × (ℕ × ℕ) := fun d => (d.1, (sP m C₀ a.1 d.2.1, (d.2.2 : ℕ)))
  have hψ : ∀ d d', V d → V d' → ψ d = ψ d' → d = d' := by
    rintro ⟨σ, o, t⟩ ⟨σ', o', t'⟩ ⟨h1, -⟩ ⟨h1', -⟩ h
    simp only [ψ, sP, Prod.mk.injEq] at h h1 h1'
    obtain ⟨rfl, h2, h3⟩ := h
    have : o = o' := Fin.ext (by omega)
    subst this
    rw [Fin.ext h3]
  have e : ∀ d, wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q κ d ^ 2 =
      if V d then (κc * fL α β C (m + 1) C₀ ε Q a' (ψ d).1 (ψ d).2 / √D) ^ 2 else 0 := fun d => by
    unfold wL6
    split_ifs with h h' h'
    · rfl
    · exact absurd ⟨h.2.2.1, h.2.2.2⟩ h'
    · exact absurd ⟨hκ.1, hκ.2, h'⟩ h
    · simp
  rw [Finset.sum_congr rfl fun d _ => e d]
  rw [sum_ite_image V ψ hψ fun x => (κc * fL α β C (m + 1) C₀ ε Q a' x.1 x.2 / √D) ^ 2]
  refine sum_sq_div_sqrt_le (S := (univ.filter V).image ψ) (f := fun x => fL α β C (m + 1) C₀ ε Q a' x.1 x.2) (c := κc) (D := D)
    hκc ?_
  refine (sum_image_le_prod ((univ.filter V).image ψ) (fun σ b => fL α β C (m + 1) C₀ ε Q a' σ b ^ 2)
    fun _ _ => sq_nonneg _).trans ?_
  set T := ((univ.filter V).image ψ).image Prod.snd
  have hXa := ssq_X'_le hP hB hτ hX' (grpL (G := G) a)
  have hε2 : 0 ≤ 2 * ε * 2 ^ C₀ := by positivity
  rcases Nat.eq_zero_or_pos (num (κD C (2 ^ (m + 1))) a') with h0 | h0
  · simp only [fL_eq_zero h0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero]
    show 0 ≤ Λ - ssq (X' (grpL (G := G) a))
    linarith
  · obtain ⟨k₀, hk₀⟩ : ∃ k₀ : Fin (2 ^ (m + 1)), keyD C (k₀ : ℕ) = a' := by
      obtain ⟨k₀, hk⟩ := Finset.card_pos.1 h0
      exact ⟨k₀, (mem_filter.1 hk).2⟩
    have h1 := hfL k₀ T
    rw [hk₀] at h1
    set cls := univ.filter (κD C (2 ^ (m + 1)) · = a')
    have hc : (0 : ℝ) < cls.card := by exact_mod_cast h0
    have h2 : ∀ k' ∈ cls, ssq (X' (grpL (G := G) a)) ≤ (1 + τ) * ssq (X k') := fun k' hk' => by
      have e1 : grpL (G := G) a = gK m G k' := by
        rw [gK, ← grpL_clD hGC, clD_symm k' a (mem_filter.1 hk').2]
      rw [e1]; exact hX' k'
    have h3 : (cls.card : ℝ) * ssq (X' (grpL (G := G) a)) ≤ ∑ k' ∈ cls, (1 + τ) * ssq (X k') := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h2
    have h4 : ∑ k' ∈ cls, ((∑ σ, ∑ i, P k' σ i) + (1 + τ) * ssq (X k')) ≤ ∑ k' ∈ cls, (1 + τ) * Λa :=
      sum_le_sum fun k' _ => by
        have h5 := hB k'
        have h6 : 0 ≤ ∑ σ, ∑ i, P k' σ i := sum_nonneg fun σ _ => sum_nonneg fun i _ => hP k' σ i
        nlinarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h4
    have h5 : ssq (X' (grpL (G := G) a)) ≤ (∑ k' ∈ cls, (1 + τ) * ssq (X k')) / cls.card := by
      rw [le_div_iff₀ hc]; linarith [h3]
    have h6 : (∑ k' ∈ cls, ∑ σ, ∑ i, P k' σ i) / cls.card + (∑ k' ∈ cls, (1 + τ) * ssq (X k')) / cls.card ≤ (1 + τ) * Λa := by
      rw [← add_div, div_le_iff₀ hc]; linarith [h4]
    show _ ≤ Λ - ssq (X' (grpL (G := G) a))
    have h7 : (num (κD C (2 ^ (m + 1))) a' : ℝ) = cls.card := rfl
    rw [h7] at h1
    linarith

lemma fold_last' (e : Fin 2) (x : Bits (Fin m)) : fold e x (Fin.last m) = e := by simp [fold]

lemma unf_fold' (e : Fin 2) (x : Bits (Fin m)) : unf (fold e x) = x := funext fun t => by simp [unf, fold]

lemma lt_two_pow_of_half {i : ℕ} (h : i < 2 ^ (m + 1) / 2) : i < 2 ^ m := by
  rwa [pow_succ, Nat.mul_div_cancel _ two_pos] at h

/-- The group of a class of positions is the group of each label of the class. -/
lemma grpR_lab (hGC : G ≤ C + 1) (e : Fin 2) (b : Fin (m + 1) × Fin (2 ^ C)) (i : Fin (2 ^ (m + 1) / 2))
    (h : keyP C i = ((b.1 : ℕ), (b.2 : ℕ))) : grpR (G := G) (e, b) = gK m G (lab (2 ^ (m + 1)) e i) := by
  set x : Bits (Fin m) := finFunctionFinEquiv.symm ⟨i, lt_two_pow_of_half i.2⟩
  have hx : label x = i := label_symm _
  have h1 : clP C (unf (fold e x)) = b := by
    have h2 := keyP_label C x
    rw [hx, h] at h2
    simp only [Prod.mk.injEq] at h2
    rw [unf_fold']
    exact Prod.ext (Fin.ext h2.1.symm) (Fin.ext h2.2.symm)
  have h3 : lab (2 ^ (m + 1)) e i = finFunctionFinEquiv (fold e x) := by
    rw [fin_lab, fold_last']
    congr 1; ext; simp only [unf_fold', hx]
  rw [h3, gK, Equiv.symm_apply_apply, ← grpR_clP hGC, fold_last', h1]

variable {Y : Fin (2 ^ (m + 1)) → Fin 2 → Fin d → ℝ}

/-- **The weights of the local partners on the side of the positions are in the budget.** -/
lemma sum_wR6_le (hGC : G ≤ C + 1) (hQ : ∀ σ i k, 0 ≤ Q σ i k)
    (hB : ∀ σ e i, ssq (Y (lab (2 ^ (m + 1)) e i)) + ∑ k, Q σ i k ≤ Λa) (hτ : 0 ≤ τ)
    (hY' : ∀ j, ssq (Y' (gK m G j)) ≤ (1 + τ) * ssq (Y j))
    (hfR : ∀ σ (i : Fin (2 ^ (m + 1) / 2)) (S : Finset (ℕ × ℕ × ℕ)), ∑ a ∈ S, fR C (m + 1) C₀ ε Q σ (keyP C i) a ^ 2 ≤
      (∑ i' ∈ univ.filter (ιP C (2 ^ (m + 1) / 2) · = keyP C i), ∑ k, Q σ i' k) / num (ιP C (2 ^ (m + 1) / 2)) (keyP C i) +
        ε * (2 * C₀ + 1))
    (hΛ : (1 + τ) * Λa + ε * (2 * C₀ + 1) ≤ Λ) (κ : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) :
    ∑ d, wR6 (C₀ := C₀) (G := G) Λ ε Y' Q κ d ^ 2 ≤ 1 := by
  by_cases hκ : κ.1 = 0 ∧ κ.2.1 = 1 ∧ 0 < num (ιP C (2 ^ (m + 1) / 2)) ((κ.2.2.2.1 : ℕ), (κ.2.2.2.2 : ℕ))
  swap
  · have h0 : ∀ d, wR6 (C₀ := C₀) (G := G) Λ ε Y' Q κ d = 0 := fun d => by
      unfold wR6; rw [ite_eq_right]; intro h; exact absurd ⟨h.1, h.2.1, h.2.2.1⟩ hκ
    simp [h0]
  set σ := κ.2.2.1
  set b := κ.2.2.2
  set b' : ℕ × ℕ := ((b.1 : ℕ), (b.2 : ℕ))
  set D := Λ - Amax (G := G) Y' b
  set V : TL C₀ C → Prop := fun d => (b.1 : ℕ) + C₀ ≤ m + 1 + d.2.1 ∧ sP m C₀ b.1 d.2.1 ≤ m + 1
  set ψ : TL C₀ C → ℕ × ℕ × ℕ := fun d => (sP m C₀ b.1 d.2.1, (d.1 : ℕ), (d.2.2 : ℕ))
  have hψ : ∀ d d', V d → V d' → ψ d = ψ d' → d = d' := by
    rintro ⟨bp, o, t⟩ ⟨bp', o', t'⟩ ⟨h1, -⟩ ⟨h1', -⟩ h
    simp only [ψ, sP, Prod.mk.injEq] at h h1 h1'
    obtain ⟨h2, h3, h4⟩ := h
    have : o = o' := Fin.ext (by omega)
    subst this
    rw [Fin.ext h3, Fin.ext h4]
  have e : ∀ d, wR6 (C₀ := C₀) (G := G) Λ ε Y' Q κ d ^ 2 =
      if V d then (1 * fR C (m + 1) C₀ ε Q σ b' (ψ d) / √D) ^ 2 else 0 := fun d => by
    unfold wR6
    split_ifs with h h' h'
    · rw [one_mul]
    · exact absurd ⟨h.2.2.2.1, h.2.2.2.2⟩ h'
    · exact absurd ⟨hκ.1, hκ.2.1, hκ.2.2, h'⟩ h
    · simp
  rw [Finset.sum_congr rfl fun d _ => e d, sum_ite_image V ψ hψ fun x => (1 * fR C (m + 1) C₀ ε Q σ b' x / √D) ^ 2]
  refine sum_sq_div_sqrt_le (S := (univ.filter V).image ψ) (f := fun x => fR C (m + 1) C₀ ε Q σ b' x) (c := 1) (D := D)
    (by norm_num) ?_
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (2 ^ (m + 1) / 2), keyP C (i₀ : ℕ) = b' := by
    obtain ⟨i₀, hi⟩ := Finset.card_pos.1 hκ.2.2
    exact ⟨i₀, (mem_filter.1 hi).2⟩
  have h1 := hfR σ i₀ ((univ.filter V).image ψ)
  rw [hi₀] at h1
  set cls := univ.filter (ιP C (2 ^ (m + 1) / 2) · = b')
  have hc : (0 : ℝ) < cls.card := by exact_mod_cast hκ.2.2
  have h7 : (num (ιP C (2 ^ (m + 1) / 2)) b' : ℝ) = cls.card := rfl
  rw [h7] at h1
  have hA : ∀ e', ssq (Y' (grpR (G := G) (e', b))) ≤ Λ - ∑ a ∈ (univ.filter V).image ψ, fR C (m + 1) C₀ ε Q σ b' a ^ 2 := by
    intro e'
    have h2 : ∀ i' ∈ cls, ssq (Y' (grpR (G := G) (e', b))) ≤ (1 + τ) * ssq (Y (lab (2 ^ (m + 1)) e' i')) := fun i' hi' => by
      rw [grpR_lab hGC e' b i' (mem_filter.1 hi').2]; exact hY' _
    have h3 : (cls.card : ℝ) * ssq (Y' (grpR (G := G) (e', b))) ≤ ∑ i' ∈ cls, (1 + τ) * ssq (Y (lab (2 ^ (m + 1)) e' i')) := by
      rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum h2
    have h4 : ∑ i' ∈ cls, ((∑ k, Q σ i' k) + (1 + τ) * ssq (Y (lab (2 ^ (m + 1)) e' i'))) ≤ ∑ i' ∈ cls, (1 + τ) * Λa :=
      sum_le_sum fun i' _ => by
        have h5 := hB σ e' i'
        have h6 : 0 ≤ ∑ k, Q σ i' k := sum_nonneg fun k _ => hQ σ i' k
        nlinarith
    rw [sum_add_distrib, sum_const, nsmul_eq_mul] at h4
    have h5 : ssq (Y' (grpR (G := G) (e', b))) ≤ (∑ i' ∈ cls, (1 + τ) * ssq (Y (lab (2 ^ (m + 1)) e' i'))) / cls.card := by
      rw [le_div_iff₀ hc]; linarith [h3]
    have h6 : (∑ i' ∈ cls, ∑ k, Q σ i' k) / cls.card + (∑ i' ∈ cls, (1 + τ) * ssq (Y (lab (2 ^ (m + 1)) e' i'))) / cls.card ≤
        (1 + τ) * Λa := by
      rw [← add_div, div_le_iff₀ hc]; linarith [h4]
    linarith
  have h8 : Amax (G := G) Y' b ≤ Λ - ∑ a ∈ (univ.filter V).image ψ, fR C (m + 1) C₀ ε Q σ b' a ^ 2 := max_le (hA 0) (hA 1)
  show _ ≤ Λ - Amax (G := G) Y' b
  linarith

end Weights

end T6

end Jacobi
