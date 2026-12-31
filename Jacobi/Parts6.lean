import Jacobi.Weights6
import Jacobi.Avg6

/-!
# The two parts of the block of the step of Theorem 6 with the weights from the encodings
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

namespace T6

section Support

variable {α β : ℝ} {m C₀ C G : ℕ} {ι : Type} [Fintype ι] {Λ κc ε : ℝ}
  {X' Y' : Bits (Fin (m + 1 - lowL m G)) → Fin 2 → ι → ℝ} {Q : Fin 2 → Fin (2 ^ (m + 1) / 2) → Fin (2 ^ (m + 1)) → ℝ}

lemma aL6_none (κ : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) : aL6 (G := G) Λ X' κ none = 0 := by
  unfold aL6; split_ifs <;> rfl

lemma aL6_one (κ : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) (h : κ.1 = 1) : aL6 (G := G) Λ X' κ = 0 :=
  funext fun c => by unfold aL6; rw [ite_eq_right (by rw [h]; decide)]; rfl

lemma aR6_one (κ : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) (h : κ.1 = 1) : aR6 (G := G) Λ Y' κ = 0 :=
  funext fun c => by unfold aR6; rw [ite_eq_right (by rw [h]; decide)]; rfl

lemma wL6_zero (κ : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) (h : κ.2.1 = 0) :
    wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q κ = 0 :=
  funext fun d => by unfold wL6; rw [ite_eq_right fun h' => absurd (h ▸ h'.2.1) (by decide)]; rfl

lemma wL6_one (κ : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) (h : κ.1 = 1) :
    wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q κ = 0 :=
  funext fun d => by unfold wL6; rw [ite_eq_right fun h' => absurd (h ▸ h'.1) (by decide)]; rfl

lemma wR6_zero (κ : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) (h : κ.2.1 = 0) :
    wR6 (C₀ := C₀) (G := G) Λ ε Y' Q κ = 0 :=
  funext fun d => by unfold wR6; rw [ite_eq_right fun h' => absurd (h ▸ h'.2.1) (by decide)]; rfl

lemma wR6_one (κ : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C))) (h : κ.1 = 1) :
    wR6 (C₀ := C₀) (G := G) Λ ε Y' Q κ = 0 :=
  funext fun d => by unfold wR6; rw [ite_eq_right fun h' => absurd (h ▸ h'.1) (by decide)]; rfl

/-- The weights of the local partners vanish where no triple has the class and the local index. -/
lemma wL6_J (κ : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C))) (d : TL C₀ C)
    (h : ∀ g, validL g → keyLg g = κ.2.2 → dLg g ≠ d) : wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q κ d = 0 := by
  obtain ⟨κ₁, κ₂, s, b, t⟩ := κ
  obtain ⟨σ, o, t'⟩ := d
  unfold wL6
  rw [ite_eq_right]
  rintro ⟨-, -, h1, h2⟩
  simp only at h1 h2 h
  have hs := s.2
  refine h (σ, ⟨sP m C₀ s o, by omega⟩, t', o, b, t) ⟨?_, ?_⟩ ?_ rfl
  · simp only [sP]; omega
  · simp only [sizeD, sP]; omega
  · simp only [keyLg, sizeD, sP, Prod.mk.injEq, and_true]
    exact Fin.ext (by rw [Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega) |>.trans (by omega))

end Support


/-! ### The main part -/

section Main

variable {α β : ℝ} {m C G : ℕ} {ι : Type} [Fintype ι] {Λ : ℝ} {X' Y' : Bits (Fin (m + 1 - lowL m G)) → Fin 2 → ι → ℝ}

/-- **The main slots give the phase of the top digits.** -/
lemma mainX_eq (hΛ : 0 < Λ) (hGC : G ≤ C) (hXY : Enc X' Y' (phiG α β m G)) (k j : Bits (Fin (m + 1))) :
    (mainX (aL6 (C := C) (G := G) Λ X') (aR6 (G := G) Λ Y') k j 0 : ℂ) - Complex.I * (mainX (aL6 (C := C) (G := G) Λ X') (aR6 (G := G) Λ Y') k j 1 : ℂ) =
      Complex.exp ((a α β (2 ^ (m + 1)) (label (hiPart (lowL m G) k)) * b α β (2 ^ (m + 1)) (label (hiPart (lowL m G) j)) : ℝ) * Complex.I) / Λ := by
  have e (s : Fin 2) : mainX (aL6 (C := C) (G := G) Λ X') (aR6 (G := G) Λ Y') k j s =
      (∑ v, X' (topB m G k) s v * Y' (topB m G j) s v) / Λ := by
    simp only [mainX, aL6, aR6, ite_true, Option.elim]
    rw [grpL_clD hGC, grpR_clP (by omega), sum_div]
    refine sum_congr rfl fun v _ => ?_
    rw [div_mul_div_comm, Real.mul_self_sqrt hΛ.le]
  obtain ⟨h0, h1⟩ := hXY (topB m G k) (topB m G j)
  rw [e, e, h0, h1]
  simp only [phiG, extB_topB]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  push_cast
  field_simp
  ring

end Main

/-! ### The rest part -/

section Rest

variable {m C₀ C : ℕ}

/-- The triple of the window with the sign `σ` for the degree `k` and the position `j` -/
def gOf (k j : Bits (Fin (m + 1))) (σ : Fin 2) : TG m C₀ C :=
  (σ, (clP C (unf j)).1, (clP C (unf j)).2, Fin.ofNat (2 * C₀ + 1) ((label k).size + (label (unf j)).size + C₀ - (m + 1)),
    (clD C k).2.1, (clD C k).2.2)

/-- The triples of the window for a degree and a position: one for each sign, if the sizes are in the window -/
lemma filter_eq (k j : Bits (Fin (m + 1))) :
    univ.filter (fun g : TG m C₀ C => validL g ∧ keyLg g = clD C k ∧ clP C (unf j) = (g.2.1, g.2.2.1)) =
      if Win (m + 1) C₀ (label k).size (label (unf j)).size then univ.image (gOf (C₀ := C₀) (C := C) k j) else ∅ := by
  ext ⟨σ, s', t', o, b, t⟩
  simp only [mem_filter, mem_univ, true_and]
  have h1 : ((clD C k).1 : ℕ) = (label k).size := rfl
  have h2 : ((clP C (unf j)).1 : ℕ) = (label (unf j)).size := rfl
  have hs := (clD C k).1.2
  have hs' := s'.2
  have ho := o.2
  have e1 : (keyLg (σ, s', t', o, b, t) = clD C k ∧ clP C (unf j) = (s', t')) ↔
      (m + 1 + o - s' - C₀) % (m + 2) = (label k).size ∧ b = (clD C k).2.1 ∧ t = (clD C k).2.2 ∧
        (label (unf j)).size = s' ∧ (clP C (unf j)).2 = t' := by
    simp only [keyLg, sizeD, Prod.ext_iff, Fin.ext_iff (a := Fin.ofNat _ _), Fin.val_ofNat, h1, Fin.ext_iff (a := (clP C (unf j)).1), h2]
    tauto
  rw [e1]
  simp only [validL, sizeD]
  split_ifs with hW
  · simp only [mem_image, mem_univ, true_and, gOf, Prod.ext_iff, Fin.ext_iff (b := o), Fin.val_ofNat, Fin.ext_iff (b := s'), h2]
    unfold Win at hW
    constructor
    · rintro ⟨⟨hv1, hv2⟩, h3, h4, h5, h6, h7⟩
      exact ⟨σ, rfl, h6, h7, by rw [Nat.mod_eq_of_lt (by omega)] at h3 ⊢; omega, h4.symm, h5.symm⟩
    · rintro ⟨σ', -, h6, h7, h3, h4, h5⟩
      rw [Nat.mod_eq_of_lt (by omega)] at h3
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.mod_eq_of_lt (by omega)]; omega, h4.symm, h5.symm, h6, h7⟩
  · simp only [Finset.notMem_empty, iff_false, not_and]
    intro hv h3 _ _ h6 _
    rw [Nat.mod_eq_of_lt (by omega)] at h3
    exact hW ⟨by omega, by omega⟩

lemma card_freeL (k j : Bits (Fin (m + 1))) (σ : Fin 2) (hW : Win (m + 1) C₀ (label k).size (label (unf j)).size) :
    (univ.filter (freeL (gOf (C₀ := C₀) (C := C) k j σ))).card = (label k).size - C - 1 := by
  have h1 : (label k).size ≤ m + 1 := Nat.size_le.2 (label_lt k)
  have h2 : ((clP C (unf j)).1 : ℕ) = (label (unf j)).size := rfl
  unfold Win at hW
  have e : sizeD (gOf (C₀ := C₀) (C := C) k j σ) = (label k).size := by
    simp only [sizeD, gOf, Fin.val_ofNat, h2]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have e2 : univ.filter (freeL (gOf (C₀ := C₀) (C := C) k j σ)) = univ.filter fun u : Fin (m + 1) => 1 ≤ (u : ℕ) ∧ (u : ℕ) + C < (label k).size :=
    filter_congr fun u _ => by rw [freeL, e]
  rw [e2, card_filter_fin (fun u => 1 ≤ u ∧ u + C < (label k).size),
    show (range (m + 1)).filter (fun u => 1 ≤ u ∧ u + C < (label k).size) = Ico 1 ((label k).size - C) from
      Finset.ext fun u => by simp only [mem_filter, mem_range, mem_Ico]; omega, Nat.card_Ico]

lemma card_lowP (j : Bits (Fin (m + 1))) :
    (univ.filter fun u : Fin m => (u : ℕ) + C < ((clP C (unf j)).1 : ℕ)).card = (label (unf j)).size - C := by
  have h1 : (label (unf j)).size ≤ m := Nat.size_le.2 (label_lt _)
  rw [card_filter_fin (fun u => u + C < ((clP C (unf j)).1 : ℕ)),
    show (range m).filter (fun u => u + C < ((clP C (unf j)).1 : ℕ)) = range ((label (unf j)).size - C) from
      Finset.ext fun u => by simp only [mem_filter, mem_range]; change _ ∧ u + C < (label (unf j)).size ↔ _; omega, card_range]

variable {α β : ℝ} {G : ℕ} {ι : Type} [Fintype ι] {Λ κc ε : ℝ}
  {X' Y' : Bits (Fin (m + 1 - lowL m G)) → Fin 2 → ι → ℝ} {Q : Fin 2 → Fin (2 ^ (m + 1) / 2) → Fin (2 ^ (m + 1)) → ℝ}

lemma sqrt_aL6 (hΛ : 0 < Λ) (a : Fin (m + 2) × Fin 2 × Fin (2 ^ C)) :
    √(1 - ∑ c, aL6 (G := G) Λ X' (0, a) c ^ 2) = √(Λ - ssq (X' (grpL (G := G) a))) / √Λ := by
  rw [sum_TM]
  simp only [aL6, ite_true, Option.elim, div_pow, Real.sq_sqrt hΛ.le]
  have e : ∑ s, ∑ v, X' (grpL (G := G) a) s v ^ 2 / Λ = ssq (X' (grpL (G := G) a)) / Λ := by
    simp only [ssq, Finset.sum_div]
  rw [e, zero_pow two_ne_zero, zero_add, ← Real.sqrt_div' _ hΛ.le, sub_div, div_self hΛ.ne']

lemma sqrt_aR6 (hΛ : 0 < Λ) (e : Fin 2) (b : Fin (m + 1) × Fin (2 ^ C)) :
    √(1 - ∑ c, aR6 (G := G) Λ Y' (0, e, b) c ^ 2) = √(Λ - Amax (G := G) Y' b) / √Λ := by
  rw [sum_aR6 hΛ, ite_eq_left rfl, ← Real.sqrt_div' _ hΛ.le, sub_div, div_self hΛ.ne']

/-- The weight of the local partner on the side of the degrees at a triple of the window -/
lemma wL6_gOf (k j : Bits (Fin (m + 1))) (σ : Fin 2) (hW : Win (m + 1) C₀ (label k).size (label (unf j)).size) :
    wL6 (α := α) (β := β) (C₀ := C₀) (G := G) Λ κc ε X' Q (0, 1, clD C k) (dLg (gOf (C₀ := C₀) (C := C) k j σ)) =
      κc * fL α β C (m + 1) C₀ ε Q (keyD C (label k)) σ (keyP C (label (unf j))) / √(Λ - ssq (X' (grpL (G := G) (clD C k)))) := by
  have h1 : ((clD C k).1 : ℕ) = (label k).size := rfl
  have h2 : (label (unf j)).size ≤ m := Nat.size_le.2 (label_lt _)
  unfold Win at hW
  have e : ((dLg (gOf (C₀ := C₀) (C := C) k j σ)).2.1 : ℕ) = (label k).size + (label (unf j)).size + C₀ - (m + 1) := by
    simp only [dLg, gOf, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  unfold wL6
  rw [ite_eq_left ⟨rfl, rfl, by rw [h1, e]; omega, by rw [sP, h1, e]; omega⟩]
  have e2 : sP m C₀ ((clD C k).1 : ℕ) ((dLg (gOf (C₀ := C₀) (C := C) k j σ)).2.1 : ℕ) = (label (unf j)).size := by
    rw [sP, h1, e]; omega
  show κc * fL α β C (m + 1) C₀ ε Q (keyD C (label k)) σ
    (sP m C₀ ((clD C k).1 : ℕ) ((dLg (gOf (C₀ := C₀) (C := C) k j σ)).2.1 : ℕ), ((clP C (unf j)).2 : ℕ)) / _ = _
  rw [e2]
  rfl

lemma num_clP_pos (j : Bits (Fin (m + 1))) :
    0 < num (ιP C (2 ^ (m + 1) / 2)) (((clP C (unf j)).1 : ℕ), ((clP C (unf j)).2 : ℕ)) :=
  card_pos.2 ⟨⟨label (unf j), label_unf_lt j⟩, mem_filter.2 ⟨mem_univ _, rfl⟩⟩

/-- The weight of the local partner on the side of the positions at a triple of the window -/
lemma wR6_gOf (k j : Bits (Fin (m + 1))) (σ : Fin 2) (hW : Win (m + 1) C₀ (label k).size (label (unf j)).size) :
    wR6 (C₀ := C₀) (G := G) Λ ε Y' Q (0, 1, (gOf (C₀ := C₀) (C := C) k j σ).1,
      ((gOf (C₀ := C₀) (C := C) k j σ).2.1, (gOf (C₀ := C₀) (C := C) k j σ).2.2.1)) (dRg (gOf (C₀ := C₀) (C := C) k j σ)) =
      fR C (m + 1) C₀ ε Q σ (keyP C (label (unf j))) (keyD C (label k)) / √(Λ - Amax (G := G) Y' (clP C (unf j))) := by
  have h1 : ((clP C (unf j)).1 : ℕ) = (label (unf j)).size := rfl
  have h2 : (label k).size ≤ m + 1 := Nat.size_le.2 (label_lt _)
  unfold Win at hW
  have e : ((dRg (gOf (C₀ := C₀) (C := C) k j σ)).2.1 : ℕ) = (label k).size + (label (unf j)).size + C₀ - (m + 1) := by
    simp only [dRg, gOf, Fin.val_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e2 : sP m C₀ ((clP C (unf j)).1 : ℕ) ((dRg (gOf (C₀ := C₀) (C := C) k j σ)).2.1 : ℕ) = (label k).size := by
    rw [sP, h1, e]; omega
  unfold wR6
  rw [ite_eq_left ⟨rfl, rfl, num_clP_pos j, by change ((clP C (unf j)).1 : ℕ) + C₀ ≤ m + 1 + _; rw [h1, e]; omega,
    by change sP m C₀ ((clP C (unf j)).1 : ℕ) _ ≤ m + 1; rw [e2]; exact h2⟩]
  show fR C (m + 1) C₀ ε Q σ (keyP C (label (unf j)))
    (sP m C₀ ((clP C (unf j)).1 : ℕ) ((dRg (gOf (C₀ := C₀) (C := C) k j σ)).2.1 : ℕ), ((clD C k).2.1 : ℕ), ((clD C k).2.2 : ℕ)) / _ = _
  rw [e2]
  rfl

lemma sqrt_pow_mul_inv (n : ℕ) : √((2 : ℝ) ^ n) * (1 / √2) ^ n = 1 := by
  rw [show (2 : ℝ) ^ n = (√2 ^ n) ^ 2 by rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt two_pos.le],
    Real.sqrt_sq (by positivity), ← mul_pow, mul_one_div_cancel (by positivity), one_pow]

/-- **The rest part** is the remainder at the smallest labels of the two classes, in the window. -/
lemma restPart_eq {A : unitaryGroup (Fin 2) ℂ} (hA : IsHad A) (hC : 1 ≤ C) (hΛ : 0 < Λ)
    (hX : ∀ γ, ssq (X' γ) < Λ) (hY : ∀ b : Fin (m + 1) × Fin (2 ^ C), Amax (G := G) Y' b < Λ)
    (hfLR : ∀ (k : Fin (2 ^ (m + 1))) σ (i : Fin (2 ^ (m + 1) / 2)), fL α β C (m + 1) C₀ ε Q (keyD C k) σ (keyP C i) *
      fR C (m + 1) C₀ ε Q σ (keyP C i) (keyD C k) = if Win (m + 1) C₀ (k : ℕ).size (i : ℕ).size then
        Rp α β (2 ^ (m + 1)) (cK C k) σ (cI C i) * √(num (κD C (2 ^ (m + 1))) (keyD C k) * num (ιP C (2 ^ (m + 1) / 2)) (keyP C i)) else 0)
    (k j : Bits (Fin (m + 1))) :
    restPart A (aL6 (C := C) (G := G) Λ X') (aR6 (C := C) (G := G) Λ Y') (wL6 (α := α) (β := β) (C₀ := C₀) (C := C) (G := G) Λ κc ε X' Q)
      (wR6 (C₀ := C₀) (C := C) (G := G) Λ ε Y' Q) k j =
      ((κc / Λ * if Win (m + 1) C₀ (label k).size (label (unf j)).size then
        R α β (2 ^ (m + 1)) (cK C (finFunctionFinEquiv k)) (lab (2 ^ (m + 1)) (j (Fin.last m)) (cI C ⟨label (unf j), label_unf_lt j⟩))
        else 0 : ℝ) : ℂ) := by
  unfold restPart
  rw [filter_eq]
  split_ifs with hW
  swap
  · simp
  rw [sum_image fun σ _ σ' _ h => congrArg Prod.fst h]
  set e := j (Fin.last m)
  set k' : Fin (2 ^ (m + 1)) := finFunctionFinEquiv k
  set i' : Fin (2 ^ (m + 1) / 2) := ⟨label (unf j), label_unf_lt j⟩
  set DX := Λ - ssq (X' (grpL (G := G) (clD C k)))
  set DY := Λ - Amax (G := G) Y' (clP C (unf j))
  set n₁ := (label k).size - C - 1
  set n₂ := (label (unf j)).size - C
  have hDX : √DX ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 (hX _))).ne'
  have hDY : √DY ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 (hY _))).ne'
  have hL : √Λ ≠ 0 := (Real.sqrt_pos.2 hΛ).ne'
  set cnd : Fin 2 → ℝ := fun σ => if σ = 1 ∧ e = 1 then -(1 / √2) else 1 / √2
  have hcnd (σ : Fin 2) : cond A 1 (gOf (C₀ := C₀) (C := C) k j σ).1 e = (cnd σ : ℂ) := by
    show cond A 1 σ e = _
    rw [hA]
  have hsR (σ : Fin 2) : √(1 - ∑ x, aR6 (G := G) Λ Y' (0, e, ((gOf (C₀ := C₀) (C := C) k j σ).2.1, (gOf (C₀ := C₀) (C := C) k j σ).2.2.1)) x ^ 2) =
      √DY / √Λ := sqrt_aR6 hΛ e (clP C (unf j))
  have hc₂ (σ : Fin 2) : (univ.filter fun u : Fin m => (u : ℕ) + C < ((gOf (C₀ := C₀) (C := C) k j σ).2.1 : ℕ)).card = n₂ := card_lowP j
  have hnD : (num (κD C (2 ^ (m + 1))) (keyD C k') : ℝ) = 2 ^ n₁ := by
    rw [num_keyD hC k' (Nat.pow_le_pow_right two_pos (Nat.size_le.2 k'.2))]; push_cast; rfl
  have hnP : (num (ιP C (2 ^ (m + 1) / 2)) (keyP C i') : ℝ) = 2 ^ n₂ := by
    have h1 : ((i' : ℕ)).size ≤ m := Nat.size_le.2 (label_lt _)
    have h2 : 2 ^ m ≤ 2 ^ (m + 1) / 2 := by rw [pow_succ, Nat.mul_div_cancel _ two_pos]
    rw [num_keyP hC i' ((Nat.pow_le_pow_right two_pos h1).trans h2)]; push_cast; rfl
  have h1 (σ : Fin 2) : fL α β C (m + 1) C₀ ε Q (keyD C (label k)) σ (keyP C (label (unf j))) *
      fR C (m + 1) C₀ ε Q σ (keyP C (label (unf j))) (keyD C (label k)) = Rp α β (2 ^ (m + 1)) (cK C k') σ (cI C i') * √(2 ^ n₁ * 2 ^ n₂) := by
    have h2 := hfLR k' σ i'
    rw [ite_eq_left (show Win (m + 1) C₀ (k' : ℕ).size (i' : ℕ).size from hW), hnD, hnP] at h2
    exact h2
  have h2 (σ : Fin 2) : κc * fL α β C (m + 1) C₀ ε Q (keyD C (label k)) σ (keyP C (label (unf j))) / √DX *
      ((1 / √2) ^ n₁ * ((1 / √2) ^ n₂ * (fR C (m + 1) C₀ ε Q σ (keyP C (label (unf j))) (keyD C (label k)) / √DY *
        (cnd σ * (√DY / √Λ))))) = κc / (√DX * √Λ) * (Rp α β (2 ^ (m + 1)) (cK C k') σ (cI C i') * cnd σ) := by
    calc _ = κc / (√DX * √Λ) * ((fL α β C (m + 1) C₀ ε Q (keyD C (label k)) σ (keyP C (label (unf j))) *
          fR C (m + 1) C₀ ε Q σ (keyP C (label (unf j))) (keyD C (label k))) * ((1 / √2) ^ n₁ * (1 / √2) ^ n₂) * cnd σ) := by
          field_simp
      _ = _ := by
          rw [h1, Real.sqrt_mul (by positivity), mul_assoc (Rp _ _ _ _ _ _), mul_mul_mul_comm, sqrt_pow_mul_inv, sqrt_pow_mul_inv,
            mul_one, mul_one]
  simp only [wL6_gOf k j _ hW, card_freeL k j _ hW, hc₂, wR6_gOf k j _ hW, hcnd, hsR, sqrt_aL6 hΛ]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
  congr 1
  rw [sum_congr rfl fun σ _ => h2 σ, ← mul_sum, Fin.sum_univ_two, R_lab_Rp]
  have h3 : √Λ * √Λ = Λ := Real.mul_self_sqrt hΛ.le
  have h4 : √2 * (1 / √2) = 1 := mul_one_div_cancel (by positivity)
  rcases two e with he | he
  · have hc : cnd 0 = 1 / √2 ∧ cnd 1 = 1 / √2 := by simp [cnd, he]
    rw [hc.1, hc.2, he]
    field_simp
    rw [Real.sq_sqrt hΛ.le, show √(Λ - ssq (X' (grpL (G := G) (clD C k)))) = √DX from rfl]
    simp only [Fin.val_zero, pow_zero]
    ring
  · have hc : cnd 0 = 1 / √2 ∧ cnd 1 = -(1 / √2) := by simp [cnd, he]
    rw [hc.1, hc.2, he]
    field_simp
    rw [Real.sq_sqrt hΛ.le, show √(Λ - ssq (X' (grpL (G := G) (clD C k)))) = √DX from rfl]
    simp only [Fin.val_one, pow_one]
    ring

end Rest

/-! ### The wave -/

section Wave

variable {α β : ℝ} {m : ℕ}

open scoped Matrix.Norms.L2Operator

/-- **The wave with the phase `a_k b_j` is the main part `L`.** -/
lemma re_wave (k j : Bits (Fin (m + 1))) :
    (wave k j * Complex.exp ((a α β (2 ^ (m + 1)) (label k) * b α β (2 ^ (m + 1)) (label j) : ℝ) * Complex.I)).re =
      L α β (2 ^ (m + 1)) (finFunctionFinEquiv k) (finFunctionFinEquiv j) := by
  have hN : ((2 ^ (m + 1) : ℕ) : ℝ) = 2 ^ (m + 1) := by push_cast; rfl
  have ek : ((finFunctionFinEquiv k : ℕ)) = label k := rfl
  have ej : ((finFunctionFinEquiv j : ℕ)) = label j := rfl
  simp only [wave, L, of_apply, cs]
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ek, ej, hN]
  change _ = if label k = 0 then _ else _
  by_cases hk : k = 0
  · have h0 : label k = 0 := (label_eq_zero_iff k).2 hk
    rw [ite_eq_left hk]
    simp only [h0, ite_true, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, CharP.cast_eq_zero]
  · have h0 : label k ≠ 0 := fun h => hk ((label_eq_zero_iff k).1 h)
    rw [ite_eq_right hk]
    simp only [h0, ite_false, show (1 : Fin 2) ≠ 0 by decide, ite_true, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
    rw [Real.cos_add, Real.sqrt_div' _ (by positivity : (0 : ℝ) ≤ 2 ^ (m + 1))]
    unfold ang
    ring

lemma snoc_injective (s : Fin 2) : Function.Injective fun k : Bits (Fin (m + 1)) => (Fin.snoc k s : Bits (Fin (m + 1 + 1))) :=
  fun k k' h => funext fun t => by simpa using congrFun h t.castSucc

/-- **The wave has at most the norm `2`:** it consists of blocks of the cosine-sine transform. -/
lemma norm_wave_le : ‖(of fun k j => wave k j : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ)‖ ≤ 2 := by
  have hU : ‖cosSin (m + 1)‖ ≤ 1 := norm_le_one_of_unitary exact_cosSin.unitary
  set Cc : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ := (cosSin (m + 1)).submatrix
    (fun k : Bits (Fin (m + 1)) => (Fin.snoc k 0 : Bits (Fin (m + 1 + 1)))) fun k : Bits (Fin (m + 1)) => (Fin.snoc k 0 : Bits (Fin (m + 1 + 1)))
  set Sc : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ := (cosSin (m + 1)).submatrix
    (fun k : Bits (Fin (m + 1)) => (Fin.snoc k 1 : Bits (Fin (m + 1 + 1)))) fun k : Bits (Fin (m + 1)) => (Fin.snoc k 1 : Bits (Fin (m + 1 + 1)))
  set D : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ := diagonal fun k => if k = 0 then 0 else 1
  have e : (of fun k j => wave k j : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ) = Cc + Complex.I • (D * Sc) := by
    refine Matrix.ext fun k j => ?_
    rw [Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul, Matrix.of_apply]
    simp only [Cc, Sc]
    rw [Matrix.submatrix_apply, Matrix.submatrix_apply, cosSin_snoc, cosSin_snoc, ite_eq_left rfl, ite_eq_left rfl, wave, smul_eq_mul]
    split_ifs <;> simp
  have h1 : ‖Cc‖ ≤ 1 := (norm_submatrix_le _ (snoc_injective 0) (snoc_injective 0)).trans hU
  have h2 : ‖Sc‖ ≤ 1 := (norm_submatrix_le _ (snoc_injective 1) (snoc_injective 1)).trans hU
  have h3 : ‖D‖ ≤ 1 := by
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k; split_ifs <;> simp
  rw [e]
  calc _ ≤ ‖Cc‖ + ‖Complex.I • (D * Sc)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := add_le_add h1 (by rw [norm_smul, Complex.norm_I, one_mul]; exact norm_mul_le_one h3 h2)
    _ = 2 := by norm_num

end Wave

end T6

end Jacobi
