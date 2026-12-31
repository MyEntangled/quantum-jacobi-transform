import Jacobi.Sign6

/-!
# The mean over the coins in the circuit of Theorem 6

The branch coin shows `1` with the chance `P`, the reflection coin never, and the coins of the phases with the chances of
their angles. In the branch `0`, the mean of the main part over the coins of the phases is the real part of the wave with
the phases; in the branch `1`, the mean is the one of the step of Theorem 1.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

namespace T6

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

local notation "Z" => Reg m W C₀ C ιE KQ

/-- The chances of all coins -/
def chances6 (P γ : ℝ) (θ : KQ → ℝ) : Coins m W ∅ ⊕ KQ → ℝ :=
  Sum.elim (chances P (fun _ => 0) γ) fun q => chance (θ q)

lemma weight_zero {T : Type*} [Fintype T] [DecidableEq T] (a : Bits T) : weight (fun _ => (0 : ℝ)) a = if a = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [weight]
  · obtain ⟨t, ht⟩ : ∃ t, a t ≠ 0 := by
      by_contra h'
      exact h (funext fun t => by by_contra h''; exact h' ⟨t, h''⟩)
    refine prod_eq_zero (mem_univ t) ?_
    rcases two (a t) with h1 | h1
    · exact absurd h1 ht
    · simp [h1]

section Parts

variable (A : unitaryGroup (Fin 2) ℂ) (aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ)
  (aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ) (wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ)
  (wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ) (k j : Bits (Fin (m + 1)))

/-- The sums `X_s` of the products of the weights of the main slots -/
def mainX (s : Fin 2) : ℝ := ∑ v : ιE, aL (0, clD C k) (some (s, v)) * aR (0, j (Fin.last m), clP C (unf j)) (some (s, v))

/-- The wave `C_0 + i S_1` -/
def wave : ℂ := (cs (m + 1) 0 (label k) (label j) : ℂ) + Complex.I * (if k = 0 then 0 else (cs (m + 1) 1 (label k) (label j) : ℂ))

/-- The rest part of the block in the branch `0` -/
def restPart : ℂ :=
  (√(1 - ∑ c₀, aL (0, clD C k) c₀ ^ 2) : ℂ) *
    ∑ g ∈ univ.filter (fun g : TG m C₀ C => validL g ∧ keyLg g = clD C k ∧ clP C (unf j) = (g.2.1, g.2.2.1)),
      (wL (0, 1, clD C k) (dLg g) : ℂ) * (((1 / √2 : ℝ) : ℂ) ^ (univ.filter (freeL g)).card *
        (((1 / √2 : ℝ) : ℂ) ^ (univ.filter fun u : Fin m => (u : ℕ) + C < g.2.1).card *
          ((wR (0, 1, g.1, (g.2.1, g.2.2.1)) (dRg g) : ℂ) * (cond A 1 g.1 (j (Fin.last m)) *
            (√(1 - ∑ x, aR (0, j (Fin.last m), (g.2.1, g.2.2.1)) x ^ 2) : ℂ)))))

end Parts

/-- The mean of the step of Theorem 1 -/
def endsPart (W : ℕ) (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2) (γ : ℝ)
    (k j : Bits (Fin (m + 1))) : ℂ :=
  (((δ (Sum.elim (snoc k) (una j))).val * ((ζ (Sum.elim (snoc k) (una j)) + 1) / 2 ^ W) *
    (wq γ ((label k).size + (label (unf j)).size - (m + 1)) * (1 / √2 * (1 / √2) ^ (label k).size * (1 / √2) ^ (label (unf j)).size)) : ℝ) : ℂ)

lemma re_sum_mul {T : Type*} [Fintype T] (w : T → ℝ) (a : ℂ) (f : T → ℂ) :
    ∑ t, (w t : ℂ) * ((a * f t).re : ℂ) = ((a * ∑ t, (w t : ℂ) * f t).re : ℂ) := by
  rw [mul_sum, Complex.re_sum, Complex.ofReal_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [mul_left_comm, Complex.re_ofReal_mul, Complex.ofReal_mul]

lemma abs_zq (sq : KQ → Fin 2) (oL oR : KQ → Option (Fin (m + 1))) (k j : Bits (Fin (m + 1))) (q : KQ) :
    zq sq oL oR k j q = 1 ∨ zq sq oL oR k j q = -1 := by
  unfold zq
  rcases sg_eq_or (sq q) with h1 | h1 <;> rcases sg_eq_or (digo k (oL q)) with h2 | h2 <;>
    rcases sg_eq_or (digo j (oR q)) with h3 | h3 <;> simp [h1, h2, h3]

variable {A : unitaryGroup (Fin 2) ℂ} {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2}
  {aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ} {aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ}
  {wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ}
  {wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ}
  {sq : KQ → Fin 2} {oL oR : KQ → Option (Fin (m + 1))}

/-- **The mean over the coins** of the block of the step -/
theorem entry_avg (U : LL m W C₀ C ιE KQ A aL wL fun y => ∑ q, (FsL oL q y : ℕ))
    (R : RL m W C₀ C ιE KQ A aR wR fun y => ∑ t, (FsR sq oR t y : ℕ)) (hA : IsHad A) (hζ : Small W ζ)
    (haL0 : ∀ κ, aL κ none = 0) (hw0 : ∀ κ, κ.2.1 = 0 → wL κ = 0)
    (hwJ : ∀ κ d, (∀ g, validL g → keyLg g = κ.2.2 → dLg g ≠ d) → wL κ d = 0) (hwR0 : ∀ κ, κ.2.1 = 0 → wR κ = 0)
    (haL1 : ∀ κ, κ.1 = 1 → aL κ = 0) (hwL1 : ∀ κ, κ.1 = 1 → wL κ = 0) (haR1 : ∀ κ, κ.1 = 1 → aR κ = 0)
    (hwR1 : ∀ κ, κ.1 = 1 → wR κ = 0) (P γ : ℝ) {θ : KQ → ℝ} (hθ : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1) (k j : Bits (Fin (m + 1))) :
    ∑ c, (weight (chances6 P γ θ) c : ℂ) * (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits Z) (Bits Z) ℂ) (zst k c) (zst j c) =
      (1 - P) * (((((mainX aL aR k j 0 : ℂ) - Complex.I * (mainX aL aR k j 1 : ℂ)) * wave k j *
        (((1 / ∏ q, (Real.cos (θ q) + Real.sin (θ q)) : ℝ) : ℂ) *
          Complex.exp ((∑ q, θ q * zq sq oL oR k j q : ℝ) * Complex.I))).re : ℂ) + restPart A aL aR wL wR k j) +
      P * endsPart W ζ δ γ k j := by
  have hsgL (y : Bits Z) (h : mainOf y = 0) : (fun y => ∑ q, (FsL oL q y : ℕ)) y = 0 := sum_FsL_eq_zero h
  have hsgR (y : Bits Z) (h : mainOf y = 0) : (fun y => ∑ t, (FsR sq oR t y : ℕ)) y = 0 := sum_FsR_eq_zero h
  set f : Bits (Coins m W ∅) → ℂ := fun c₁ => ∑ c₂, (weight (fun q => chance (θ q)) c₂ : ℂ) *
    (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits Z) (Bits Z) ℂ) (zst k (Sum.elim c₁ c₂)) (zst j (Sum.elim c₁ c₂)) with hf
  have h1 : ∑ c, (weight (chances6 P γ θ) c : ℂ) * (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits Z) (Bits Z) ℂ) (zst k c) (zst j c) =
      ∑ c₁, (weight (chances P (fun _ => 0) γ) c₁ : ℂ) * f c₁ := by
    rw [sum_bits, sum_comm]
    refine sum_congr rfl fun c₁ _ => ?_
    rw [hf, mul_sum]
    refine sum_congr rfl fun c₂ _ => ?_
    rw [chances6, weight_sum, Complex.ofReal_mul, mul_assoc]
  rw [h1]
  refine sum_coins P (fun _ => 0) γ f (fun e B => ?_) fun a => ?_
  · rw [Fintype.sum_eq_single 0 fun a ha => by rw [weight_zero, ite_eq_right ha, Complex.ofReal_zero, zero_mul],
      weight_zero, ite_eq_left rfl, Complex.ofReal_one, one_mul]
    have h2 (c₂ : Bits KQ) : (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits Z) (Bits Z) ℂ) (zst k (Sum.elim (coins 0 0 e B) c₂))
        (zst j (Sum.elim (coins 0 0 e B) c₂)) =
        ((((mainX aL aR k j 0 : ℂ) - Complex.I * (mainX aL aR k j 1 : ℂ)) * wave k j *
          ∏ q, if c₂ q = 1 then Complex.I * (zq sq oL oR k j q : ℂ) else 1).re : ℂ) + restPart A aL aR wL wR k j := by
      rw [block0 (c := Sum.elim (coins 0 0 e B) c₂) U R hA hw0 hwJ hsgL hwR0 hsgR rfl rfl k j]
      rw [main_sum _ _ (haL0 _) k j]
      rfl
    simp only [hf, h2, mul_add, sum_add_distrib, re_sum_mul, ← sum_mul, ← Complex.ofReal_sum, sum_weight, Complex.ofReal_one, one_mul]
    rw [mean_coins θ hθ _ (abs_zq sq oL oR k j)]
  · have h2 (e : Bits (Fin (m + 3) ⊕ Unit)) (B : Bits (Fin (W + 1))) :
        f (coins 1 a e B) = step0 A ζ δ (coins 1 a e B) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) := by
      rw [hf, ← sum_weight_mul (fun q => chance (θ q)) (step0 A ζ δ (coins 1 a e B) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0))]
      exact sum_congr rfl fun c₂ _ => by rw [block1 (c := Sum.elim (coins 1 a e B) c₂) U R haL1 hwL1 hsgL haR1 hwR1 hsgR rfl k j]; rfl
    simp only [h2]
    exact mean_ends hA _ _ _ _ hζ δ γ k j a

end T6

end Jacobi
