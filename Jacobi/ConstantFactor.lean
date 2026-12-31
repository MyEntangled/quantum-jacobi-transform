import Jacobi.Amp
import Jacobi.Step6

/-!
# Theorem 6: the constant factor

One step approximates `sin(π/2M) V` (`T6.exists_step6`). Exact amplitude amplification with `M = 2r + 1` uses then gives `V`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

variable {α β : ℝ}

/-- If `Λ_N ≤ Λ₀ < 1 / sin(π/2M)` on a set of sizes, there are circuits for `V` with `M` exact Fourier transforms on these sizes. -/
theorem exists_exact6 (hα : -1 < α) (hβ : -1 < β) {M : ℕ} (hM : Odd M) {𝒩 : Set ℕ} {Λ₀ : ℝ}
    (hΛ₀ : Λ₀ < 1 / Real.sin (Real.pi / (2 * M))) (h𝒩 : ∀ N ∈ 𝒩, LambdaN α β N ≤ Λ₀) : ∃ K, ExactOn α β 𝒩 M K := by
  obtain ⟨r, rfl⟩ := hM
  set φ : ℝ := Real.pi / (2 * ((2 * r + 1 : ℕ) : ℝ))
  have hr : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have hφ : (2 * r + 1) * φ = Real.pi / 2 := by simp only [φ]; push_cast; field_simp
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by push_cast; linarith))
  obtain ⟨K, hK⟩ := T6.exists_step6 hα hβ hs hΛ₀ h𝒩
  refine ⟨13 ^ r * (100 * (r + 1) * (K + 1)), fun m p hm hp hN => ?_⟩
  obtain ⟨κ, _, _, e, W, h1, h2, h3⟩ := hK m p hm hp hN
  have hc : star ((-1) ^ r : ℂ) * (-1) ^ r = 1 := by rw [star_pow, star_neg, star_one, ← mul_pow, neg_one_mul, neg_neg, one_pow]
  have h4 : 1 ≤ 13 ^ r := Nat.one_le_pow _ _ (by norm_num)
  have h5 : K ≤ 100 * (r + 1) * (K + 1) := by nlinarith
  refine ⟨κ, inferInstance, inferInstance, e, ((-1) ^ r : ℂ) • amplify W (1 - (2 : ℂ) • (basis (load e) * (basis (load e))ᴴ)) r,
    h1.trans (Nat.mul_le_mul_right _ (h5.trans (Nat.le_mul_of_pos_left _ h4))), ?_, ?_⟩
  · have h6 : 1 ≤ m + p ^ 2 := by omega
    have h7 : m + p ^ 2 ≤ m + p ^ 3 := Nat.add_le_add_left (Nat.pow_le_pow_right hp (by omega)) m
    have h8 := ((h2.mono le_rfl (by omega : _ ≤ 2 * (K * (m + p ^ 2)) + 2)).amplify ((exact_reflection e).mono le_rfl (by omega)) r).mul
      ((exact_sign (e 0) _ hc).mono le_rfl (Nat.zero_le _))
    rw [Matrix.smul_mul, Matrix.one_mul, add_zero] at h8
    refine h8.mono ?_ ?_
    · have h9 : 24 * Fintype.card κ + 5 ≤ (24 * K + 5) * (m + p ^ 3) := by nlinarith
      norm_cast
      calc _ ≤ (2 * r + 1) * (K * (m + p ^ 3)) + 2 * r * ((24 * K + 5) * (m + p ^ 3)) + (m + p ^ 3) :=
            Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ h9) _) (by omega)
        _ = ((2 * r + 1) * K + 2 * r * (24 * K + 5) + 1) * (m + p ^ 3) := by ring
        _ ≤ 1 * (100 * (r + 1) * (K + 1)) * (m + p ^ 3) := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
    · calc _ ≤ (2 * K + 2) * (m + p ^ 2) := by nlinarith
        _ ≤ 1 * (100 * (r + 1) * (K + 1)) * (m + p ^ 2) := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h4)
  · rw [← block_eq]
    refine (norm_amplify_sub_le_odd (onLabels_unitary hα hβ _) h2.unitary (isometry_basis e) hφ (η := K / 2 ^ p) (by rwa [block_eq])).trans ?_
    rw [← mul_div_assoc]
    gcongr
    push_cast
    gcongr
    exact_mod_cast h5

/-- **Theorem 6 (The constant factor).** Let `α, β > -1` be real, let `M ≥ 3` be odd, and let `𝒩` be a set of sizes `N = 2^n ≥ 4`
with `sup_{N ∈ 𝒩} Λ_N(α, β) < 1 / sin(π/2M)`. There is a constant `C` such that for all `N ∈ 𝒩` and `0 < ε ≤ 1/4`, the Jacobi
transform `V(α, β)` has a circuit with error `ε` that consists of `M` Fourier transforms on `n + 1` qubits or their inverses and of
at most `C (n + log³(1/ε))` further gates. It is enough to implement each Fourier transform with an error of `ε / C`.
The proof does not need `M ≥ 3`. -/
theorem constant_factor (hα : -1 < α) (hβ : -1 < β) {M : ℕ} (_hM : 3 ≤ M) (hM' : Odd M) (𝒩 : Set ℕ)
    (h𝒩 : ∀ N ∈ 𝒩, ∃ n, 2 ≤ n ∧ N = 2 ^ n) (hΛ : ∃ Λ₀ < 1 / Real.sin (Real.pi / (2 * M)), ∀ N ∈ 𝒩, LambdaN α β N ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ^ n ∈ 𝒩 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧ furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧
        ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix (Bits (Fin (n + 1) ⊕ κ)) (Bits (Fin (n + 1) ⊕ κ)) ℂ),
          IsFourier G (ε / C) → Implements (dataReg (Fin n) (Fin a) κ) (dataReg (Fin n) (Fin a) κ) (runWith G c) (V α β (2 ^ n)) ε := by
  obtain ⟨Λ₀, hΛ₀, hΛ⟩ := hΛ
  obtain ⟨K, hK⟩ := exists_exact6 hα hβ hM' hΛ₀ hΛ
  obtain ⟨C, hC, h⟩ := hK.implements
  refine ⟨C, hC, fun n hN ε hε hε' => ?_⟩
  obtain ⟨n', hn', h1⟩ := h𝒩 _ hN
  obtain ⟨a, c, h2, h3, -, h4⟩ := h n (by rwa [Nat.pow_right_injective le_rfl h1]) hN ε hε hε'
  exact ⟨a, c, h2, h3, h4⟩

end Jacobi
