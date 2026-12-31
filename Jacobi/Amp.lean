import Jacobi.Circuits

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

variable {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν] {W : Matrix μ μ ℂ} {E : Matrix μ ν ℂ}

/-- **Exact amplification for every odd number `2r + 1` of uses** (Lemma 21). With the sign `(-1)^r`, the block after
`r` rounds is close to `V` if the block of `W` is close to `sin φ · V` and `(2r + 1) φ = π / 2`. -/
lemma norm_amplify_sub_le_odd {V : Matrix ν ν ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hE : Eᴴ * E = 1) {φ η : ℝ} {r : ℕ}
    (hφ : (2 * r + 1) * φ = Real.pi / 2) (h : ‖Eᴴ * (W * E) - (Real.sin φ : ℂ) • V‖ ≤ η) :
    ‖Eᴴ * ((((-1) ^ r : ℂ) • amplify W (1 - (2 : ℂ) • (E * Eᴴ)) r) * E) - V‖ ≤ 13 ^ r * η := by
  have hV1 := norm_le_one_of_unitary hV
  have hE1 := norm_le_one_of_unitary hE
  have h1 : ‖Eᴴ * (W * E)‖ ≤ 1 :=
    norm_mul_le_one (by rwa [l2_opNorm_conjTranspose]) (norm_mul_le_one (norm_le_one_of_unitary hW) hE1)
  have h2 (s : ℕ) : ‖(rounds ((Real.sin φ : ℂ) • V) s).1‖ ≤ 1 ∧ ‖(rounds ((Real.sin φ : ℂ) • V) s).2‖ ≤ 1 := by
    rw [rounds_smul hV]
    have h3 {x : ℝ} {A : Matrix ν ν ℂ} (hx : |x| ≤ 1) (hA : ‖A‖ ≤ 1) : ‖((-1) ^ s * x : ℂ) • A‖ ≤ 1 := by
      rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg x, norm_nonneg A]
    exact ⟨h3 (Real.abs_sin_le_one _) hV1, h3 (Real.abs_cos_le_one _) norm_one_le⟩
  have h3 := (norm_amp_sub_le h1 h h2 r).1
  rw [← amplify_block hW hE, rounds_smul hV, show ((2 * (r : ℕ) + 1) * φ : ℝ) = Real.pi / 2 by linarith,
    Real.sin_pi_div_two, Complex.ofReal_one, mul_one] at h3
  have h4 : Eᴴ * ((((-1) ^ r : ℂ) • amplify W (1 - (2 : ℂ) • (E * Eᴴ)) r) * E) - V =
      ((-1) ^ r : ℂ) • (Eᴴ * (amplify W (1 - (2 : ℂ) • (E * Eᴴ)) r * E) - ((-1) ^ r : ℂ) • V) := by
    rw [smul_sub, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul, Matrix.smul_mul, Matrix.mul_smul]
  rw [h4, norm_smul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact h3

/-- A global sign is one gate. -/
lemma exact_sign {κ : Type*} [Fintype κ] [DecidableEq κ] {m : ℕ} (t : κ) (c : ℂ) (hc : star c * c = 1) :
    Exact m (c • (1 : Matrix (Bits κ) (Bits κ) ℂ)) 0 1 0 := by
  have hU : c • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_smul, star_one, smul_mul_smul_comm, Matrix.one_mul, mul_comm, hc, one_smul]
  convert Exact.gate (m := m) (Gate.single ⟨_, hU⟩ t) using 1
  ext x y
  simp only [Gate.matrix, Matrix.smul_apply, Matrix.one_apply, of_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h' : ∀ q ≠ t, x q = y q
    · rw [ite_eq_left h', ite_eq_right]
      intro h''
      exact h (funext fun q => if hq : q = t then hq ▸ h'' else h' q hq)
    · rw [ite_eq_right h']

end Jacobi
