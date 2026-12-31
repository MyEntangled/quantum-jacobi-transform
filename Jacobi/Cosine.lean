import Jacobi.Continuity

open Set MeasureTheory Filter Topology Complex Metric Polynomial

noncomputable section

namespace Jacobi

/-! ### The case `α = β = -1/2` -/

variable {θ : ℝ}

lemma r_sub_re_pos (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : 0 < (r θ v - v * z θ).re := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h1 : (r θ v ^ 2).re = 2 * Real.sin θ ^ 2 + v ^ 2 := by
    rw [r_sq, radicand_eq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
  have h2 : (z θ).re = Real.cos θ := by simp [z_eq, -ofReal_cos, -ofReal_sin]
  rw [sq, mul_re] at h1
  rw [sub_re, re_ofReal_mul, h2, sub_pos]
  refine (abs_lt_of_sq_lt_sq' ?_ (r_re_pos hθ v).le).2
  nlinarith [mul_self_nonneg (r θ v).im, Real.sin_sq_add_cos_sq θ, mul_nonneg (sq_nonneg v) (sq_nonneg (Real.sin θ))]

lemma wc_neg_half (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) :
    wc (-1 / 2) (-1 / 2) (τ θ v) = (r θ v + v * z θ) / r θ 0 ^ 2 := by
  have h0 := one_add_sq_ne v
  have h1 := τ_im_pos hθ v
  have h2 := r_sub_re_pos hθ v
  have h3 : r θ v - v * z θ ≠ 0 := fun h => by simp [h] at h2
  have h4 : 1 - z θ ^ 2 ≠ 0 := by simpa [r_sq] using pow_ne_zero 2 (r_ne_zero hθ 0)
  have h5 : (1 - τ θ v) * (1 + τ θ v) = ((r θ v - v * z θ) / (1 + v ^ 2)) ^ 2 := by
    rw [τ]; field_simp
    linear_combination -(1 + (v : ℂ) ^ 2) * r_sq θ v
  have h6 : 0 < ((r θ v - v * z θ) / (1 + v ^ 2)).re := by
    rw [show (1 + v ^ 2 : ℂ) = ((1 + v ^ 2 : ℝ) : ℂ) by push_cast; rfl, div_ofReal_re]
    positivity
  rw [wc, ← mul_cpow, h5, show ((-1 / 2 : ℝ) : ℂ) = -(2⁻¹ : ℂ) by push_cast; ring, cpow_neg, sq_cpow_two_inv h6, r_sq]
  · rw [ofReal_zero, zero_pow two_ne_zero, add_zero, inv_div, div_eq_div_iff h3 h4]
    linear_combination -r_sq θ v
  · have h7 := arg_neg_iff.2 (by simpa using h1 : (1 - τ θ v).im < 0)
    have h8 := arg_nonneg_iff.2 (by simpa using h1.le : 0 ≤ (1 + τ θ v).im)
    constructor <;> linarith [neg_pi_lt_arg (1 - τ θ v), arg_le_pi (1 + τ θ v)]

/-- the integral `∫ (1 + v²)^{-s}` -/
def J (s : ℝ) : ℝ := ∫ v : ℝ, (1 + v ^ 2) ^ (-s)

lemma integrable_J {s : ℝ} (hs : 1 / 2 < s) : Integrable fun v : ℝ => (1 + v ^ 2) ^ (-s) := by
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := 2 * s) (by simp; linarith)).congr
    (.of_forall fun v => ?_)
  simp only [Real.norm_eq_abs, sq_abs]; ring_nf

lemma G_neg_half (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) : G k (-1 / 2, -1 / 2, θ) = J (k + 1) := by
  have h0 := r_ne_zero hθ 0
  have h1 := integrable_integrand (α := -1 / 2) (β := -1 / 2) (by norm_num) (by norm_num) hθ k
  have h2 : ∫ v : ℝ, wc (-1 / 2) (-1 / 2) (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1)) = J (k + 1) / r θ 0 ^ 2 := by
    refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
    rw [two_mul]
    conv_lhs => arg 2; rw [← integral_neg_eq_self]
    rw [← integral_add h1 h1.comp_neg, J, ← integral_complex_ofReal, ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have h3 := r_ne_zero hθ v
    have h4 := one_add_sq_ne v
    have h5 : (((1 + v ^ 2) ^ (-((k : ℝ) + 1)) : ℝ) : ℂ) = ((1 + (v : ℂ) ^ 2) ^ (k + 1))⁻¹ := by
      rw [Real.rpow_neg (by positivity)]; norm_cast
    simp only [wc_neg_half hθ, r_neg, h5]
    push_cast
    field_simp
    ring
  have h3 := wc_neg_half hθ 0
  rw [τ_zero, ofReal_zero, zero_mul, add_zero] at h3
  rw [G, h2, h3]
  field_simp

/-- Partial integration for `J` -/
lemma J_succ {s : ℝ} (hs : 1 / 2 < s) : 2 * s * J (s + 1) = (2 * s - 1) * J s := by
  have h1 := (integrable_J hs).const_mul (1 - 2 * s)
  have h2 := (integrable_J (by linarith : 1 / 2 < s + 1)).const_mul (2 * s)
  have hd (v : ℝ) : HasDerivAt (fun v : ℝ => v * (1 + v ^ 2) ^ (-s))
      ((1 - 2 * s) * (1 + v ^ 2) ^ (-s) + 2 * s * (1 + v ^ 2) ^ (-(s + 1))) v := by
    have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
    have := (hasDerivAt_id v).fun_mul
      ((((hasDerivAt_id v).fun_pow 2).const_add 1).rpow_const (p := -s) (.inl h0.ne'))
    refine this.congr_deriv ?_
    have h3 : (1 + v ^ 2) ^ (-s) = (1 + v ^ 2) ^ (-(s + 1)) * (1 + v ^ 2) := by
      rw [← Real.rpow_add_one h0.ne']; ring_nf
    simp only [id, h3, show -s - 1 = -(s + 1) by ring]; ring
  have hlim : Tendsto (fun v : ℝ => v * (1 + v ^ 2) ^ (-s)) (cocompact ℝ) (𝓝 0) := by
    refine squeeze_zero_norm (fun v => ?_)
      ((tendsto_rpow_neg_atTop (by linarith : 0 < s - 1 / 2)).comp tendsto_one_add_sq)
    have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
    rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg h0.le _), Function.comp,
      show -(s - 1 / 2) = 1 / 2 + -s by ring, Real.rpow_add h0, ← Real.sqrt_eq_rpow]
    gcongr
    exact Real.abs_le_sqrt (by linarith)
  have := integral_of_hasDerivAt_of_tendsto hd (h1.add h2) (hlim.mono_left atBot_le_cocompact)
    (hlim.mono_left atTop_le_cocompact)
  rw [integral_add h1 h2, integral_const_mul, integral_const_mul, sub_zero] at this
  simp only [J]; linarith

lemma J_one : J 1 = Real.pi := by
  simp only [J, Real.rpow_neg_one, integral_univ_inv_one_add_sq]

lemma J_nat (k : ℕ) : J (k + 1) = √Real.pi * Real.Gamma (k + 1 / 2) / k.factorial := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, J_one, Real.Gamma_one_half_eq, Nat.factorial_zero, Nat.cast_one, div_one]
    exact (Real.mul_self_sqrt Real.pi_pos.le).symm
  | succ k ih =>
    have h1 := J_succ (s := k + 1) (by have := k.cast_nonneg (α := ℝ); linarith)
    rw [ih] at h1
    push_cast
    rw [show (k : ℝ) + 1 + 1 / 2 = (k + 1 / 2) + 1 by ring, Real.Gamma_add_one (by positivity), Nat.factorial_succ]
    refine mul_left_cancel₀ (by positivity : 2 * ((k : ℝ) + 1) ≠ 0) (h1.trans ?_)
    push_cast; field_simp; ring

lemma h_neg_half {k : ℕ} (hk : 1 ≤ k) :
    h (-1 / 2) (-1 / 2) k = (Real.Gamma (k + 1 / 2) / k.factorial) ^ 2 / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have h1 : Real.Gamma ((m + 1 : ℕ) : ℝ) = m.factorial := by exact_mod_cast Real.Gamma_nat_eq_factorial m
  have h2 : ρ (-1 / 2) (-1 / 2) = 0 := by norm_num [ρ]
  simp only [h, ν, h2, Nat.add_one_ne_zero, ite_false, mul_zero, add_zero, Real.rpow_zero, one_mul]
  rw [h1, show ((m + 1 : ℕ) : ℝ) + -1 / 2 + 1 = (m + 1 : ℕ) + 1 / 2 by ring, Nat.factorial_succ]
  push_cast; field_simp

/-- At `α = β = -1/2` the signal is constant. -/
lemma F_neg_half (hθ : θ ∈ Ioo 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) : F (-1 / 2) (-1 / 2) k θ = 1 := by
  have h1 : 0 < Real.Gamma (k + 1 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hπ := Real.pi_pos
  have h2 : √(2 * Real.pi * ((Real.Gamma (k + 1 / 2) / k.factorial) ^ 2 / 2)) =
      √Real.pi * (Real.Gamma (k + 1 / 2) / k.factorial) := by
    rw [show 2 * Real.pi * ((Real.Gamma (k + 1 / 2) / k.factorial) ^ 2 / 2) =
      Real.pi * (Real.Gamma (k + 1 / 2) / k.factorial) ^ 2 by ring, Real.sqrt_mul hπ.le, Real.sqrt_sq (by positivity)]
  rw [F_eq_G hθ, G_neg_half hθ, c, h_neg_half hk, h2, J_nat, show ρ (-1 / 2) (-1 / 2) = 0 by norm_num [ρ],
    Real.rpow_zero, ← ofReal_mul]
  norm_cast
  have := Real.sqrt_pos.2 hπ
  field_simp

end Jacobi
