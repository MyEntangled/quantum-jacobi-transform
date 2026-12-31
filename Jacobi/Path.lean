import Jacobi.Gauss

open Set MeasureTheory Filter Topology Complex

noncomputable section

namespace Jacobi

/-! ### The path `τ(v)` -/

variable {θ : ℝ}

lemma z_eq (θ : ℝ) : z θ = Real.cos θ + Real.sin θ * I := by
  rw [z, exp_mul_I]; push_cast; ring

lemma z_ne_zero (θ : ℝ) : z θ ≠ 0 := exp_ne_zero _

lemma norm_z (θ : ℝ) : ‖z θ‖ = 1 := norm_exp_ofReal_mul_I θ

/-- `2xz = z² + 1` for `x = cos θ` -/
lemma two_cos_mul_z (θ : ℝ) : 2 * (Real.cos θ : ℂ) * z θ = z θ ^ 2 + 1 := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq θ
  rw [z_eq]; linear_combination h - (Real.sin θ : ℂ) ^ 2 * I_sq

lemma one_add_sq_ne (v : ℝ) : (1 + (v : ℂ) ^ 2) ≠ 0 := by
  norm_cast; positivity

lemma radicand_eq (θ v : ℝ) : (1 - z θ ^ 2 + v ^ 2 : ℂ) =
    ((2 * Real.sin θ ^ 2 + v ^ 2 : ℝ) : ℂ) + ((-(2 * Real.cos θ * Real.sin θ) : ℝ) : ℂ) * I := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq θ
  rw [z_eq]
  simp only [ofReal_add, ofReal_mul, ofReal_neg, ofReal_pow, ofReal_ofNat]
  linear_combination - h - (Real.sin θ : ℂ) ^ 2 * I_sq

lemma radicand_mem (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : (1 - z θ ^ 2 + v ^ 2 : ℂ) ∈ slitPlane := by
  have := Real.sin_pos_of_mem_Ioo hθ
  rw [radicand_eq]
  exact .inl (by rw [add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]; positivity)

lemma r_sq (θ v : ℝ) : r θ v ^ 2 = 1 - z θ ^ 2 + v ^ 2 := by
  simp [r, Complex.sqrt]

lemma r_re_pos (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : 0 < (r θ v).re := by
  have := Real.sin_pos_of_mem_Ioo hθ
  rw [r, Complex.sqrt, cpow_inv_two_re, radicand_eq, add_re, ofReal_re, re_ofReal_mul, I_re,
    mul_zero, add_zero]
  positivity

lemma r_ne_zero (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : r θ v ≠ 0 := fun h => by
  simpa [h] using r_re_pos hθ v

lemma hasDerivAt_r (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : HasDerivAt (r θ) (v / r θ v) v := by
  have h1 : HasDerivAt (fun v : ℝ => (1 - z θ ^ 2 + (v : ℂ) ^ 2 : ℂ)) (2 * v : ℂ) v := by
    have := ((hasDerivAt_id (v : ℂ)).pow 2).comp_ofReal.const_add (1 - z θ ^ 2)
    simpa using this
  change HasDerivAt (Complex.sqrt ∘ fun v : ℝ => (1 - z θ ^ 2 + (v : ℂ) ^ 2 : ℂ)) _ v
  refine (HasDerivAt.comp v (hasDerivAt_sqrt (radicand_mem hθ v)) h1).congr_deriv ?_
  simp only [r, Complex.sqrt, neg_div, cpow_neg, one_div]
  ring

lemma r_neg (θ v : ℝ) : r θ (-v) = r θ v := by simp [r]

lemma τ_zero (θ : ℝ) : τ θ 0 = z θ := by simp [τ]

lemma one_add_mul_τ (θ v : ℝ) : (1 + v ^ 2) * τ θ v = z θ + v * r θ v := by
  have := one_add_sq_ne v
  rw [τ]; field_simp

/-- The path is a solution of `(1 + v²) τ² - 2zτ + z² - v² = 0`. -/
lemma τ_quad (θ v : ℝ) : (1 + v ^ 2) * τ θ v ^ 2 - 2 * z θ * τ θ v + z θ ^ 2 - v ^ 2 = 0 := by
  have h := one_add_sq_ne v
  rw [τ]; field_simp; linear_combination (v : ℂ) ^ 2 * r_sq θ v

/-- `x - τ = (1 + v²) (1 - τ²) / 2z`, where `x = cos θ` -/
lemma cos_sub_τ (θ v : ℝ) :
    (Real.cos θ : ℂ) - τ θ v = (1 + v ^ 2) * (1 - τ θ v ^ 2) / (2 * z θ) := by
  have := z_ne_zero θ
  field_simp
  linear_combination two_cos_mul_z θ + τ_quad θ v

/-- derivative of the path -/
def τ' (θ v : ℝ) : ℂ := (1 - τ θ v ^ 2) / r θ v

lemma hasDerivAt_τ (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : HasDerivAt (τ θ) (τ' θ v) v := by
  have h0 := one_add_sq_ne v
  have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
  have h2 : HasDerivAt (fun v : ℝ => (1 + (v : ℂ) ^ 2 : ℂ)) (2 * v : ℂ) v := by
    simpa using ((hasDerivAt_id (v : ℂ)).pow 2).comp_ofReal.const_add 1
  refine (((h1.fun_mul (hasDerivAt_r hθ v)).const_add (z θ)).fun_div h2 h0).congr_deriv ?_
  have h3 := r_ne_zero hθ v
  rw [τ', τ]
  field_simp
  linear_combination r_sq θ v

lemma continuous_r (hθ : θ ∈ Ioo 0 Real.pi) : Continuous (r θ) :=
  continuous_iff_continuousAt.2 fun v => (hasDerivAt_r hθ v).continuousAt

lemma continuous_τ (hθ : θ ∈ Ioo 0 Real.pi) : Continuous (τ θ) :=
  continuous_iff_continuousAt.2 fun v => (hasDerivAt_τ hθ v).continuousAt

/-- The path stays in the upper half-plane. -/
lemma τ_im_pos (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : 0 < (τ θ v).im := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h0 : ∀ v, (τ θ v).im ≠ 0 := fun v h => by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, τ θ v = t := ⟨(τ θ v).re, by apply Complex.ext <;> simp [h]⟩
    have := τ_quad θ v
    rw [ht, z_eq] at this
    have h1 := congrArg Complex.re this
    have h2 := congrArg Complex.im this
    simp [pow_two, -ofReal_cos, -ofReal_sin] at h1 h2
    have h3 : t = Real.cos θ := mul_left_cancel₀ hs.ne' (by linarith)
    rw [h3] at h1
    nlinarith [Real.sin_sq_add_cos_sq θ, mul_pos hs hs, mul_nonneg (sq_nonneg v) (mul_pos hs hs).le]
  by_contra! h
  obtain ⟨u, hu⟩ := mem_range_of_exists_le_of_exists_ge
    (continuous_im.comp (continuous_τ hθ)) ⟨v, h⟩ ⟨0, by simp [τ_zero, z_eq, hs.le, -ofReal_cos, -ofReal_sin]⟩
  exact h0 u hu

lemma norm_r_ge (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : Real.sin θ * √(1 + v ^ 2) ≤ ‖r θ v‖ := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h : 2 * Real.sin θ ^ 2 + v ^ 2 ≤ ‖r θ v‖ ^ 2 := by
    have := re_le_norm (r θ v ^ 2)
    rwa [norm_pow, r_sq, radicand_eq, add_re, ofReal_re, re_ofReal_mul, I_re, mul_zero, add_zero]
      at this
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [Real.sin_sq_le_one θ, sq_nonneg v, sq_nonneg (Real.sin θ)]

lemma one_sub_z_sq (θ : ℝ) : 1 - z θ ^ 2 = (2 * Real.sin θ : ℝ) * (-I * z θ) := by
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq θ
  rw [z_eq, ofReal_mul, ofReal_ofNat]
  linear_combination -h + (Real.sin θ : ℂ) ^ 2 * I_sq

lemma norm_one_sub_z_sq (hθ : θ ∈ Ioo 0 Real.pi) : ‖1 - z θ ^ 2‖ = 2 * Real.sin θ := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  rw [one_sub_z_sq, norm_mul, norm_mul, norm_neg, norm_I, norm_z, norm_real, Real.norm_of_nonneg (by positivity)]
  ring

/-- For `s = ±1`, the path approaches `s` as `sv → ∞`. -/
lemma norm_one_sub_mul_τ_le (hθ : θ ∈ Ioo 0 Real.pi) {s v : ℝ} (hs : s ^ 2 = 1) (hv : 0 ≤ s * v) :
    ‖1 - s * τ θ v‖ ≤ 4 / (1 + v ^ 2) := by
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have h1 : (1 + (v : ℂ) ^ 2) * (1 - s * τ θ v) = (1 - s * z θ) + (s * v : ℝ) * ((s * v : ℝ) - r θ v) := by
    push_cast; linear_combination -s * one_add_mul_τ θ v - (v : ℂ) ^ 2 * hs'
  have h2 : ‖((s * v : ℝ) : ℂ) * ((s * v : ℝ) - r θ v)‖ ≤ 2 := calc
    _ ≤ ‖((s * v : ℝ) : ℂ) + r θ v‖ * ‖((s * v : ℝ) : ℂ) - r θ v‖ := by
      rw [norm_mul]; gcongr
      rw [norm_real, Real.norm_of_nonneg hv]
      refine le_trans ?_ (re_le_norm _)
      simpa using (r_re_pos hθ v).le
    _ = ‖1 - z θ ^ 2‖ := by
      rw [← norm_mul, ← norm_neg]; congr 1; push_cast
      linear_combination r_sq θ v - (v : ℂ) ^ 2 * hs'
    _ ≤ 2 := by rw [norm_one_sub_z_sq hθ]; linarith [Real.sin_le_one θ]
  have h3 : ‖(1 : ℂ) - s * z θ‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_z, norm_real, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, hs, Real.sqrt_one]
    norm_num
  rw [le_div_iff₀ h0, mul_comm]
  calc (1 + v ^ 2) * ‖1 - s * τ θ v‖ = ‖(1 + (v : ℂ) ^ 2) * (1 - s * τ θ v)‖ := by
        rw [norm_mul]; congr 1
        rw [← Real.norm_of_nonneg h0.le, ← norm_real]; push_cast; rfl
    _ ≤ 4 := by rw [h1]; linarith [norm_add_le (1 - s * z θ) ((s * v : ℝ) * ((s * v : ℝ) - r θ v))]

lemma norm_one_sub_τ_le (hθ : θ ∈ Ioo 0 Real.pi) {v : ℝ} (hv : 0 ≤ v) :
    ‖1 - τ θ v‖ ≤ 4 / (1 + v ^ 2) := by
  simpa using norm_one_sub_mul_τ_le hθ (s := 1) (by norm_num) (by simpa using hv)

lemma norm_one_add_τ_le (hθ : θ ∈ Ioo 0 Real.pi) {v : ℝ} (hv : v ≤ 0) :
    ‖1 + τ θ v‖ ≤ 4 / (1 + v ^ 2) := by
  simpa using norm_one_sub_mul_τ_le hθ (s := -1) (by norm_num) (by simpa using hv)

lemma norm_τ_le (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ‖τ θ v‖ ≤ 5 := by
  have h4 : 4 / (1 + v ^ 2) ≤ 4 := div_le_self (by norm_num) (by nlinarith [sq_nonneg v])
  rcases le_total 0 v with hv | hv
  · have := norm_sub_le (1 : ℂ) (1 - τ θ v)
    rw [sub_sub_cancel, norm_one] at this
    linarith [norm_one_sub_τ_le hθ hv]
  · have := norm_sub_le (1 + τ θ v) 1
    rw [add_sub_cancel_left, norm_one] at this
    linarith [norm_one_add_τ_le hθ hv]

lemma norm_one_sub_τ_le_six (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ‖1 - τ θ v‖ ≤ 6 := by
  linarith [norm_sub_le 1 (τ θ v), norm_τ_le hθ v, norm_one (α := ℂ)]

lemma norm_one_add_τ_le_six (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ‖1 + τ θ v‖ ≤ 6 := by
  linarith [norm_add_le 1 (τ θ v), norm_τ_le hθ v, norm_one (α := ℂ)]

lemma τ_mul_τ_neg {s : ℝ} (hs : s ^ 2 = 1) (θ v : ℝ) :
    (1 + v ^ 2) * ((1 - s * τ θ v) * (1 - s * τ θ (-v))) = (1 - s * z θ) ^ 2 := by
  have h0 := one_add_sq_ne v
  have hs' : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have h1 := one_add_mul_τ θ v
  have h2 := one_add_mul_τ θ (-v)
  rw [r_neg] at h2; push_cast at h2; rw [neg_sq] at h2
  have h3 : ((1 + (v : ℂ) ^ 2) * (1 - s * τ θ v)) * ((1 + (v : ℂ) ^ 2) * (1 - s * τ θ (-v))) =
      (1 + v ^ 2) * (1 - s * z θ) ^ 2 := by
    rw [mul_sub, mul_sub, mul_left_comm, mul_left_comm _ (s : ℂ) (τ θ (-v)), h1, h2]
    linear_combination (-(v : ℂ) ^ 2 * r θ v ^ 2 - v ^ 2 * z θ ^ 2) * hs' - (v : ℂ) ^ 2 * r_sq θ v
  exact mul_left_cancel₀ h0 (by linear_combination h3)

lemma cos_sub_τ_mul (θ v : ℝ) :
    ((Real.cos θ : ℂ) - τ θ v) * (Real.cos θ - τ θ (-v)) = -(Real.sin θ : ℂ) ^ 2 := by
  have h0 := one_add_sq_ne v
  have h : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by norm_cast; exact Real.cos_sq_add_sin_sq θ
  simp only [τ, r_neg, ofReal_neg, neg_sq]
  field_simp
  linear_combination -(v : ℂ) ^ 2 * r_sq θ v - (1 + (v : ℂ) ^ 2) * two_cos_mul_z θ + (1 + (v : ℂ) ^ 2) ^ 2 * h

/-- The path keeps away from `x = cos θ`. -/
lemma norm_cos_sub_τ_ge (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) :
    Real.sin θ ^ 2 / 6 ≤ ‖(Real.cos θ : ℂ) - τ θ v‖ := by
  have h1 := congrArg norm (cos_sub_τ_mul θ v)
  rw [norm_mul, norm_neg, norm_pow, norm_real, Real.norm_eq_abs, sq_abs] at h1
  have h2 : ‖(Real.cos θ : ℂ) - τ θ (-v)‖ ≤ 6 := by
    have := norm_sub_le (Real.cos θ : ℂ) (τ θ (-v))
    rw [norm_real] at this
    linarith [norm_τ_le hθ (-v), Real.abs_cos_le_one θ, Real.norm_eq_abs (Real.cos θ)]
  nlinarith [norm_nonneg ((Real.cos θ : ℂ) - τ θ v)]

lemma tendsto_one_add_sq : Tendsto (fun v : ℝ => 1 + v ^ 2) (cocompact ℝ) atTop := by
  refine tendsto_atTop_add_const_left _ _ ?_
  simpa [Function.comp_def] using
    (tendsto_pow_atTop (two_ne_zero)).comp (tendsto_norm_cocompact_atTop (E := ℝ))

lemma tendsto_four_div : Tendsto (fun v : ℝ => 4 / (1 + v ^ 2)) (cocompact ℝ) (𝓝 0) :=
  tendsto_one_add_sq.const_div_atTop _

lemma tendsto_τ_atTop (hθ : θ ∈ Ioo 0 Real.pi) : Tendsto (τ θ) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_four_div.mono_left atTop_le_cocompact)
  filter_upwards [eventually_ge_atTop 0] with v hv
  rw [norm_sub_rev]; exact norm_one_sub_τ_le hθ hv

lemma tendsto_τ_atBot (hθ : θ ∈ Ioo 0 Real.pi) : Tendsto (τ θ) atBot (𝓝 (-1)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ (tendsto_four_div.mono_left atBot_le_cocompact)
  filter_upwards [eventually_le_atBot 0] with v hv
  rw [sub_neg_eq_add, add_comm]; exact norm_one_add_τ_le hθ hv

/-! ### The weight along the path -/

lemma continuous_τ' (hθ : θ ∈ Ioo 0 Real.pi) : Continuous (τ' θ) :=
  (continuous_const.sub ((continuous_τ hθ).pow 2)).div (continuous_r hθ) (r_ne_zero hθ)

lemma norm_τ' (θ v : ℝ) : ‖τ' θ v‖ = ‖1 - τ θ v‖ * ‖1 + τ θ v‖ / ‖r θ v‖ := by
  rw [τ', norm_div, ← norm_mul]; congr 2; ring

lemma one_sub_τ_ne (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : 1 - τ θ v ≠ 0 := fun h =>
  (τ_im_pos hθ v).ne' (by simpa using congrArg Complex.im h)

lemma one_add_τ_ne (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : 1 + τ θ v ≠ 0 := fun h =>
  (τ_im_pos hθ v).ne' (by simpa using congrArg Complex.im h)

/-- the majorant of the weight along the path -/
def maj (a v : ℝ) : ℝ := (1 + v ^ 2) ^ (-(a + 1)) / √(1 + v ^ 2)

lemma maj_nonneg (a v : ℝ) : 0 ≤ maj a v := by unfold maj; positivity

lemma integrable_maj {a : ℝ} (ha : -1 < a) : Integrable (maj a) := by
  refine (integrable_rpow_neg_one_add_norm_sq (E := ℝ) (r := 2 * a + 3) (by simp; linarith)).congr
    (.of_forall fun v => ?_)
  simp only [Real.norm_eq_abs, sq_abs, maj]
  rw [Real.sqrt_eq_rpow, ← Real.rpow_sub (by positivity)]
  ring_nf

lemma path_bound {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) :
    ‖1 - τ θ v‖ ^ a * ‖1 + τ θ v‖ ^ b * ‖τ' θ v‖ ≤
      6 ^ (a + 1) * 6 ^ (b + 1) / Real.sin θ * (maj a v + maj b v) := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have h1 := norm_pos_iff.2 (one_sub_τ_ne hθ v)
  have h2 := norm_pos_iff.2 (one_add_τ_ne hθ v)
  have h3 := norm_r_ge hθ v
  have h5 : ‖1 - τ θ v‖ ^ a * ‖1 + τ θ v‖ ^ b * ‖τ' θ v‖ =
      ‖1 - τ θ v‖ ^ (a + 1) * ‖1 + τ θ v‖ ^ (b + 1) / ‖r θ v‖ := by
    rw [norm_τ', Real.rpow_add_one h1.ne', Real.rpow_add_one h2.ne']; ring
  have key {c y : ℝ} (hc : -1 < c) (hy : 0 ≤ y) (h : y ≤ 4 / (1 + v ^ 2)) :
      y ^ (c + 1) ≤ 6 ^ (c + 1) * (1 + v ^ 2) ^ (-(c + 1)) := by
    rw [Real.rpow_neg h0.le, ← div_eq_mul_inv, ← Real.div_rpow (by norm_num) h0.le]
    exact Real.rpow_le_rpow hy (h.trans (by gcongr; norm_num)) (by linarith)
  have hm := maj_nonneg a v
  have hm' := maj_nonneg b v
  rw [h5]
  rcases le_total 0 v with hv | hv
  · calc _ ≤ (6 ^ (a + 1) * (1 + v ^ 2) ^ (-(a + 1))) * 6 ^ (b + 1) / (Real.sin θ * √(1 + v ^ 2)) := by
          gcongr
          exacts [key ha h1.le (norm_one_sub_τ_le hθ hv), by linarith, norm_one_add_τ_le_six hθ v]
      _ = 6 ^ (a + 1) * 6 ^ (b + 1) / Real.sin θ * maj a v := by rw [maj]; ring
      _ ≤ _ := by gcongr; linarith
  · calc _ ≤ 6 ^ (a + 1) * (6 ^ (b + 1) * (1 + v ^ 2) ^ (-(b + 1))) / (Real.sin θ * √(1 + v ^ 2)) := by
          gcongr
          exacts [by linarith, norm_one_sub_τ_le_six hθ v, key hb h2.le (norm_one_add_τ_le hθ hv)]
      _ = 6 ^ (a + 1) * 6 ^ (b + 1) / Real.sin θ * maj b v := by rw [maj]; ring
      _ ≤ _ := by gcongr; linarith

lemma integrable_path {a b : ℝ} (ha : -1 < a) (hb : -1 < b) (hθ : θ ∈ Ioo 0 Real.pi) :
    Integrable fun v => ‖1 - τ θ v‖ ^ a * ‖1 + τ θ v‖ ^ b * ‖τ' θ v‖ := by
  refine (((integrable_maj ha).add (integrable_maj hb)).const_mul (6 ^ (a + 1) * 6 ^ (b + 1) / Real.sin θ)).mono'
    (Continuous.aestronglyMeasurable ?_) (.of_forall fun v => ?_)
  · exact (((continuous_const.sub (continuous_τ hθ)).norm.rpow_const fun v => .inl (norm_ne_zero_iff.2 (one_sub_τ_ne hθ v))).mul
      ((continuous_const.add (continuous_τ hθ)).norm.rpow_const fun v => .inl (norm_ne_zero_iff.2 (one_add_τ_ne hθ v)))).mul
      (continuous_τ' hθ).norm
  · rw [Real.norm_of_nonneg (by positivity)]
    exact path_bound ha hb hθ v

end Jacobi
