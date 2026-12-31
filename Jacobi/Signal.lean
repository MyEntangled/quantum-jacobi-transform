import Jacobi.Contour

open Set MeasureTheory Filter Topology Complex Metric Polynomial

noncomputable section

namespace Jacobi

variable {θ α β : ℝ}

/-! ### Partial integration along the path -/

lemma L_congr {α' β' : ℝ} {f g : ℂ → ℂ}
    (h : ∀ v, f (τ θ v) * wc α β (τ θ v) = g (τ θ v) * wc α' β' (τ θ v)) : 𝓛 θ α β f = 𝓛 θ α' β' g :=
  integral_congr_ae (.of_forall fun v => congrArg (· * τ' θ v) (h v))

lemma L_const_mul (c : ℂ) (f : ℂ → ℂ) : 𝓛 θ α β (fun u => c * f u) = c * 𝓛 θ α β f := by
  rw [𝓛, 𝓛, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun v => by ring)

lemma wc_succ {u : ℂ} (hu : u ∈ Ω) : wc (α + 1) (β + 1) u = (1 - u ^ 2) * wc α β u := by
  simp only [wc, ofReal_add, ofReal_one, cpow_add _ _ (slitPlane_ne_zero hu.1),
    cpow_add _ _ (slitPlane_ne_zero hu.2), cpow_one]
  ring

lemma tendsto_wc_succ {l : Filter ℝ} {s : ℂ} (hα : -1 < α) (hβ : -1 < β) (hs : s = 1 ∨ s = -1)
    (h : Tendsto (τ θ) l (𝓝 s)) : Tendsto (fun v => wc (α + 1) (β + 1) (τ θ v)) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [norm_wc]
  have h1 : 0 < α + 1 := by linarith
  have h2 : 0 < β + 1 := by linarith
  have := ((h.const_sub 1).norm.rpow_const (p := α + 1) (.inr h1.le)).mul
    ((h.const_add 1).norm.rpow_const (p := β + 1) (.inr h2.le))
  rcases hs with rfl | rfl <;>
  simpa [Real.zero_rpow h1.ne', Real.zero_rpow h2.ne'] using this

lemma hasDerivAt_quot {u x : ℂ} (hu : u ∈ Ω) (hx : x - u ≠ 0) (g : ℝ[X]) (m : ℕ) :
    HasDerivAt (fun u => aeval u g / (x - u) ^ m * wc (α + 1) (β + 1) u)
      (aeval u (D α β g) / (x - u) ^ m * wc α β u +
        m * (aeval u g / (x - u) ^ (m + 1) * wc (α + 1) (β + 1) u)) u := by
  have h1 : HasDerivAt (fun u => (x - u) ^ m) (-(m * (x - u) ^ m / (x - u))) u := by
    refine (((hasDerivAt_id u).const_sub x).fun_pow m).congr_deriv ?_
    cases m
    · simp
    · simp; field_simp; ring
  refine (((g.hasDerivAt_aeval u).fun_div h1 (pow_ne_zero m hx)).fun_mul (hasDerivAt_wc hu)).congr_deriv ?_
  rw [wc_succ hu]
  simp only [D, map_add, map_mul, map_sub, aeval_X, aeval_C, map_one, map_pow, coe_algebraMap]
  push_cast
  field_simp
  ring

section
variable {x δ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (hδ : 0 < δ)
  (h : ∀ v, δ ≤ ‖(x : ℂ) - τ θ v‖)
include hθ hδ h

lemma continuous_quot (g : ℝ[X]) (m : ℕ) :
    Continuous fun v => aeval (τ θ v) g / (x - τ θ v) ^ m :=
  (g.continuous_aeval.comp (continuous_τ hθ)).div ((continuous_const.sub (continuous_τ hθ)).pow m)
    fun v => pow_ne_zero _ (norm_pos_iff.1 (hδ.trans_le (h v)))

lemma exists_bound_quot (g : ℝ[X]) (m : ℕ) :
    ∃ C, ∀ v, ‖aeval (τ θ v) g / (x - τ θ v) ^ m‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 5).exists_bound_of_continuousOn
    (f := fun u => aeval u g) g.continuous_aeval.continuousOn
  refine ⟨C / δ ^ m, fun v => ?_⟩
  rw [norm_div, norm_pow]
  gcongr
  · exact (norm_nonneg _).trans (hC 0 (by simp))
  · exact hC _ (by simpa using norm_τ_le hθ v)
  · exact h v

include hα hβ

lemma integrable_quot (g : ℝ[X]) (m : ℕ) :
    Integrable fun v => aeval (τ θ v) g / (x - τ θ v) ^ m * wc α β (τ θ v) * τ' θ v := by
  obtain ⟨C, hC⟩ := exists_bound_quot hθ hδ h g m
  exact integrable_L hα hβ hθ (f := fun u => aeval u g / (x - u) ^ m) (continuous_quot hθ hδ h g m) hC

lemma L_D (g : ℝ[X]) (m : ℕ) :
    𝓛 θ α β (fun u => aeval u (D α β g) / (x - u) ^ m) +
      m * 𝓛 θ (α + 1) (β + 1) (fun u => aeval u g / (x - u) ^ (m + 1)) = 0 := by
  have hα' : -1 < α + 1 := by linarith
  have hβ' : -1 < β + 1 := by linarith
  have hd (v : ℝ) : HasDerivAt (fun v => aeval (τ θ v) g / (x - τ θ v) ^ m * wc (α + 1) (β + 1) (τ θ v))
      (aeval (τ θ v) (D α β g) / (x - τ θ v) ^ m * wc α β (τ θ v) * τ' θ v +
        m * (aeval (τ θ v) g / (x - τ θ v) ^ (m + 1) * wc (α + 1) (β + 1) (τ θ v) * τ' θ v)) v := by
    have h0 := norm_pos_iff.1 (hδ.trans_le (h v))
    refine (HasDerivAt.comp (h₂ := fun u => aeval u g / (x - u) ^ m * wc (α + 1) (β + 1) u) v
      (hasDerivAt_quot (τ_mem hθ v) h0 g m) (hasDerivAt_τ hθ v)).congr_deriv ?_
    ring
  obtain ⟨C, hC⟩ := exists_bound_quot hθ hδ h g m
  have hlim {l : Filter ℝ} {s : ℂ} (hs : s = 1 ∨ s = -1) (hl : Tendsto (τ θ) l (𝓝 s)) :
      Tendsto (fun v => aeval (τ θ v) g / (x - τ θ v) ^ m * wc (α + 1) (β + 1) (τ θ v)) l (𝓝 0) :=
    isBoundedUnder_le_mul_tendsto_zero (isBoundedUnder_of ⟨C, hC⟩) (tendsto_wc_succ hα hβ hs hl)
  have h1 := integrable_quot hα hβ hθ hδ h (D α β g) m
  have h2 := (integrable_quot hα' hβ' hθ hδ h g (m + 1)).const_mul (m : ℂ)
  have := integral_of_hasDerivAt_of_tendsto hd (h1.add h2) (hlim (.inr rfl) (tendsto_τ_atBot hθ))
    (hlim (.inl rfl) (tendsto_τ_atTop hθ))
  rwa [integral_add h1 h2, integral_const_mul, sub_zero] at this

omit hα hβ in
/-- Rodrigues' formula along the path -/
lemma L_P (k : ℕ) : ∀ {α β : ℝ}, -1 < α → -1 < β → ∀ m : ℕ,
    𝓛 θ α β (fun u => aeval u (P k α β) / (x - u) ^ (m + 1)) =
      ((m + k).choose k / 2 ^ k : ℝ) * 𝓛 θ (α + k) (β + k) (fun u => 1 / (x - u) ^ (m + k + 1)) := by
  induction k with
  | zero => intros; simp [P]
  | succ k ih =>
    intro α β hα hβ m
    have h1 := L_D hα hβ hθ hδ h (P k (α + 1) (β + 1)) (m + 1)
    have h2 := ih (α := α + 1) (β := β + 1) (by linarith) (by linarith) (m + 1)
    have h3 : 𝓛 θ α β (fun u => aeval u (P (k + 1) α β) / (x - u) ^ (m + 1)) =
        ((-1 : ℝ) / (2 * (k + 1)) : ℝ) *
          𝓛 θ α β (fun u => aeval u (D α β (P k (α + 1) (β + 1))) / (x - u) ^ (m + 1)) := by
      rw [← L_const_mul]
      exact L_congr fun v => by simp only [P, map_mul, aeval_C, coe_algebraMap]; ring
    have h4 : ((m + 1 + k).choose (k + 1) * (k + 1) : ℂ) = (m + 1 + k).choose k * (m + 1) := by
      have := Nat.choose_succ_right_eq (m + 1 + k) k
      rw [Nat.add_sub_cancel] at this
      exact_mod_cast this
    rw [h3, eq_neg_of_add_eq_zero_left h1, h2, show α + 1 + k = α + (k + 1 : ℕ) by push_cast; ring,
      show β + 1 + k = β + (k + 1 : ℕ) by push_cast; ring, show m + (k + 1) = m + 1 + k by ring]
    have : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    push_cast
    field_simp
    linear_combination -2 ^ (k + 1) * (𝓛 θ (α + (k + 1)) (β + (k + 1)) fun u => 1 / (x - u) ^ (m + 1 + k + 1)) * h4

end

lemma wc_add_nat {u : ℂ} (hu : u ∈ Ω) (k : ℕ) : wc (α + k) (β + k) u = (1 - u ^ 2) ^ k * wc α β u := by
  simp only [wc, ofReal_add, ofReal_natCast, cpow_add _ _ (slitPlane_ne_zero hu.1),
    cpow_add _ _ (slitPlane_ne_zero hu.2), cpow_natCast]
  rw [show 1 - u ^ 2 = (1 - u) * (1 + u) by ring, mul_pow]
  ring

lemma sin_sq_pos (hθ : θ ∈ Ioo 0 Real.pi) : 0 < Real.sin θ ^ 2 / 6 := by
  have := Real.sin_pos_of_mem_Ioo hθ
  positivity

/-- The function of the second kind as an integral over `v` -/
lemma L_P_cos (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    𝓛 θ α β (fun u => aeval u (P k α β) / (Real.cos θ - u)) =
      2 * z θ ^ (k + 1) * ∫ v : ℝ, wc α β (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1)) := by
  have h1 := L_P hθ (sin_sq_pos hθ) (norm_cos_sub_τ_ge hθ) k hα hβ 0
  simp only [zero_add, pow_one, Nat.choose_self] at h1
  rw [h1, 𝓛, ← integral_const_mul, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have h2 := one_add_sq_ne v
  have h3 := r_ne_zero hθ v
  have h4 := z_ne_zero θ
  have h5 : 1 - τ θ v ^ 2 ≠ 0 := by
    rw [show 1 - τ θ v ^ 2 = (1 - τ θ v) * (1 + τ θ v) by ring]
    exact mul_ne_zero (one_sub_τ_ne hθ v) (one_add_τ_ne hθ v)
  simp only [cos_sub_τ, wc_add_nat (τ_mem hθ v), τ', div_pow, mul_pow]
  push_cast
  field_simp
  ring

/-! ### The polar form of the factors in front of the integral -/

lemma cpow_polar {R φ : ℝ} (hR : 0 < R) (hφ : φ ∈ Ioc (-Real.pi) Real.pi) (c : ℝ) :
    ((R : ℂ) * exp (φ * I)) ^ (c : ℂ) = (R ^ c : ℝ) * exp ((c * φ : ℝ) * I) := by
  rw [mul_cpow (by rw [arg_ofReal_of_nonneg hR.le, zero_add]; exact arg_mem_Ioc _), ofReal_cpow hR.le,
    cpow_def_of_ne_zero (exp_ne_zero _), log_exp (by simpa using hφ.1) (by simpa using hφ.2)]
  congr 2; push_cast; ring

lemma one_sub_z (θ : ℝ) : 1 - z θ = (2 * Real.sin (θ / 2) : ℝ) * exp (((θ - Real.pi) / 2 : ℝ) * I) := by
  have h1 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [Real.sin_sq_eq_half_sub, mul_div_cancel₀ θ two_ne_zero]; ring
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  rw [z_eq, h1, h2, exp_mul_I, ← ofReal_cos, ← ofReal_sin, sub_div, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two]
  push_cast; ring

lemma one_add_z (θ : ℝ) : 1 + z θ = (2 * Real.cos (θ / 2) : ℝ) * exp ((θ / 2 : ℝ) * I) := by
  have h1 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [Real.cos_sq, mul_div_cancel₀ θ two_ne_zero]; ring
  have h2 : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  rw [z_eq, h1, h2, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  push_cast; ring

lemma one_sub_z_sq' (θ : ℝ) : 1 - z θ ^ 2 = (2 * Real.sin θ : ℝ) * exp ((θ - Real.pi / 2 : ℝ) * I) := by
  rw [one_sub_z_sq, exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_sub_pi_div_two,
    Real.sin_sub_pi_div_two, z_eq]
  simp only [ofReal_neg]
  linear_combination -((2 * Real.sin θ : ℝ) : ℂ) * (Real.sin θ : ℂ) * I_sq

lemma w_cos (θ : ℝ) : w α β (Real.cos θ) = (2 * Real.sin (θ / 2) ^ 2) ^ α * (2 * Real.cos (θ / 2) ^ 2) ^ β := by
  rw [w, Real.sin_sq_eq_half_sub, Real.cos_sq, mul_div_cancel₀ θ two_ne_zero]
  ring_nf

/-- The factors in front of the integral have the phase `ν_k θ - χ + π/2`. -/
lemma prefactor (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    z θ ^ (k + 1) * wc α β (z θ) / r θ 0 =
      √(2 ^ (α + β) * w α β (Real.cos θ) / (2 * Real.sin θ)) * (I * exp ((ν α β k * θ - χ α : ℝ) * I)) := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hπ := Real.pi_pos
  have h1 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, hθ.1]⟩
  have h2 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  have hr : r θ 0 = ((2 * Real.sin θ) ^ (2⁻¹ : ℝ) : ℝ) * exp ((2⁻¹ * (θ - Real.pi / 2) : ℝ) * I) := by
    rw [← cpow_polar (by positivity) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, ← one_sub_z_sq', r, Complex.sqrt]
    simp
  have hw : √(2 ^ (α + β) * w α β (Real.cos θ) / (2 * Real.sin θ)) =
      (2 * Real.sin (θ / 2)) ^ α * (2 * Real.cos (θ / 2)) ^ β / (2 * Real.sin θ) ^ (2⁻¹ : ℝ) := by
    have h3 : 2 ^ (α + β) * w α β (Real.cos θ) =
        ((2 * Real.sin (θ / 2)) ^ α * (2 * Real.cos (θ / 2)) ^ β) ^ 2 := by
      rw [w_cos, Real.rpow_add two_pos, mul_pow, ← Real.rpow_mul_natCast (by positivity),
        ← Real.rpow_mul_natCast (by positivity), mul_comm α, mul_comm β, Nat.cast_ofNat,
        Real.rpow_mul (by positivity), Real.rpow_mul (by positivity), mul_mul_mul_comm,
        ← Real.mul_rpow (by positivity) (by positivity), ← Real.mul_rpow (by positivity) (by positivity)]
      norm_cast
      ring_nf
    rw [Real.sqrt_div (by rw [h3]; positivity), h3, Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow, one_div]
  rw [hw, wc, one_sub_z, one_add_z, cpow_polar (by positivity) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
    cpow_polar (by positivity) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩, hr, z, ← exp_natCast_mul]
  have h3 : exp ((ν α β k * θ - χ α : ℝ) * I) * I = exp ((ν α β k * θ - χ α + Real.pi / 2 : ℝ) * I) := by
    rw [ofReal_add, add_mul, exp_add, ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I]
  rw [mul_comm I, h3]
  have h4 : ((2 * Real.sin θ) ^ (2⁻¹ : ℝ) : ℝ) ≠ (0 : ℂ) := by
    exact_mod_cast (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h5 : exp ((k + 1 : ℕ) * (θ * I)) * exp ((α * ((θ - Real.pi) / 2) : ℝ) * I) *
      exp ((β * (θ / 2) : ℝ) * I) = exp ((ν α β k * θ - χ α + Real.pi / 2 : ℝ) * I) *
        exp ((2⁻¹ * (θ - Real.pi / 2) : ℝ) * I) := by
    rw [← exp_add, ← exp_add, ← exp_add]
    congr 1; simp only [ν, ρ, χ]; push_cast; ring
  rw [div_eq_iff (mul_ne_zero h4 (exp_ne_zero _)), ofReal_div, ofReal_mul ((2 * Real.sin (θ / 2)) ^ α)]
  linear_combination (((2 * Real.sin (θ / 2)) ^ α : ℝ) * ((2 * Real.cos (θ / 2)) ^ β : ℝ) : ℂ) * h5 -
    exp ((ν α β k * θ - χ α + Real.pi / 2 : ℝ) * I) * exp ((2⁻¹ * (θ - Real.pi / 2) : ℝ) * I) *
      div_mul_cancel₀ (((2 * Real.sin (θ / 2)) ^ α : ℝ) * ((2 * Real.cos (θ / 2)) ^ β : ℝ) : ℂ) h4

/-! ### The signal `F_k` and the function of the second kind -/

/-- the powers of a quotient of two numbers in the same open half-plane -/
lemma div_cpow_of_im {a b : ℂ} (h : 0 < a.im ∧ 0 < b.im ∨ a.im < 0 ∧ b.im < 0) (c : ℂ) :
    (a / b) ^ c = a ^ c / b ^ c := by
  have hb : b.im ≠ 0 := by rcases h with h | h <;> [exact h.2.ne'; exact h.2.ne]
  have hb' := arg_lt_pi_iff.2 (.inr hb)
  rw [div_eq_mul_inv, mul_cpow, inv_cpow _ _ hb'.ne, div_eq_mul_inv]
  rw [arg_inv, ite_eq_right hb'.ne]
  have h1 := arg_le_pi a
  have h2 := neg_pi_lt_arg a
  have h3 := neg_pi_lt_arg b
  rcases h with h | h
  · have h4 := arg_nonneg_iff.2 h.1.le
    have h5 := arg_nonneg_iff.2 h.2.le
    constructor <;> linarith
  · have h4 := arg_neg_iff.2 h.1
    have h5 := arg_neg_iff.2 h.2
    constructor <;> linarith

lemma B_cpow {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v c : ℝ) :
    B s θ v ^ (c : ℂ) = ((1 + v ^ 2) ^ (c / 2) : ℝ) *
      ((1 - s * τ θ v) ^ (c : ℂ) / (1 - s * z θ) ^ (c : ℂ)) := by
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have h1 := τ_im_pos hθ v
  have h2 : 0 < (z θ).im := τ_zero θ ▸ τ_im_pos hθ 0
  rw [B, mul_cpow, div_cpow_of_im, ← ofReal_cpow (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
    ← Real.rpow_mul h0.le, one_div_mul_eq_div]
  · rcases hs with rfl | rfl <;> simp [h1, h2]
  · rw [arg_ofReal_of_nonneg (Real.sqrt_nonneg _), zero_add]; exact arg_mem_Ioc _

lemma F_eq (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    F α β k θ = c α β k * (r θ 0 / wc α β (z θ)) *
      ∫ v : ℝ, wc α β (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1)) := by
  rw [F, mul_assoc, ← integral_const_mul (r θ 0 / wc α β (z θ))]
  refine congrArg _ (integral_congr_ae (.of_forall fun v => ?_))
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have h1 : (1 + v ^ 2) ^ (ν α β k + 1 / 2) =
      (1 + v ^ 2) ^ (α / 2) * (1 + v ^ 2) ^ (β / 2) * (1 + v ^ 2) ^ (k + 1) := by
    rw [← Real.rpow_add h0, ← Real.rpow_natCast (1 + v ^ 2), ← Real.rpow_add h0]
    congr 1; simp only [ν, ρ]; push_cast; ring
  have h2 : ((1 + v ^ 2) ^ (α / 2) : ℝ) ≠ (0 : ℂ) := by exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
  have h3 : ((1 + v ^ 2) ^ (β / 2) : ℝ) ≠ (0 : ℂ) := by exact_mod_cast (Real.rpow_pos_of_pos h0 _).ne'
  simp only [A, h1]
  rw [B_cpow (.inl rfl) hθ, B_cpow (.inr rfl) hθ, wc, wc]
  push_cast
  simp only [neg_mul, sub_neg_eq_add]
  field_simp

lemma wc_ne_zero {u : ℂ} (hu : u ∈ Ω) : wc α β u ≠ 0 :=
  mul_ne_zero (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hu.1)))
    (cpow_ne_zero_iff.2 (.inl (slitPlane_ne_zero hu.2)))

lemma w_cos_pos (hθ : θ ∈ Ioo 0 Real.pi) : 0 < w α β (Real.cos θ) := w_pos (cos_mem hθ)

lemma c_pos (hα : -1 < α) (hβ : -1 < β) (k : ℕ) : 0 < c α β k := by
  have := h_pos k hα hβ
  have := Real.pi_pos
  unfold c; positivity

/-- The function of the second kind is `√(2π h_k w / sin θ) · i e^{i(ν_k θ - χ)} F_k(θ)`. -/
lemma L_P_eq_F (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    𝓛 θ α β (fun u => aeval u (P k α β) / (Real.cos θ - u)) =
      √(2 * Real.pi * h α β k * w α β (Real.cos θ) / Real.sin θ) *
        (I * (exp ((ν α β k * θ - χ α : ℝ) * I) * F α β k θ)) := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hw := w_cos_pos (α := α) (β := β) hθ
  have hh := h_pos k hα hβ
  have hπ := Real.pi_pos
  have hc : (c α β k : ℂ) ≠ 0 := by exact_mod_cast (c_pos hα hβ k).ne'
  have h1 : 2 * √(2 ^ (α + β) * w α β (Real.cos θ) / (2 * Real.sin θ)) =
      c α β k * √(2 * Real.pi * h α β k * w α β (Real.cos θ) / Real.sin θ) := by
    rw [← sq_eq_sq₀ (by positivity) (mul_nonneg (c_pos hα hβ k).le (by positivity)), mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), c, div_pow, Real.sq_sqrt (by positivity),
      ← Real.rpow_mul_natCast (by norm_num), show ρ α β * (2 : ℕ) = α + β + 1 by rw [ρ]; push_cast; ring,
      Real.rpow_add_one (by norm_num)]
    field_simp
  have h2 := wc_ne_zero (α := α) (β := β) (mem_Ω_of_im (τ_zero θ ▸ τ_im_pos hθ 0))
  have h3 := r_ne_zero hθ 0
  have h4 := prefactor (α := α) (β := β) hθ k
  rw [div_eq_iff h3] at h4
  have h1' := congrArg ((↑) : ℝ → ℂ) h1
  rw [ofReal_mul, ofReal_mul, ofReal_ofNat] at h1'
  rw [L_P_cos hα hβ hθ, F_eq hθ]
  generalize exp ((ν α β k * θ - χ α : ℝ) * I) = e at *
  generalize (∫ v : ℝ, wc α β (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1))) = J
  generalize √(2 * Real.pi * h α β k * w α β (Real.cos θ) / Real.sin θ) = a at *
  generalize √(2 ^ (α + β) * w α β (Real.cos θ) / (2 * Real.sin θ)) = b at *
  field_simp
  linear_combination 2 * J * h4 + I * e * r θ 0 * J * h1'

/-- **Theorem 4 (a)** -/
theorem S_eq (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    S α β k θ = (exp ((ν α β k * θ - χ α : ℝ) * I) * F α β k θ).re := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hw := w_cos_pos (α := α) (β := β) hθ
  have hh := h_pos k hα hβ
  have hπ := Real.pi_pos
  have h1 := L_kernel_im hα hβ hθ (P k α β) (cos_mem hθ) (sin_sq_pos hθ) (norm_cos_sub_τ_ge hθ)
  rw [L_P_eq_F hα hβ hθ, im_ofReal_mul, I_mul_im] at h1
  have h2 : 0 < √(2 * Real.pi * h α β k * w α β (Real.cos θ) / Real.sin θ) := by positivity
  refine mul_left_cancel₀ h2.ne' ?_
  rw [h1, S, eval_p hα hβ]
  have h3 : √(2 * Real.pi * h α β k * w α β (Real.cos θ) / Real.sin θ) *
      √(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) = Real.pi * w α β (Real.cos θ) * √(h α β k) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity), Real.sq_sqrt hh.le]
    field_simp
  have h4 : √(h α β k) ≠ 0 := by positivity
  rw [← mul_assoc, h3]
  field_simp

end Jacobi
