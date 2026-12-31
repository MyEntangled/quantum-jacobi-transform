import Jacobi.Signal

open Set MeasureTheory Filter Topology Complex Metric Polynomial

noncomputable section

namespace Jacobi

variable {θ α β : ℝ}

/-! ### The Wronskian of the two solutions -/

/-- the difference quotient `(f(X) - f(x)) / (X - x)` -/
def dq (x : ℝ) (f : ℝ[X]) : ℝ[X] := f /ₘ (X - C x)

lemma dq_spec (x : ℝ) (f : ℝ[X]) : f = C (f.eval x) + (X - C x) * dq x f := by
  rw [← modByMonic_X_sub_C_eq_C_eval, dq, modByMonic_add_div]

lemma natDegree_dq {f : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n + 1) (x : ℝ) : (dq x f).natDegree ≤ n := by
  rw [dq, natDegree_divByMonic f (monic_X_sub_C x), natDegree_X_sub_C]; omega

lemma coeff_dq {f : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n + 1) (x : ℝ) :
    (dq x f).coeff n = f.coeff (n + 1) := by
  have h : (dq x f).coeff (n + 1) = 0 :=
    coeff_eq_zero_of_natDegree_lt ((natDegree_dq hf x).trans_lt n.lt_succ_self)
  conv_rhs => rw [dq_spec x f]
  rw [coeff_add, coeff_C_succ, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, h]; ring

lemma D_mul (f g : ℝ[X]) : D α β (f * g) = D α β f * g + (1 - X ^ 2) * (f * derivative g) := by
  simp only [D, derivative_mul]; ring

/-- the polynomial part of the Wronskian -/
def 𝓡 (α β : ℝ) (k : ℕ) (x : ℝ) : ℝ[X] :=
  C (2 * ρ α β * (P k α β).eval x) * P k α β - P k α β * dq x ((1 - X ^ 2) * derivative (P k α β)) +
    (1 - X ^ 2) * derivative (P k α β) * dq x (P k α β)

lemma Int_R (hα : -1 < α) (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    Int α β (𝓡 α β k x) = 2 * ν α β k * h α β k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hP := natDegree_P_le (m + 1) α β
  have hs : ((1 - X ^ 2) * derivative (P (m + 1) α β)).natDegree ≤ m + 1 + 1 := by
    have := (natDegree_derivative_le (P (m + 1) α β)).trans (Nat.sub_le_sub_right hP 1)
    refine natDegree_mul_le.trans ?_
    have h2 : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
    omega
  have h1 : 𝓡 α β (m + 1) x = P (m + 1) α β * (C (2 * ρ α β * (P (m + 1) α β).eval x) -
      dq x ((1 - X ^ 2) * derivative (P (m + 1) α β)) - D α β (dq x (P (m + 1) α β))) +
        D α β (dq x (P (m + 1) α β) * P (m + 1) α β) := by
    rw [𝓡, D_mul]; ring
  set Y := C (2 * ρ α β * (P (m + 1) α β).eval x) -
      dq x ((1 - X ^ 2) * derivative (P (m + 1) α β)) - D α β (dq x (P (m + 1) α β)) with hY
  have h2 : Y.natDegree ≤ m + 1 := by
    refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
    · exact (natDegree_C _).trans_le (Nat.zero_le _)
    · exact natDegree_dq hs x
    · exact natDegree_D_le (natDegree_dq hP x)
  have h3 : Y.coeff (m + 1) = 2 * ν α β (m + 1 : ℕ) * (P (m + 1) α β).coeff (m + 1) := by
    rw [hY, coeff_sub, coeff_sub, coeff_C_succ, coeff_dq hs, coeff_D (natDegree_dq hP x), coeff_dq hP,
      sub_mul, one_mul, coeff_sub, coeff_X_pow_mul, coeff_derivative, coeff_derivative,
      coeff_eq_zero_of_natDegree_lt (by omega : (P (m + 1) α β).natDegree < m + 1 + 1 + 1), ν, ρ]
    push_cast; ring
  have h4 := Int_P_sq (m + 1) hα hβ
  rw [Int_P_mul _ hα hβ hP] at h4
  rw [h1, Int_add hα hβ, Int_D hα hβ, Int_P_mul _ hα hβ h2, h3, ← h4]
  ring

lemma aeval_dq (x : ℝ) (f : ℝ[X]) (u : ℂ) : aeval u f = (f.eval x : ℝ) + (u - x) * aeval u (dq x f) := by
  conv_lhs => rw [dq_spec x f]
  simp

/-- The Wronskian of `P_k w` and the function of the second kind is constant. -/
lemma wronskian (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    (hx : x = Real.cos θ) :
    (((1 - x ^ 2) * (P k α β).eval x : ℝ) : ℂ) * 𝓛 θ α β (fun u => aeval u (P k α β) / (x - u) ^ 2) +
      (((P k α β).eval x * (β - α - (α + β) * x) + (1 - x ^ 2) * (derivative (P k α β)).eval x : ℝ) : ℂ) *
        𝓛 θ α β (fun u => aeval u (P k α β) / (x - u) ^ 1) = (-(2 * ν α β k * h α β k) : ℝ) := by
  have hδ := sin_sq_pos hθ
  have hb := norm_cos_sub_τ_ge hθ
  rw [← hx] at hb
  have i1 := integrable_quot hα hβ hθ hδ hb (P k α β) 2
  have i2 := integrable_quot hα hβ hθ hδ hb (P k α β) 1
  have i3 := integrable_quot hα hβ hθ hδ hb (D α β (P k α β)) 1
  have i4 := integrable_quot (by linarith : -1 < α + 1) (by linarith : -1 < β + 1) hθ hδ hb (P k α β) 2
  have h1 := L_D hα hβ hθ hδ hb (P k α β) 1
  have h2 : 𝓛 θ α β (fun u => aeval u (𝓡 α β k x)) = ((P k α β).eval x : ℝ) *
      (𝓛 θ α β (fun u => aeval u (D α β (P k α β)) / (x - u) ^ 1) +
        𝓛 θ (α + 1) (β + 1) (fun u => aeval u (P k α β) / (x - u) ^ 2)) -
      (((1 - x ^ 2) * (P k α β).eval x : ℝ) * 𝓛 θ α β (fun u => aeval u (P k α β) / (x - u) ^ 2) +
        ((P k α β).eval x * (β - α - (α + β) * x) + (1 - x ^ 2) * (derivative (P k α β)).eval x : ℝ) *
          𝓛 θ α β (fun u => aeval u (P k α β) / (x - u) ^ 1)) := by
    simp only [𝓛]
    rw [← integral_add i3 i4, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_add (i1.const_mul _) (i2.const_mul _),
      ← integral_sub ((i3.fun_add i4).const_mul _) ((i1.const_mul _).fun_add (i2.const_mul _))]
    refine integral_congr_ae (.of_forall fun v => ?_)
    have h0 := norm_pos_iff.1 (hδ.trans_le (hb v))
    have e1 := aeval_dq x (P k α β) (τ θ v)
    have e2 := aeval_dq x ((1 - X ^ 2) * derivative (P k α β)) (τ θ v)
    simp only [eval_mul, eval_sub, eval_one, eval_pow, eval_X, map_mul, map_sub, map_one, map_pow, aeval_X] at e2
    simp only [wc_succ (τ_mem hθ v), 𝓡, D, map_add, map_sub, map_mul, map_one, map_pow, aeval_X, aeval_C,
      coe_algebraMap, ρ]
    push_cast at e2 ⊢
    generalize aeval (τ θ v) (dq x (P k α β)) = q1 at *
    generalize aeval (τ θ v) (dq x ((1 - X ^ 2) * derivative (P k α β))) = q2 at *
    generalize aeval (τ θ v) (P k α β) = p at *
    generalize aeval (τ θ v) (derivative (P k α β)) = p' at *
    field_simp
    linear_combination wc α β (τ θ v) * τ' θ v * (τ θ v - x) * (p * e2 - (1 - τ θ v ^ 2) * p' * e1)
  rw [L_aeval hα hβ hθ, Int_R hα hβ hk] at h2
  rw [Nat.cast_one, one_mul] at h1
  rw [h1, mul_zero, zero_sub] at h2
  rw [ofReal_neg, h2, neg_neg]

/-! ### The derivative of the function of the second kind -/

lemma half_le_norm {x y δ : ℝ} {t : ℂ} (h : δ ≤ ‖(x : ℂ) - t‖) (hy : y ∈ ball x (δ / 2)) :
    δ / 2 ≤ ‖(y : ℂ) - t‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (x : ℂ) y t
  rw [← ofReal_sub, norm_real, norm_sub_rev x] at h1
  linarith [mem_ball_iff_norm.1 hy]

lemma hasDerivAt_L (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (g : ℝ[X]) {x δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ v, δ ≤ ‖(x : ℂ) - τ θ v‖) :
    HasDerivAt (fun y : ℝ => 𝓛 θ α β fun u => aeval u g / (y - u) ^ 1)
      (-𝓛 θ α β fun u => aeval u g / (x - u) ^ 2) x := by
  obtain ⟨C, hC⟩ := exists_bound_quot hθ hδ hb g 0
  have h2 : 0 < δ / 2 := by positivity
  have hq (y : ℝ) (hy : y ∈ ball x (δ / 2)) := fun v => half_le_norm (hb v) hy
  have := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (s := ball x (δ / 2))
    (F := fun (y : ℝ) v => aeval (τ θ v) g / (y - τ θ v) ^ 1 * wc α β (τ θ v) * τ' θ v)
    (F' := fun (y : ℝ) v => -(aeval (τ θ v) g / (y - τ θ v) ^ 2 * wc α β (τ θ v) * τ' θ v))
    (bound := fun v => C / (δ / 2) ^ 2 * ‖wc α β (τ θ v) * τ' θ v‖)
    (ball_mem_nhds x h2) ?_ (integrable_quot hα hβ hθ hδ hb g 1) ?_ ?_ ?_ ?_).2
  · simpa only [𝓛, integral_neg] using this
  · filter_upwards [ball_mem_nhds x h2] with y hy
    exact (integrable_quot hα hβ hθ h2 (hq y hy) g 1).aestronglyMeasurable
  · exact (integrable_quot hα hβ hθ hδ hb g 2).aestronglyMeasurable.neg
  · refine .of_forall fun v y hy => ?_
    rw [norm_neg, mul_assoc, norm_mul, norm_div, norm_pow]
    gcongr
    · exact (norm_nonneg _).trans (hC v)
    · simpa using hC v
    · exact hq y hy v
  · exact (integrable_wc_τ hα hβ hθ).norm.const_mul _
  · refine .of_forall fun v y hy => ?_
    have h0 : (y : ℂ) - τ θ v ≠ 0 := norm_pos_iff.1 (h2.trans_le (hq y hy v))
    have h3 := ((hasDerivAt_id (y : ℂ)).sub_const (τ θ v)).comp_ofReal
    have h4 := (((h3.fun_pow 1).fun_inv (pow_ne_zero 1 h0)).const_mul (aeval (τ θ v) g)).mul_const (wc α β (τ θ v) * τ' θ v)
    simp only [← div_eq_mul_inv, ← mul_assoc] at h4
    refine h4.congr_deriv ?_
    simp; field_simp

/-! ### The equation for the phase -/

/-- the exact signal `e^{i(ν_k θ - χ)} F_k(θ)`, whose real part is `S_k(θ)` -/
def U (α β : ℝ) (k : ℕ) (θ : ℝ) : ℂ := exp ((ν α β k * θ - χ α : ℝ) * I) * F α β k θ

/-- the modulus `√(2π h_k w / sin θ)` in `L_P_eq_F` -/
def amp (α β : ℝ) (k : ℕ) (θ : ℝ) : ℝ := √(2 * Real.pi * h α β k * w α β (Real.cos θ) / Real.sin θ)

lemma amp_pos (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) : 0 < amp α β k θ := by
  have := Real.sin_pos_of_mem_Ioo hθ
  have := w_cos_pos (α := α) (β := β) hθ
  have := h_pos k hα hβ
  have := Real.pi_pos
  unfold amp; positivity

/-- The function of the second kind does not depend on the path. -/
lemma L_eventuallyEq (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (g : ℝ[X]) :
    ∀ᶠ t in 𝓝 θ, 𝓛 t α β (fun u => aeval u g / (Real.cos t - u)) =
      𝓛 θ α β (fun u => aeval u g / ((Real.cos t : ℝ) - u)) := by
  have h1 : 0 < Real.sin θ ^ 2 / 6 / 2 := by have := sin_sq_pos hθ; positivity
  filter_upwards [Ioo_mem_nhds hθ.1 hθ.2,
    Real.continuous_cos.continuousAt.preimage_mem_nhds (ball_mem_nhds _ h1)] with t ht h2
  rw [L_kernel hα hβ ht g (cos_mem ht) (sin_sq_pos ht) (norm_cos_sub_τ_ge ht),
    L_kernel hα hβ hθ g (cos_mem ht) h1 fun v => half_le_norm (norm_cos_sub_τ_ge hθ v) h2]

lemma hasDerivAt_w' {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (w α β) (w α β x * (β - α - (α + β) * x) / (1 - x ^ 2)) x := by
  have h0 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
  have h1 := hasDerivAt_w (α := α - 1) (β := β - 1) hx
  have h2 := w_succ (α := α - 1) (β := β - 1) hx
  rw [sub_add_cancel, sub_add_cancel] at h1 h2
  refine h1.congr_deriv ?_
  rw [h2]; field_simp; ring

/-- the imaginary part of the derivative of the function of the second kind -/
lemma im_L_sq (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (g : ℝ[X]) {x : ℝ} (hx : x = Real.cos θ) :
    (1 - x ^ 2) * (𝓛 θ α β fun u => aeval u g / (x - u) ^ 2).im =
      -(Real.pi * w α β x * (g.eval x * (β - α - (α + β) * x) + (1 - x ^ 2) * (derivative g).eval x)) := by
  have hδ := sin_sq_pos hθ
  have hb := norm_cos_sub_τ_ge hθ
  have hx1 := cos_mem hθ
  rw [← hx] at hb hx1
  have h2 := half_pos hδ
  have h3 : HasDerivAt (fun y : ℝ => (𝓛 θ α β fun u => aeval u g / (y - u) ^ 1).im)
      (-(𝓛 θ α β fun u => aeval u g / (x - u) ^ 2)).im x :=
    imCLM.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_L hα hβ hθ g hδ hb)
  have h4 : HasDerivAt (fun y : ℝ => Real.pi * (g.eval y * w α β y)) _ x :=
    ((g.hasDerivAt x).fun_mul (hasDerivAt_w' hx1)).const_mul Real.pi
  have h5 : (fun y : ℝ => (𝓛 θ α β fun u => aeval u g / (y - u) ^ 1).im) =ᶠ[𝓝 x]
      fun y : ℝ => Real.pi * (g.eval y * w α β y) := by
    filter_upwards [Ioo_mem_nhds hx1.1 hx1.2, ball_mem_nhds _ h2] with y hy hy'
    simp only [pow_one]
    exact L_kernel_im hα hβ hθ g hy h2 fun v => half_le_norm (hb v) hy'
  have h6 := h3.unique (h4.congr_of_eventuallyEq h5)
  have h0 : 1 - x ^ 2 ≠ 0 := by nlinarith [hx1.1, hx1.2]
  rw [neg_im, neg_eq_iff_eq_neg] at h6
  rw [h6]; field_simp; ring

lemma differentiableAt_amp (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    DifferentiableAt ℝ (amp α β k) θ := by
  have := Real.sqrt_pos.1 (amp_pos hα hβ hθ k)
  refine DifferentiableAt.sqrt ?_ this.ne'
  exact (((hasDerivAt_w' (cos_mem hθ)).comp θ (Real.hasDerivAt_cos θ)).differentiableAt.const_mul _).fun_div
    Real.differentiableAt_sin (Real.sin_pos_of_mem_Ioo hθ).ne'

/-- The phase of `U` grows at the rate `ν_k / |U|²`. -/
lemma exists_deriv_U (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    ∃ U', HasDerivAt (U α β k) U' θ ∧ (starRingEnd ℂ (U α β k θ) * U').im = ν α β k := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hw := w_cos_pos (α := α) (β := β) hθ
  have hh := h_pos k hα hβ
  have hπ := Real.pi_pos
  have ha := amp_pos hα hβ hθ k
  have hδ := sin_sq_pos hθ
  have hb := norm_cos_sub_τ_ge hθ
  have h1 : U α β k =ᶠ[𝓝 θ] fun t => -I * ((amp α β k t)⁻¹ : ℝ) *
      𝓛 θ α β (fun u => aeval u (P k α β) / ((Real.cos t : ℝ) - u) ^ 1) := by
    filter_upwards [L_eventuallyEq hα hβ hθ (P k α β), Ioo_mem_nhds hθ.1 hθ.2] with t h2 ht
    have h3 : (amp α β k t : ℂ) ≠ 0 := by exact_mod_cast (amp_pos hα hβ ht k).ne'
    simp only [pow_one]
    rw [← h2, L_P_eq_F hα hβ ht, ← amp, ← U, ofReal_inv]
    field_simp; rw [I_sq]; ring
  have h2 := ((differentiableAt_amp hα hβ hθ k).fun_inv ha.ne').hasDerivAt.ofReal_comp
  have h3 := (hasDerivAt_L hα hβ hθ (P k α β) hδ hb).scomp θ (Real.hasDerivAt_cos θ)
  have h4 := ((h2.const_mul (-I)).fun_mul h3).congr_of_eventuallyEq h1
  refine ⟨_, h4, ?_⟩
  have e1 : (𝓛 θ α β fun u => aeval u (P k α β) / ((Real.cos θ : ℝ) - u) ^ 1).im =
      Real.pi * ((P k α β).eval (Real.cos θ) * w α β (Real.cos θ)) := by
    simpa only [pow_one] using L_kernel_im hα hβ hθ (P k α β) (cos_mem hθ) hδ hb
  have e2 := im_L_sq hα hβ hθ (P k α β) rfl
  have e3 := congrArg re (wronskian hα hβ hθ hk rfl)
  rw [h1.self_of_nhds]
  simp only [Function.comp]
  have ha2 : (amp α β k θ)⁻¹ ^ 2 = Real.sin θ / (2 * Real.pi * h α β k * w α β (Real.cos θ)) := by
    rw [inv_pow, amp, Real.sq_sqrt (by positivity), inv_div]
  generalize (amp α β k θ)⁻¹ = b at *
  generalize deriv (fun x => (amp α β k x)⁻¹) θ = b'
  generalize (𝓛 θ α β fun u => aeval u (P k α β) / ((Real.cos θ : ℝ) - u) ^ 1) = Q at *
  generalize (𝓛 θ α β fun u => aeval u (P k α β) / ((Real.cos θ : ℝ) - u) ^ 2) = Q₂ at *
  have hx : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by rw [Real.sin_sq]
  rw [add_re, re_ofReal_mul, re_ofReal_mul, ofReal_re, hx] at e3
  rw [hx] at e2
  have e4 : (starRingEnd ℂ (-I * b * Q) * (-I * b' * Q + -I * b * (-Real.sin θ • -Q₂))).im =
      b ^ 2 * Real.sin θ * (Q.re * Q₂.im - Q.im * Q₂.re) := by
    simp [-ofReal_sin]; ring
  rw [e4, ha2, e1, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linear_combination Q.re * e2 - Real.pi * w α β (Real.cos θ) * e3

lemma ν_pos (hα : -1 < α) (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) : 0 < ν α β k := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [ν, ρ]; linarith

lemma U_ne_zero (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    U α β k θ ≠ 0 := fun h => by
  obtain ⟨U', -, h2⟩ := exists_deriv_U hα hβ hθ hk
  rw [h, map_zero, zero_mul, zero_im] at h2
  exact (ν_pos hα hβ hk).ne h2

/-- `F_k` has no zeros on `(0, π)`. -/
lemma F_ne_zero (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) {k : ℕ} (hk : 1 ≤ k) :
    F α β k θ ≠ 0 := right_ne_zero_of_mul (U_ne_zero hα hβ hθ hk)

/-! ### The weights -/

variable {N : ℕ}

lemma lam_eq (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    lam α β N j = Real.pi / ν α β N * (w α β (x α β N j) * Real.sin (Jacobi.θ α β N j)) *
      ‖F α β N (Jacobi.θ α β N j)‖ ^ 2 := by
  have hN : 1 ≤ N := j.pos
  have hθ := θ_mem hα hβ j
  have hP : (P N α β).eval (x α β N j) = 0 := eval_P_node hα hβ j
  have hπ := Real.pi_pos
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hw := w_cos_pos (α := α) (β := β) hθ
  have hh := h_pos N hα hβ
  have hν := ν_pos hα hβ hN
  have hδ := sin_sq_pos hθ
  have hb := norm_cos_sub_τ_ge hθ
  set q := dq (x α β N j) (P N α β) with hq
  have hspec (u : ℝ) : (P N α β).eval u = (u - x α β N j) * q.eval u := by
    conv_lhs => rw [dq_spec (x α β N j) (P N α β), hP]
    simp [hq]
  have h1 : q.eval (x α β N j) = (derivative (P N α β)).eval (x α β N j) := by
    conv_rhs => rw [dq_spec (x α β N j) (P N α β)]
    simp [hq]
  -- the weight and the function of the second kind
  have h2 : lam α β N j * (derivative (P N α β)).eval (x α β N j) = Int α β q := by
    rw [Int, ← isWeights_lam hα hβ hN q, Finset.sum_eq_single j _ (by simp)]
    · rw [← h1]; rfl
    · intro i _ hij
      have h3 : (0 : ℝ) = _ := (eval_P_node hα hβ i).symm.trans (hspec (x α β N i))
      rw [eq_comm, mul_eq_zero] at h3
      exact mul_eq_zero_of_right _ (h3.resolve_left (sub_ne_zero.2 ((x_injective hα hβ).ne hij)))
    · have : q.natDegree ≤ N - 1 := natDegree_dq ((natDegree_P_le N α β).trans (by omega)) _
      omega
  have h3 : 𝓛 (Jacobi.θ α β N j) α β (fun u => aeval u (P N α β) / (x α β N j - u) ^ 1) = (-Int α β q : ℝ) := by
    rw [ofReal_neg, ← L_aeval hα hβ hθ, neg_eq_neg_one_mul, ← L_const_mul]
    refine L_congr fun v => ?_
    have h0 : (x α β N j : ℂ) - τ (Jacobi.θ α β N j) v ≠ 0 := norm_pos_iff.1 (hδ.trans_le (hb v))
    have h4 := aeval_dq (x α β N j) (P N α β) (τ (Jacobi.θ α β N j) v)
    rw [hP, ofReal_zero, zero_add] at h4
    rw [h4]
    field_simp; ring
  have h4 := wronskian hα hβ hθ hN (x := x α β N j) rfl
  rw [h3, hP, mul_zero, ofReal_zero, zero_mul, zero_mul, zero_add, zero_add, ← ofReal_mul, ofReal_inj] at h4
  have h5 := L_P_eq_F hα hβ hθ N
  simp only [pow_one] at h3
  have h6 := congrArg (‖·‖ ^ 2) (h3.symm.trans h5)
  simp only [norm_mul, norm_I, norm_exp_ofReal_mul_I, norm_real, one_mul, Real.norm_eq_abs, mul_pow, sq_abs] at h6
  rw [Real.sq_sqrt (by positivity), neg_sq] at h6
  have hx : 1 - x α β N j ^ 2 = Real.sin (Jacobi.θ α β N j) ^ 2 := by rw [Real.sin_sq]; rfl
  rw [hx] at h4
  refine mul_left_cancel₀ (by positivity : 2 * ν α β N * h α β N ≠ 0) ?_
  have h7 : Real.sin (Jacobi.θ α β N j) ^ 2 * Int α β q ^ 2 =
      Real.sin (Jacobi.θ α β N j) * (2 * Real.pi * h α β N * w α β (x α β N j)) * ‖F α β N (Jacobi.θ α β N j)‖ ^ 2 := by
    rw [h6]; simp only [x]; field_simp
  have h8 : 2 * ν α β N * h α β N * (Real.pi / ν α β N * (w α β (x α β N j) * Real.sin (Jacobi.θ α β N j)) *
      ‖F α β N (Jacobi.θ α β N j)‖ ^ 2) = Real.sin (Jacobi.θ α β N j) *
        (2 * Real.pi * h α β N * w α β (x α β N j)) * ‖F α β N (Jacobi.θ α β N j)‖ ^ 2 := by
    field_simp
  rw [h8, ← h7]
  linear_combination Real.sin (Jacobi.θ α β N j) ^ 2 * Int α β q * h2 + lam α β N j * h4

/-- **Theorem 4 (c)** -/
theorem V_eq_S (hα : -1 < α) (hβ : -1 < β) (k j : Fin N) :
    V α β N k j = √(2 / ν α β N) * ‖F α β N (Jacobi.θ α β N j)‖ * S α β k (Jacobi.θ α β N j) := by
  have hθ := θ_mem hα hβ j
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hw := w_cos_pos (α := α) (β := β) hθ
  have hν := ν_pos hα hβ (k := N) j.pos
  have hπ := Real.pi_pos
  have h1 : √(lam α β N j) = √(2 / ν α β N) * ‖F α β N (Jacobi.θ α β N j)‖ *
      √(Real.pi / 2 * w α β (Real.cos (Jacobi.θ α β N j)) * Real.sin (Jacobi.θ α β N j)) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (lam_pos hα hβ j).le (by positivity), lam_eq hα hβ, ← sq, mul_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    simp only [x]; field_simp
  rw [S, ← mul_assoc, ← h1]; rfl

end Jacobi
