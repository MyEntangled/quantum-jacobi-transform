import Jacobi.Path

open Set MeasureTheory Filter Topology Complex Metric Polynomial

noncomputable section

namespace Jacobi

/-! ### The path can be moved to the segment `[-1, 1]` -/

variable {θ α β : ℝ}

/-- the plane without the half-lines `(-∞, -1]` and `[1, ∞)` -/
def Ω : Set ℂ := {u | 1 - u ∈ slitPlane ∧ 1 + u ∈ slitPlane}

lemma isOpen_Ω : IsOpen Ω :=
  (isOpen_slitPlane.preimage (by fun_prop)).inter (isOpen_slitPlane.preimage (by fun_prop))

lemma mem_Ω_of_im {u : ℂ} (hu : 0 < u.im) : u ∈ Ω :=
  ⟨.inr (by simpa using hu.ne'), .inr (by simpa using hu.ne')⟩

lemma mem_Ω_of_real {t : ℝ} (ht : t ∈ Ioo (-1) 1) : (t : ℂ) ∈ Ω :=
  ⟨.inl (by simpa using ht.2), .inl (by simpa using by linarith [ht.1])⟩

lemma τ_mem (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : τ θ v ∈ Ω := mem_Ω_of_im (τ_im_pos hθ v)

lemma integrable_comp_τ {f : ℂ → ℂ} {a b C : ℝ} (ha : -1 < a) (hb : -1 < b) (hθ : θ ∈ Ioo 0 Real.pi)
    (hf : ContinuousOn f Ω) (hC : ∀ v, ‖f (τ θ v)‖ ≤ C * (‖1 - τ θ v‖ ^ a * ‖1 + τ θ v‖ ^ b)) :
    Integrable fun v => f (τ θ v) * τ' θ v := by
  refine ((integrable_path ha hb hθ).const_mul C).mono'
    ((hf.comp_continuous (continuous_τ hθ) (τ_mem hθ)).mul (continuous_τ' hθ)).aestronglyMeasurable
    (.of_forall fun v => ?_)
  rw [norm_mul, ← mul_assoc]
  gcongr
  exact hC v

lemma norm_le_norm_add_mul_I {u : ℂ} {ε : ℝ} (hu : 0 ≤ u.im * ε) : ‖u‖ ≤ ‖u + ε * I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp
  nlinarith [sq_nonneg ε]

/-- the weight off the real line -/
def wc (α β : ℝ) (u : ℂ) : ℂ := (1 - u) ^ (α : ℂ) * (1 + u) ^ (β : ℂ)

lemma norm_wc (α β : ℝ) (u : ℂ) : ‖wc α β u‖ = ‖1 - u‖ ^ α * ‖1 + u‖ ^ β := by
  rw [wc, norm_mul, norm_cpow_real, norm_cpow_real]

lemma wc_ofReal {t : ℝ} (ht : t ∈ Ioo (-1) 1) : wc α β t = w α β t := by
  rw [wc, w, ofReal_mul, ofReal_cpow (by linarith [ht.2]), ofReal_cpow (by linarith [ht.1])]
  push_cast; rfl

lemma norm_wc_ofReal {t : ℝ} (ht : t ∈ Ioo (-1) 1) :
    ‖1 - (t : ℂ)‖ ^ α * ‖1 + (t : ℂ)‖ ^ β = w α β t := by
  rw [← norm_wc, wc_ofReal ht, norm_real, Real.norm_of_nonneg (w_pos ht).le]

lemma integral_path {f : ℂ → ℂ} {a b C : ℝ} (ha : a ∈ Ioc (-1) 0) (hb : b ∈ Ioc (-1) 0)
    (hf : DifferentiableOn ℂ f Ω)
    (hC : ∀ u ∈ Ω, 0 ≤ u.im → ‖u‖ ≤ 6 → ‖f u‖ ≤ C * (‖1 - u‖ ^ a * ‖1 + u‖ ^ b))
    (hθ : θ ∈ Ioo 0 Real.pi) :
    ∫ v, f (τ θ v) * τ' θ v = ∫ t in (-1 : ℝ)..1, f t := by
  have hC0 : 0 ≤ C := by
    simpa using (norm_nonneg _).trans (hC 0 (by simpa using mem_Ω_of_real (t := 0) (by simp)) le_rfl (by simp))
  have dom {u : ℂ} (h0 : 0 ≤ u.im) (h5 : ‖u‖ ≤ 5) (h1 : 1 - u ≠ 0) (h2 : 1 + u ≠ 0) {ε : ℝ}
      (hε : 0 < ε) (hε1 : ε ≤ 1) : ‖f (u + ε * I)‖ ≤ C * (‖1 - u‖ ^ a * ‖1 + u‖ ^ b) := by
    have him : 0 < (u + ε * I).im := by simp; positivity
    refine (hC _ (mem_Ω_of_im him) him.le ?_).trans ?_
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, norm_real, Real.norm_of_nonneg hε.le]; linarith
    · gcongr ?_ * (?_ * ?_)
      · refine Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h1) ?_ ha.2
        have := norm_le_norm_add_mul_I (u := 1 - u) (ε := -ε) (by simp; positivity)
        convert this using 2; push_cast; ring
      · refine Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 h2) ?_ hb.2
        have := norm_le_norm_add_mul_I (u := 1 + u) (ε := ε) (by simp; positivity)
        convert this using 2; ring
  have hc {u : ℂ} (h0 : 0 ≤ u.im) {ε : ℝ} (hε : 0 < ε) : ContinuousAt f (u + ε * I) :=
    (hf.differentiableAt (isOpen_Ω.mem_nhds (mem_Ω_of_im (by simp; positivity)))).continuousAt
  have hc1 {ε : ℝ} (hε : 0 < ε) : Continuous fun v => f (τ θ v + ε * I) * τ' θ v :=
    (continuous_iff_continuousAt.2 fun v => (hc (τ_im_pos hθ v).le hε).comp (f := fun v => τ θ v + ε * I)
      (((continuous_τ hθ).add_const _).continuousAt)).mul (continuous_τ' hθ)
  have hc2 {ε : ℝ} (hε : 0 < ε) : Continuous fun t : ℝ => f (t + ε * I) :=
    continuous_iff_continuousAt.2 fun t => (hc (u := t) (by simp) hε).comp (f := fun t : ℝ => (t : ℂ) + ε * I)
      (by fun_prop)
  have hi := (integrable_path ha.1 hb.1 hθ).const_mul C
  have dom1 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (v : ℝ) :
      ‖f (τ θ v + ε * I) * τ' θ v‖ ≤ C * (‖1 - τ θ v‖ ^ a * ‖1 + τ θ v‖ ^ b * ‖τ' θ v‖) := by
    rw [norm_mul, ← mul_assoc]
    gcongr
    exact dom (τ_im_pos hθ v).le (norm_τ_le hθ v) (one_sub_τ_ne hθ v) (one_add_τ_ne hθ v) hε hε1
  -- the identity for the function that is shifted by `iε`
  have h1 {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
      ∫ v, f (τ θ v + ε * I) * τ' θ v = ∫ t in (-1 : ℝ)..1, f (t + ε * I) := by
    obtain ⟨G, hG⟩ := (hf.mono (s := ball ((18 / ε : ℝ) * I) (18 / ε)) fun u hu => mem_Ω_of_im <| by
      have := (abs_im_le_norm _).trans_lt (mem_ball_iff_norm.1 hu)
      simp [abs_lt] at this; linarith).isExactOn_ball
    replace hG {u : ℂ} (h0 : 0 ≤ u.im) (h5 : ‖u‖ ≤ 5) : HasDerivAt G (f (u + ε * I)) (u + ε * I) := by
      refine hG _ (mem_ball_iff_norm.2 ?_)
      rw [← sq_lt_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_apply]
      have h6 : ‖u‖ ^ 2 ≤ 25 := by nlinarith [norm_nonneg u]
      rw [Complex.sq_norm, normSq_apply] at h6
      have h7 : 18 / ε * ε = 18 := by field_simp
      have h8 : 18 ≤ 18 / ε := le_div_self (by norm_num) hε hε1
      simp
      nlinarith [mul_nonneg h0 (sub_nonneg.2 (hε1.trans (by linarith : (1:ℝ) ≤ 18 / ε)))]
    have hG1 : Tendsto (fun v => G (τ θ v + ε * I)) atTop (𝓝 (G (1 + ε * I))) :=
      (hG (by simp) (by simp)).continuousAt.tendsto.comp ((tendsto_τ_atTop hθ).add_const _)
    have hG2 : Tendsto (fun v => G (τ θ v + ε * I)) atBot (𝓝 (G (-1 + ε * I))) :=
      (hG (by simp) (by simp)).continuousAt.tendsto.comp ((tendsto_τ_atBot hθ).add_const _)
    rw [integral_of_hasDerivAt_of_tendsto (f := fun v => G (τ θ v + ε * I)) (fun v => ?_)
      (hi.mono' (hc1 hε).aestronglyMeasurable (.of_forall (dom1 hε hε1))) hG2 hG1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => G (t + ε * I)) (fun t ht => ?_)
      ((hc2 hε).intervalIntegrable _ _)]
    · simp
    · rw [uIcc_of_le (by norm_num)] at ht
      have := (hG (u := t) (by simp) (by simpa using (abs_le.2 ht).trans (by norm_num))).comp_add_const (t : ℂ) (ε * I)
      exact this.comp_ofReal
    · exact HasDerivAt.comp (h₂ := G) (h := fun v => τ θ v + ε * I) v
        (hG (τ_im_pos hθ v).le (norm_τ_le hθ v)) ((hasDerivAt_τ hθ v).add_const _)
  have lim {u : ℂ} (hu : u ∈ Ω) : Tendsto (fun ε : ℝ => f (u + ε * I)) (𝓝[>] 0) (𝓝 (f u)) := by
    have h : ContinuousAt (fun ε : ℝ => f (u + ε * I)) 0 :=
      ContinuousAt.comp (g := f) (f := fun ε : ℝ => u + ε * I)
        (by simpa using (hf.differentiableAt (isOpen_Ω.mem_nhds hu)).continuousAt) (by fun_prop)
    simpa using h.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => ∫ v, f (τ θ v + ε * I) * τ' θ v) (𝓝[>] 0)
      (𝓝 (∫ v, f (τ θ v) * τ' θ v)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi (.of_forall fun v => ?_)
    · filter_upwards [self_mem_nhdsWithin] with ε hε using (hc1 hε).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using .of_forall (dom1 hε.1 hε.2)
    · exact (lim (τ_mem hθ v)).mul_const _
  have h3 : Tendsto (fun ε : ℝ => ∫ t in (-1 : ℝ)..1, f (t + ε * I)) (𝓝[>] 0)
      (𝓝 (∫ t in (-1 : ℝ)..1, f t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun t => C * w a b t) ?_ ?_
      ((intervalIntegrable_w ha.1 hb.1).const_mul C) ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε using (hc2 hε).aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε
      filter_upwards [Measure.ae_ne volume 1] with t h1 ht
      rw [uIoc_of_le (by norm_num)] at ht
      have ht' : t ∈ Ioo (-1) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩
      have := dom (u := t) (by simp) (by simpa using (abs_le.2 ⟨ht'.1.le, ht.2⟩).trans (by norm_num))
        (slitPlane_ne_zero (mem_Ω_of_real ht').1) (slitPlane_ne_zero (mem_Ω_of_real ht').2) hε.1 hε.2
      rwa [norm_wc_ofReal ht'] at this
    · filter_upwards [Measure.ae_ne volume 1] with t h1 ht
      rw [uIoc_of_le (by norm_num)] at ht
      exact lim (mem_Ω_of_real ⟨ht.1, lt_of_le_of_ne ht.2 h1⟩)
  exact tendsto_nhds_unique
    (h2.congr' (by filter_upwards [Ioc_mem_nhdsGT one_pos] with ε hε using h1 hε.1 hε.2)) h3

/-! ### Polynomials and the kernel `1 / (x - τ)` -/

lemma hasDerivAt_wc {u : ℂ} (hu : u ∈ Ω) :
    HasDerivAt (wc (α + 1) (β + 1)) (((β - α) - (α + β + 2) * u) * wc α β u) u := by
  have h1 := slitPlane_ne_zero hu.1
  have h2 := slitPlane_ne_zero hu.2
  refine ((((hasDerivAt_id u).const_sub 1).cpow_const (c := (α + 1 : ℝ)) hu.1).fun_mul
    (((hasDerivAt_id u).const_add 1).cpow_const (c := (β + 1 : ℝ)) hu.2)).congr_deriv ?_
  simp only [wc, id, ofReal_add, ofReal_one, add_sub_cancel_right, cpow_add _ _ h1, cpow_add _ _ h2, cpow_one]
  ring

lemma differentiableOn_wc : DifferentiableOn ℂ (wc α β) Ω := fun u hu =>
  ((((hasDerivAt_id u).const_sub 1).cpow_const hu.1).fun_mul
    (((hasDerivAt_id u).const_add 1).cpow_const hu.2)).differentiableAt.differentiableWithinAt

/-- The functional `f ↦ ∫ f(τ) W(τ) dτ` along the path -/
def 𝓛 (θ α β : ℝ) (f : ℂ → ℂ) : ℂ := ∫ v, f (τ θ v) * wc α β (τ θ v) * τ' θ v

lemma integrable_wc_τ (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) :
    Integrable fun v => wc α β (τ θ v) * τ' θ v :=
  integrable_comp_τ (C := 1) hα hβ hθ differentiableOn_wc.continuousOn fun v => by rw [one_mul, norm_wc]

lemma integrable_L (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) {f : ℂ → ℂ} {C : ℝ}
    (hf : Continuous fun v => f (τ θ v)) (hC : ∀ v, ‖f (τ θ v)‖ ≤ C) :
    Integrable fun v => f (τ θ v) * wc α β (τ θ v) * τ' θ v := by
  simpa only [mul_assoc] using
    (integrable_wc_τ hα hβ hθ).bdd_mul hf.aestronglyMeasurable (.of_forall hC)

/-- the size of the singularities at the end points -/
def M (α β : ℝ) (u : ℂ) : ℝ := ‖1 - u‖ ^ min α 0 * ‖1 + u‖ ^ min β 0

lemma M_ge {u : ℂ} (hu : u ∈ Ω) (h6 : ‖u‖ ≤ 6) : (7 : ℝ) ^ min α 0 * 7 ^ min β 0 ≤ M α β u := by
  have h1 := norm_pos_iff.2 (slitPlane_ne_zero hu.1)
  have h2 := norm_pos_iff.2 (slitPlane_ne_zero hu.2)
  unfold M
  gcongr ?_ * ?_
  · exact Real.rpow_le_rpow_of_nonpos h1 (by linarith [norm_sub_le 1 u, norm_one (α := ℂ)]) (min_le_right _ _)
  · exact Real.rpow_le_rpow_of_nonpos h2 (by linarith [norm_add_le 1 u, norm_one (α := ℂ)]) (min_le_right _ _)

lemma exists_bound_wc (α β : ℝ) (g : ℝ[X]) : ∃ C, 0 ≤ C ∧ ∀ u ∈ Ω, ‖u‖ ≤ 6 →
    ‖aeval u g * wc α β u‖ ≤ C * M α β u := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 6).exists_bound_of_continuousOn
    (f := fun u => aeval u g) (by fun_prop)
  have key {y a : ℝ} (hy : 0 < y) (h7 : y ≤ 7) : y ^ a ≤ 7 ^ max a 0 * y ^ min a 0 := by
    calc y ^ a = y ^ max a 0 * y ^ min a 0 := by rw [← Real.rpow_add hy, max_add_min, add_zero]
      _ ≤ _ := by gcongr
  refine ⟨C * (7 ^ max α 0 * 7 ^ max β 0), ?_, fun u hu h6 => ?_⟩
  · have := (norm_nonneg _).trans (hC 0 (by simp)); positivity
  have h1 := norm_pos_iff.2 (slitPlane_ne_zero hu.1)
  have h2 := norm_pos_iff.2 (slitPlane_ne_zero hu.2)
  rw [norm_mul, norm_wc, M]
  calc _ ≤ C * ((7 ^ max α 0 * ‖1 - u‖ ^ min α 0) * (7 ^ max β 0 * ‖1 + u‖ ^ min β 0)) := by
        gcongr
        · exact (norm_nonneg _).trans (hC 0 (by simp))
        · exact hC u (by simpa using h6)
        · exact key h1 (by linarith [norm_sub_le 1 u, norm_one (α := ℂ)])
        · exact key h2 (by linarith [norm_add_le 1 u, norm_one (α := ℂ)])
    _ = _ := by ring

lemma exists_bound_dslope {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) {x : ℂ} (hx : x ∈ Ω) {C : ℝ}
    (h0 : 0 ≤ C) (hC : ∀ u ∈ Ω, ‖u‖ ≤ 6 → ‖f u‖ ≤ C * M α β u) :
    ∃ C, ∀ u ∈ Ω, ‖u‖ ≤ 6 → ‖dslope f x u‖ ≤ C * M α β u := by
  have hΩ := isOpen_Ω.mem_nhds hx
  obtain ⟨δ, hδ, hball⟩ := nhds_basis_closedBall.mem_iff.1 hΩ
  obtain ⟨C₂, hC₂⟩ := (isCompact_closedBall x δ).exists_bound_of_continuousOn
    (((differentiableOn_dslope hΩ).2 hf).continuousOn.mono hball)
  have hc : (0 : ℝ) < 7 ^ min α 0 * 7 ^ min β 0 := by positivity
  set c : ℝ := 7 ^ min α 0 * 7 ^ min β 0
  have h2 : 0 ≤ C₂ := (norm_nonneg _).trans (hC₂ x (mem_closedBall_self hδ.le))
  refine ⟨C₂ / c + (C + ‖f x‖ / c) / δ, fun u hu h6 => ?_⟩
  have hM : c ≤ M α β u := M_ge hu h6
  have hM0 : 0 ≤ M α β u := hc.le.trans hM
  have h1 : 1 ≤ M α β u / c := (one_le_div hc).2 hM
  by_cases hu' : u ∈ closedBall x δ
  · calc _ ≤ C₂ * 1 := by simpa using hC₂ u hu'
      _ ≤ C₂ * (M α β u / c) + (C + ‖f x‖ / c) / δ * M α β u := by
        have : 0 ≤ (C + ‖f x‖ / c) / δ * M α β u := by positivity
        nlinarith
      _ = _ := by ring
  · rw [mem_closedBall, not_le, dist_eq_norm] at hu'
    have hne : u ≠ x := fun h => by simp [h] at hu'; linarith
    rw [dslope_of_ne _ hne, slope_def_field, norm_div]
    calc _ ≤ (C * M α β u + ‖f x‖ * (M α β u / c)) / δ := by
          gcongr
          exact (norm_sub_le _ _).trans (add_le_add (hC u hu h6) (le_mul_of_one_le_right (norm_nonneg _) h1))
      _ ≤ (C + ‖f x‖ / c) / δ * M α β u + C₂ / c * M α β u := by
        have : 0 ≤ C₂ / c * M α β u := by positivity
        refine le_add_of_le_of_nonneg (le_of_eq ?_) this
        ring
      _ = _ := by ring

lemma min_mem {α : ℝ} (hα : -1 < α) : min α 0 ∈ Ioc (-1) 0 :=
  ⟨lt_min hα (by norm_num), min_le_right _ _⟩

lemma differentiableOn_aeval_mul_wc (g : ℝ[X]) :
    DifferentiableOn ℂ (fun u => aeval u g * wc α β u) Ω :=
  g.differentiable_aeval.differentiableOn.mul differentiableOn_wc

lemma aeval_coe (g : ℝ[X]) (t : ℝ) : aeval (t : ℂ) g = (g.eval t : ℝ) :=
  aeval_algebraMap_apply_eq_algebraMap_eval t g

/-- For polynomials, the integral along the path is the integral over `[-1, 1]`. -/
lemma L_aeval (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (g : ℝ[X]) :
    𝓛 θ α β (fun u => aeval u g) = Int α β g := by
  obtain ⟨C, -, hC⟩ := exists_bound_wc α β g
  rw [𝓛, integral_path (min_mem hα) (min_mem hβ) (differentiableOn_aeval_mul_wc g)
    (fun u hu _ => hC u hu) hθ, Int, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun t ht => ?_
  rw [wc_ofReal ht, ofReal_mul, aeval_coe]

/-- the value of `∫ dτ / (x - τ)` along the path -/
def κ (x : ℝ) : ℂ := log (I * (x + 1)) - log (I * (x - 1))

lemma κ_im {x : ℝ} (hx : x ∈ Ioo (-1) 1) : (κ x).im = Real.pi := by
  have h1 : arg (I * (x + 1)) = Real.pi / 2 := by
    have := arg_ofReal_mul (r := x + 1) (by linarith [hx.1]) I
    rw [arg_I] at this; rw [← this]; push_cast; ring_nf
  have h2 : arg (I * (x - 1)) = -(Real.pi / 2) := by
    have := arg_ofReal_mul (r := 1 - x) (by linarith [hx.2]) (-I)
    rw [arg_neg_I] at this; rw [← this]; push_cast; ring_nf
  rw [κ, sub_im, log_im, log_im, h1, h2]; ring

lemma integrable_kernel (hθ : θ ∈ Ioo 0 Real.pi) {x δ : ℝ} (hδ : 0 < δ)
    (h : ∀ v, δ ≤ ‖(x : ℂ) - τ θ v‖) : Integrable fun v => τ' θ v / (x - τ θ v) := by
  have h0 (v) : (x : ℂ) - τ θ v ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h v))
  refine ((integrable_path (a := 0) (b := 0) (by norm_num) (by norm_num) hθ).mul_const δ⁻¹).mono'
    ((continuous_τ' hθ).div (continuous_const.sub (continuous_τ hθ)) h0).aestronglyMeasurable
    (.of_forall fun v => ?_)
  rw [norm_div, div_eq_mul_inv]
  simp only [Real.rpow_zero, one_mul]
  gcongr
  exact h v

lemma integral_kernel (hθ : θ ∈ Ioo 0 Real.pi) {x δ : ℝ} (hx : x ∈ Ioo (-1) 1) (hδ : 0 < δ)
    (h : ∀ v, δ ≤ ‖(x : ℂ) - τ θ v‖) : ∫ v, τ' θ v / (x - τ θ v) = κ x := by
  have hx1 : I * ((x : ℂ) - 1) ∈ slitPlane := .inr (by simpa using by linarith [hx.2])
  have hx2 : I * ((x : ℂ) + 1) ∈ slitPlane := .inr (by simpa using by linarith [hx.1])
  have h0 (v) : (x : ℂ) - τ θ v ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h v))
  have hd (v : ℝ) : HasDerivAt (fun v => -log (I * (x - τ θ v))) (τ' θ v / (x - τ θ v)) v := by
    refine ((((hasDerivAt_τ hθ v).const_sub (x : ℂ)).const_mul I).clog_real ?_).neg.congr_deriv ?_
    · exact .inl (by simpa using τ_im_pos hθ v)
    · have := h0 v; field_simp
  have hlim {l : Filter ℝ} {y : ℂ} (hl : Tendsto (τ θ) l (𝓝 y)) (hy : I * (x - y) ∈ slitPlane) :
      Tendsto (fun v => -log (I * (x - τ θ v))) l (𝓝 (-log (I * (x - y)))) :=
    ((hl.const_sub (x : ℂ)).const_mul I |>.clog hy).neg
  rw [integral_of_hasDerivAt_of_tendsto hd (integrable_kernel hθ hδ h)
    (hlim (tendsto_τ_atBot hθ) (by simpa using hx2)) (hlim (tendsto_τ_atTop hθ) hx1), κ]
  simp only [sub_neg_eq_add]; ring

/-- The integral against the kernel `1 / (x - τ)`. -/
lemma L_kernel (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (g : ℝ[X]) {x δ : ℝ} (hx : x ∈ Ioo (-1) 1)
    (hδ : 0 < δ) (h : ∀ v, δ ≤ ‖(x : ℂ) - τ θ v‖) :
    𝓛 θ α β (fun u => aeval u g / (x - u)) = (g.eval x * w α β x : ℝ) * κ x -
      ∫ t in (-1 : ℝ)..1, dslope (fun u => aeval u g * wc α β u) x t := by
  set f := fun u => aeval u g * wc α β u with hf
  have hxΩ := mem_Ω_of_real hx
  obtain ⟨C, hC0, hC⟩ := exists_bound_wc α β g
  obtain ⟨C', hC'⟩ := exists_bound_dslope (differentiableOn_aeval_mul_wc g) hxΩ hC0 hC
  have hfx : f x = (g.eval x * w α β x : ℝ) := by rw [hf]; simp only; rw [aeval_coe, wc_ofReal hx, ofReal_mul]
  have hd := (differentiableOn_dslope (isOpen_Ω.mem_nhds hxΩ)).2 (differentiableOn_aeval_mul_wc (α := α) (β := β) g)
  rw [← integral_path (min_mem hα) (min_mem hβ) hd (fun u hu _ => hC' u hu) hθ, ← hfx,
    ← integral_kernel hθ hx hδ h, ← integral_const_mul, ← integral_sub, 𝓛]
  · congr 1 with v
    have h0 : (x : ℂ) - τ θ v ≠ 0 := norm_pos_iff.1 (hδ.trans_le (h v))
    have h1 : τ θ v - x ≠ 0 := by rw [← neg_sub]; exact neg_ne_zero.2 h0
    rw [dslope_of_ne _ (sub_ne_zero.1 h1), slope_def_field]
    simp only [hf]
    field_simp
    ring
  · exact (integrable_kernel hθ hδ h).const_mul _
  · exact integrable_comp_τ (min_mem hα).1 (min_mem hβ).1 hθ hd.continuousOn
      fun v => hC' _ (τ_mem hθ v) ((norm_τ_le hθ v).trans (by norm_num))

lemma L_kernel_im (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (g : ℝ[X]) {x δ : ℝ} (hx : x ∈ Ioo (-1) 1)
    (hδ : 0 < δ) (h : ∀ v, δ ≤ ‖(x : ℂ) - τ θ v‖) :
    (𝓛 θ α β fun u => aeval u g / (x - u)).im = Real.pi * (g.eval x * w α β x) := by
  have h1 : ∫ t in (-1 : ℝ)..1, dslope (fun u => aeval u g * wc α β u) x t =
      ∫ t in (-1 : ℝ)..1, (((g.eval t * w α β t - g.eval x * w α β x) / (t - x) : ℝ) : ℂ) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume 1, Measure.ae_ne volume x] with t ht hne h2
    rw [uIoc_of_le (by norm_num)] at h2
    rw [dslope_of_ne _ (by exact_mod_cast hne), slope_def_field, aeval_coe, aeval_coe, wc_ofReal hx,
      wc_ofReal ⟨h2.1, lt_of_le_of_ne h2.2 ht⟩]
    push_cast; rfl
  rw [L_kernel hα hβ hθ g hx hδ h, h1, intervalIntegral.integral_ofReal, sub_im, ofReal_im, im_ofReal_mul,
    κ_im hx]
  ring

end Jacobi
