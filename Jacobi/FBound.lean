import Jacobi.Bounds

open Set MeasureTheory Filter Topology Complex

noncomputable section

namespace Jacobi

variable {α β θ : ℝ}

/-! ### Integrals of powers -/

/-- a consequence of Bernoulli's inequality -/
lemma pow_le_rpow (m : ℕ) {k s : ℝ} (hk : 0 ≤ k) (h1 : m + 1 ≤ s) (h2 : k ≤ s) (v : ℝ) :
    (1 + k * v ^ 2) ^ (m + 1) ≤ (m + 1) ^ (m + 1) * (1 + v ^ 2) ^ s := by
  have h0 : (0 : ℝ) < m + 1 := by positivity
  have hs : 0 ≤ s := h0.le.trans h1
  have h3 : 1 + s / (m + 1) * v ^ 2 ≤ (1 + v ^ 2) ^ (s / (m + 1)) :=
    one_add_mul_self_le_rpow_one_add (by nlinarith [sq_nonneg v]) ((one_le_div h0).2 h1)
  calc (1 + k * v ^ 2) ^ (m + 1) ≤ ((m + 1) * (1 + s / (m + 1) * v ^ 2)) ^ (m + 1) := by
        gcongr
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ h0.ne']
        nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg v), m.cast_nonneg (α := ℝ)]
    _ ≤ (m + 1) ^ (m + 1) * ((1 + v ^ 2) ^ (s / (m + 1))) ^ (m + 1) := by rw [mul_pow]; gcongr
    _ = _ := by
        rw [← Real.rpow_natCast ((1 + v ^ 2) ^ (s / (m + 1))), ← Real.rpow_mul (by positivity)]
        push_cast; rw [div_mul_cancel₀ _ h0.ne']

lemma integral_inv_one_add_mul_sq {k : ℝ} (hk : 0 < k) :
    Integrable (fun v : ℝ => (1 + k * v ^ 2)⁻¹) ∧ ∫ v : ℝ, (1 + k * v ^ 2)⁻¹ = Real.pi / √k := by
  have h (v : ℝ) : (1 + k * v ^ 2)⁻¹ = (1 + (√k * v) ^ 2)⁻¹ := by rw [mul_pow, Real.sq_sqrt hk.le]
  have h0 := Real.sqrt_pos.2 hk
  simp only [h]
  refine ⟨integrable_inv_one_add_sq.comp_mul_left' h0.ne', ?_⟩
  rw [Measure.integral_comp_mul_left (fun v => (1 + v ^ 2)⁻¹), integral_univ_inv_one_add_sq, abs_of_pos (by positivity),
    smul_eq_mul, inv_mul_eq_div]

/-- An integral against `(1 + v²)^(-s)` of a function with polynomial growth on the scale `1/√k` -/
lemma norm_integral_le {f : ℝ → ℂ} {D : ℝ} {m : ℕ} {k s : ℝ} (hk : 0 < k) (h1 : m + 1 ≤ s) (h2 : k ≤ s)
    (hf : Continuous f) (hD : ∀ v, ‖f v‖ ≤ D * (1 + k * v ^ 2) ^ m) :
    Integrable (fun v => f v / ((1 + v ^ 2) ^ s : ℝ)) ∧
      ‖∫ v, f v / ((1 + v ^ 2) ^ s : ℝ)‖ ≤ D * (m + 1) ^ (m + 1) * (Real.pi / √k) := by
  obtain ⟨h3, h4⟩ := integral_inv_one_add_mul_sq hk
  have hD0 : 0 ≤ D := by simpa using (norm_nonneg _).trans (hD 0)
  have h5 (v : ℝ) : ‖f v / ((1 + v ^ 2) ^ s : ℝ)‖ ≤ D * (m + 1) ^ (m + 1) * (1 + k * v ^ 2)⁻¹ := by
    have h6 : (0 : ℝ) < (1 + v ^ 2) ^ s := by positivity
    have h7 : (0 : ℝ) < 1 + k * v ^ 2 := by positivity
    rw [norm_div, norm_real, Real.norm_of_nonneg h6.le, div_le_iff₀ h6, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ h7]
    calc ‖f v‖ * (1 + k * v ^ 2) ≤ D * (1 + k * v ^ 2) ^ m * (1 + k * v ^ 2) := by gcongr; exact hD v
      _ = D * (1 + k * v ^ 2) ^ (m + 1) := by ring
      _ ≤ D * ((m + 1) ^ (m + 1) * (1 + v ^ 2) ^ s) := by gcongr; exact pow_le_rpow m hk.le h1 h2 v
      _ = _ := by ring
  have h6 : Continuous fun v : ℝ => f v / ((1 + v ^ 2) ^ s : ℝ) :=
    hf.div (continuous_ofReal.comp ((by fun_prop : Continuous fun v : ℝ => 1 + v ^ 2).rpow_const
      fun v => .inl (by positivity))) fun v => by exact_mod_cast (by positivity : (0 : ℝ) < (1 + v ^ 2) ^ s).ne'
  refine ⟨(h3.const_mul _).mono' h6.aestronglyMeasurable (.of_forall h5), ?_⟩
  rw [← h4, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (h3.const_mul _) (.of_forall h5)

lemma J_ge {s : ℝ} (hs : 1 / 2 < s) : √(Real.pi / s) ≤ J s := by
  rw [← integral_gaussian, J]
  refine integral_mono (integrable_exp_neg_mul_sq (by linarith)) (integrable_J hs) fun v => ?_
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  simp only [Real.rpow_def_of_pos h0]
  refine Real.exp_le_exp.2 ?_
  nlinarith [Real.log_le_sub_one_of_pos h0]

/-- Only the even part of `f` contributes to an integral against an even weight. -/
lemma integral_even_part {f q : ℝ → ℂ} (hq : ∀ v, q (-v) = q v) (h1 : Integrable fun v => f v / q v)
    (h2 : Integrable fun v => 1 / q v) :
    ∫ v, (f v + f (-v) - 2) / q v = 2 * ((∫ v, f v / q v) - ∫ v, 1 / q v) := by
  have h3 : Integrable fun v => f (-v) / q v := by simpa [hq] using h1.comp_neg
  have h4 : ∫ v, f (-v) / q v = ∫ v, f v / q v := by simpa [hq] using integral_neg_eq_self (fun v => f v / q v) volume
  calc _ = ∫ v, (f v / q v + f (-v) / q v - 2 * (1 / q v)) := by congr 1; ext v; ring
    _ = _ := by rw [integral_sub (h1.fun_add h3) (h2.const_mul 2), integral_add h1 h3, h4, integral_const_mul]; ring

lemma ofReal_J {s : ℝ} (hs : 1 / 2 < s) : Integrable (fun v : ℝ => 1 / (((1 + v ^ 2) ^ s : ℝ) : ℂ)) ∧
    ∫ v : ℝ, 1 / (((1 + v ^ 2) ^ s : ℝ) : ℂ) = J s := by
  have h (v : ℝ) : 1 / (((1 + v ^ 2) ^ s : ℝ) : ℂ) = (((1 + v ^ 2) ^ (-s) : ℝ) : ℂ) := by
    rw [Real.rpow_neg (by positivity), ofReal_inv, one_div]
  simp only [h]
  exact ⟨(integrable_J hs).ofReal, integral_ofReal⟩

/-! ### The signal is close to its limit -/

/-- the value of the signal when `A(v, θ)` is replaced by one -/
def g (α β : ℝ) (k : ℕ) : ℝ := c α β k * J (ν α β k + 1 / 2)

lemma g_pos (hα : -1 < α) (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) : 0 < g α β k := by
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : 1 / 2 < ν α β k + 1 / 2 := by rw [ν, ρ]; linarith
  exact mul_pos (c_pos hα hβ k) ((Real.sqrt_pos.2 (div_pos Real.pi_pos (by linarith))).trans_le (J_ge h2))

lemma continuous_A (hθ : θ ∈ Ioo 0 Real.pi) : Continuous (A α β · θ) :=
  continuous_iff_continuousAt.2 fun v => (hasDerivAt_A hθ v).continuousAt

/-- **The signal is close to its limit**, uniformly in `α` and `β`. -/
lemma exists_F_bound {Q : ℕ} (hQ : 1 ≤ Q) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ C > 0, ∀ α ∈ Ioc (-1 : ℝ) Q, ∀ β ∈ Ioc (-1 : ℝ) Q, ∀ k : ℕ, 2 * Q + 2 ≤ k → ∀ θ ∈ Ioo 0 Real.pi,
      δ ≤ k * Real.sin θ → ‖F α β k θ - g α β k‖ ≤ C / (k * Real.sin θ) * g α β k := by
  refine ⟨(4 * Q + 2) ^ 2 * (2 / δ) ^ (2 * Q) * (2 * Q + 2) ^ (2 * Q + 2) * √(2 * Real.pi), by positivity, ?_⟩
  intro α hα β hβ k hk θ hθ hδk
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have hπ := Real.pi_pos
  have hk1 : (2 * Q + 2 : ℝ) ≤ k := by exact_mod_cast hk
  have hQ1 : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hk0 : (0 : ℝ) < k := by linarith
  have hα' : |α| ≤ Q := abs_le.2 ⟨by linarith [hα.1], hα.2⟩
  have hβ' : |β| ≤ Q := abs_le.2 ⟨by linarith [hβ.1], hβ.2⟩
  have hc := c_pos hα.1 hβ.1 k
  set s := ν α β k + 1 / 2 with hs
  have hs1 : (k : ℝ) ≤ s := by rw [hs, ν, ρ]; linarith [hα.1, hβ.1]
  have hs2 : s ≤ 2 * k := by rw [hs, ν, ρ]; linarith [hα.2, hβ.2]
  have hb (v : ℝ) : bd θ v ≤ 2 / δ * (1 + k * v ^ 2) := by
    have h1 : v ^ 2 / Real.sin θ ≤ k * v ^ 2 / δ := by
      rw [div_le_div_iff₀ h0 hδ]; nlinarith [mul_le_mul_of_nonneg_left hδk (sq_nonneg v)]
    have h2 : 1 ≤ 1 / δ := (one_le_div hδ).2 hδ1
    calc bd θ v ≤ 2 * (1 / δ + k * v ^ 2 / δ) := by unfold bd; gcongr
      _ = _ := by ring
  have hb0 (v : ℝ) : 0 ≤ bd θ v := by linarith [two_le_bd hθ v]
  obtain ⟨i1, -⟩ := norm_integral_le (f := (A α β · θ)) (D := (2 / δ) ^ (2 * Q)) (m := 2 * Q) hk0
    (by push_cast; linarith) hs1 (continuous_A hθ) fun v => (norm_A_le hθ v hα' hβ').trans (by
      rw [← mul_pow]; gcongr; exacts [hb0 v, hb v])
  obtain ⟨-, h1⟩ := norm_integral_le (f := fun v => A α β v θ + A α β (-v) θ - 2) (m := 2 * Q + 1)
    (D := 2 * (4 * Q + 2) ^ 2 * (2 / δ) ^ (2 * Q) / (k * Real.sin θ)) hk0 (by push_cast; linarith) hs1
    (((continuous_A hθ).add ((continuous_A hθ).comp continuous_neg)).sub continuous_const) fun v => by
      refine (norm_A_even_le hθ v hα' hβ').trans ?_
      calc _ ≤ 2 * (4 * Q + 2) ^ 2 * ((1 + k * v ^ 2) / (k * Real.sin θ)) * (2 / δ * (1 + k * v ^ 2)) ^ (2 * Q) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by positivity)) (pow_le_pow_left₀ (hb0 v) (hb v) _)
              (pow_nonneg (hb0 v) _) (by positivity)
            rw [div_le_div_iff₀ h0 (by positivity)]; nlinarith [sq_nonneg v]
        _ = _ := by rw [mul_pow, pow_succ (1 + (k : ℝ) * v ^ 2)]; ring
  obtain ⟨i2, h2⟩ := ofReal_J (s := s) (by linarith)
  rw [integral_even_part (fun v => by rw [neg_sq]) i1 i2, h2, norm_mul, Complex.norm_ofNat] at h1
  have h5 : Real.pi / √k = √(2 * Real.pi) * √(Real.pi / (2 * k)) := by
    rw [← Real.sqrt_mul (by positivity), show 2 * Real.pi * (Real.pi / (2 * k)) = Real.pi ^ 2 / k by field_simp,
      Real.sqrt_div (by positivity), Real.sqrt_sq hπ.le]
  have h6 : √(Real.pi / (2 * k)) ≤ J s :=
    (Real.sqrt_le_sqrt (by gcongr; linarith)).trans (J_ge (by linarith))
  rw [h5] at h1
  calc ‖F α β k θ - g α β k‖ = c α β k * ‖(∫ v, A α β v θ / ((1 + v ^ 2) ^ s : ℝ)) - J s‖ := by
        rw [F, g, ← hs, ofReal_mul, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hc.le]
    _ ≤ c α β k * ((4 * Q + 2) ^ 2 * (2 / δ) ^ (2 * Q) / (k * Real.sin θ) * (2 * Q + 2) ^ (2 * Q + 2) *
        (√(2 * Real.pi) * √(Real.pi / (2 * k)))) := by
        gcongr
        refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) two_pos
        push_cast; ring
    _ ≤ c α β k * ((4 * Q + 2) ^ 2 * (2 / δ) ^ (2 * Q) / (k * Real.sin θ) * (2 * Q + 2) ^ (2 * Q + 2) *
        (√(2 * Real.pi) * J s)) := by gcongr
    _ = _ := by rw [g, ← hs]; ring

end Jacobi
