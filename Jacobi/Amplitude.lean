import Jacobi.FBound

open Set MeasureTheory Filter Topology Complex

noncomputable section

namespace Jacobi

variable {α β θ : ℝ}

/-! ### The normalization of the signal -/

/-- The derivative of the phase of the signal `F_k`, where its real part is positive. -/
lemma hasDerivAt_arg_F (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) {k : ℕ} (hk : 1 ≤ k)
    (hF : 0 < (F α β k θ).re) :
    HasDerivAt (fun θ => (log (F α β k θ)).im) (ν α β k / ‖F α β k θ‖ ^ 2 - ν α β k) θ := by
  obtain ⟨U', h1, h2⟩ := exists_deriv_U hα hβ hθ hk
  have h0 : F α β k θ ≠ 0 := fun h => by simp [h] at hF
  let e : ℝ → ℂ := fun θ => exp ((χ α - ν α β k * θ : ℝ) * I)
  have he (t : ℝ) : F α β k t = e t * U α β k t := by
    simp only [e, U]
    rw [← mul_assoc, ← exp_add, ← add_mul, ← ofReal_add, sub_add_sub_cancel, sub_self, ofReal_zero, zero_mul, exp_zero, one_mul]
  have h3 : HasDerivAt e (e θ * -(ν α β k * I)) θ := by
    have := (((hasDerivAt_id θ).const_mul (ν α β k)).const_sub (χ α)).ofReal_comp.mul_const I
    exact (this.congr_deriv (by push_cast; ring) : HasDerivAt _ (-(ν α β k * I : ℂ)) θ).cexp
  have h4 : HasDerivAt (F α β k) (e θ * -(ν α β k * I) * U α β k θ + e θ * U') θ := by
    rw [show F α β k = fun t => e t * U α β k t from funext he]; exact h3.fun_mul h1
  refine (imCLM.hasFDerivAt.comp_hasDerivAt θ (h4.clog_real (.inl hF))).congr_deriv ?_
  have h5 : U α β k θ ≠ 0 := U_ne_zero hα hβ hθ hk
  have h6 : e θ ≠ 0 := exp_ne_zero _
  have h7 : ‖F α β k θ‖ = ‖U α β k θ‖ := by
    rw [U, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h8 : (e θ * -(ν α β k * I) * U α β k θ + e θ * U') / F α β k θ = U' / U α β k θ - ν α β k * I := by
    rw [he]; field_simp; ring
  have h9 : (U' / U α β k θ).im = ν α β k / ‖F α β k θ‖ ^ 2 := by
    rw [h7, ← normSq_eq_norm_sq, ← h2, div_im, ← sub_div]
    congr 1; simp; ring
  rw [imCLM_apply, h8, sub_im, h9, im_ofReal_mul, I_im, mul_one]

lemma abs_sub_one_le_of {f g ε η : ℝ} (hf : 0 < f) (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2) (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 2) (h1 : |f - g| ≤ ε * g) (h2 : |1 / f ^ 2 - 1| ≤ η) : |g - 1| ≤ η + 3 * ε := by
  rw [abs_le] at h1 h2 ⊢
  have h3 : 1 ≤ (1 + η) * f ^ 2 := (div_le_iff₀ (by positivity)).1 (by linarith)
  have h4 : (1 - η) * f ^ 2 ≤ 1 := (le_div_iff₀ (by positivity)).1 (by linarith)
  have h5 : f ≤ 1 + η := by
    by_contra! h
    have : (1 + η) ^ 2 < f ^ 2 := by gcongr
    nlinarith [mul_nonneg hη (sub_nonneg.2 hη'), mul_nonneg (mul_nonneg hη hη) (sub_nonneg.2 hη')]
  have h6 : 1 - η ≤ f := by
    by_contra! h
    have : f ^ 2 < (1 - η) ^ 2 := by gcongr
    nlinarith [mul_nonneg hη (sub_nonneg.2 hη'), mul_nonneg (mul_nonneg hη hη) (sub_nonneg.2 hη')]
  constructor
  · by_contra! h
    nlinarith [mul_nonneg hε (sub_nonneg.2 hη'), mul_nonneg hε hη]
  · by_contra! h
    nlinarith [mul_nonneg hε (sub_nonneg.2 hη'), mul_nonneg hε (sub_nonneg.2 hε')]

/-- The normalization `g_k` tends to one. -/
lemma exists_g_bound (hα : -1 < α) (hβ : -1 < β) : ∃ C > 0, ∃ K : ℕ, ∀ k ≥ K, 1 ≤ k ∧ |g α β k - 1| ≤ C / k := by
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max 1 (max α β))
  simp only [max_le_iff] at hQ
  obtain ⟨C, hC, hF⟩ := exists_F_bound (Q := Q) (by exact_mod_cast hQ.1) one_pos le_rfl
  obtain ⟨K, hK⟩ := exists_nat_ge (max (8 + 4 * C) (2 * Q + 2))
  simp only [max_le_iff] at hK
  refine ⟨4 + 6 * C, by positivity, K, fun k hk => ?_⟩
  have hπ := Real.pi_pos
  have hkK : (K : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (by linarith : (1 : ℝ) ≤ k)
  have hg := g_pos hα hβ hk1
  have hν : k / 2 ≤ ν α β k := by rw [ν, ρ]; linarith
  refine ⟨hk1, ?_⟩
  have h1 (t : ℝ) (ht : t ∈ Icc (Real.pi / 4) (3 * Real.pi / 4)) :
      t ∈ Ioo 0 Real.pi ∧ ‖F α β k t - g α β k‖ ≤ 2 * C / k * g α β k := by
    have ht' : t ∈ Ioo 0 Real.pi := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h2 : 1 / 2 ≤ Real.sin t := by
      have := Real.one_sub_sq_div_two_le_cos (x := t - Real.pi / 2)
      rw [Real.cos_sub_pi_div_two] at this
      have : |t - Real.pi / 2| ≤ 1 := abs_le.2 ⟨by linarith [ht.1, Real.pi_lt_four], by linarith [ht.2, Real.pi_lt_four]⟩
      nlinarith [sq_abs (t - Real.pi / 2), abs_nonneg (t - Real.pi / 2)]
    refine ⟨ht', (hF α ⟨hα, hQ.2.1⟩ β ⟨hβ, hQ.2.2⟩ k (by exact_mod_cast hK.2.trans hkK) t ht' (by nlinarith)).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ hg.le
    rw [div_le_div_iff₀ (by positivity) hk0]; nlinarith [mul_pos hC hk0]
  have hε : 2 * C / k ≤ 1 / 2 := by rw [div_le_div_iff₀ hk0 two_pos]; linarith
  have hre (t : ℝ) (ht : t ∈ Icc (Real.pi / 4) (3 * Real.pi / 4)) : 0 < (F α β k t).re := by
    have h2 := (abs_re_le_norm _).trans (h1 t ht).2
    rw [sub_re, ofReal_re] at h2
    nlinarith [abs_le.1 h2]
  have hd (t : ℝ) (ht : t ∈ Icc (Real.pi / 4) (3 * Real.pi / 4)) := hasDerivAt_arg_F hα hβ (h1 t ht).1 hk1 (hre t ht)
  obtain ⟨t, ht, h2⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith : Real.pi / 4 < 3 * Real.pi / 4)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt) (fun t ht => hd t (Ioo_subset_Icc_self ht))
  have h3 : |(log (F α β k (3 * Real.pi / 4))).im - (log (F α β k (Real.pi / 4))).im| ≤ Real.pi := by
    have h4 (t) (ht) := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl (hre t ht)))
    rw [log_im, log_im, abs_le]
    constructor <;> linarith [h4 (Real.pi / 4) ⟨le_rfl, by linarith⟩, h4 (3 * Real.pi / 4) ⟨by linarith, le_rfl⟩]
  have ht' := Ioo_subset_Icc_self ht
  have h4 : 0 < ‖F α β k t‖ := norm_pos_iff.2 fun h => by simpa [h] using hre t ht'
  have hk4 : 4 / (k : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hk0 two_pos]; linarith
  have h5 : |1 / ‖F α β k t‖ ^ 2 - 1| ≤ 4 / (k : ℝ) := by
    have h6 : |ν α β k * (1 / ‖F α β k t‖ ^ 2 - 1)| ≤ 2 := by
      rw [mul_sub, mul_one_div, mul_one, h2, abs_div, abs_of_pos (by linarith : 0 < 3 * Real.pi / 4 - Real.pi / 4),
        div_le_iff₀ (by linarith)]
      linarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < ν α β k)] at h6
    rw [le_div_iff₀ hk0]
    nlinarith [abs_nonneg (1 / ‖F α β k t‖ ^ 2 - 1)]
  have h6 : |‖F α β k t‖ - g α β k| ≤ 2 * C / k * g α β k := by
    refine le_trans ?_ (h1 t ht').2
    simpa [abs_of_pos hg] using abs_norm_sub_norm_le (F α β k t) (g α β k)
  refine (abs_sub_one_le_of h4 (by positivity) hε (by positivity) hk4 h6 h5).trans (le_of_eq ?_)
  field_simp; ring

/-- **The signal is close to one.** -/
lemma exists_F_sub_one (hα : -1 < α) (hβ : -1 < β) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∃ K : ℕ, ∀ k ≥ K, 1 ≤ k ∧ ∀ θ ∈ Ioo 0 Real.pi, δ ≤ k * Real.sin θ →
      ‖F α β k θ - 1‖ ≤ C / (k * Real.sin θ) := by
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max 1 (max α β))
  simp only [max_le_iff] at hQ
  obtain ⟨C, hC, hF⟩ := exists_F_bound (Q := Q) (by exact_mod_cast hQ.1) (lt_min hδ one_pos) (min_le_right _ _)
  obtain ⟨C', hC', K, hK⟩ := exists_g_bound hα hβ
  refine ⟨C * (1 + C') + C', by positivity, max K (2 * Q + 2), fun k hk => ?_⟩
  obtain ⟨hk1, hg⟩ := hK k ((le_max_left _ _).trans hk)
  refine ⟨hk1, fun θ hθ hδθ => ?_⟩
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have h1 := Real.sin_le_one θ
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have h2 := hF α ⟨hα, hQ.2.1⟩ β ⟨hβ, hQ.2.2⟩ k ((le_max_right _ _).trans hk) θ hθ ((min_le_left _ _).trans hδθ)
  have h3 : g α β k ≤ 1 + C' := by
    have : C' / k ≤ C' := div_le_self hC'.le hk0
    linarith [(abs_le.1 hg).2]
  have h4 : C' / k ≤ C' / (k * Real.sin θ) := by
    gcongr; exact mul_le_of_le_one_right (by linarith) h1
  calc ‖F α β k θ - 1‖ ≤ ‖F α β k θ - g α β k‖ + ‖((g α β k - 1 : ℝ) : ℂ)‖ := by
        refine le_trans (le_of_eq ?_) (norm_add_le _ _); push_cast; ring_nf
    _ ≤ C / (k * Real.sin θ) * (1 + C') + C' / (k * Real.sin θ) := by
        rw [norm_real, Real.norm_eq_abs]
        exact add_le_add (h2.trans (by gcongr)) (hg.trans h4)
    _ = _ := by ring

end Jacobi
