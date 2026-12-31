import Jacobi.Amplitude
import Jacobi.Degree

open Set MeasureTheory Filter Topology Complex Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The branch of `arg F_N` away from the ends -/

/-- Away from the ends, the branch of `arg F_N` is small. -/
lemma exists_argF_bound (hα : -1 < α) (hβ : -1 < β) :
    ∃ C ≥ 1, ∀ N : ℕ, ∀ θ ∈ Ioo 0 Real.pi, C ≤ N * Real.sin θ →
      |argF N (α, β, θ)| < Real.pi / 2 ∧ |argF N (α, β, θ)| ≤ C / (N * Real.sin θ) ∧
      ‖F α β N θ - 1‖ ≤ C / (N * Real.sin θ) := by
  obtain ⟨Q, hQ⟩ := exists_nat_ge (max 1 (max α β))
  simp only [max_le_iff] at hQ
  obtain ⟨C₁, hC₁, hF₁⟩ := exists_F_bound (Q := Q) (by exact_mod_cast hQ.1) one_pos le_rfl
  obtain ⟨C₂, hC₂, K, hF₂⟩ := exists_F_sub_one hα hβ one_pos
  refine ⟨1 + 2 * C₁ + 4 * C₂ + K + (2 * Q + 2), by linarith [K.cast_nonneg (α := ℝ)], fun N θ hθ h => ?_⟩
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have hπ := Real.pi_pos
  have hK := K.cast_nonneg (α := ℝ)
  have h1 : (N * Real.sin θ : ℝ) ≤ N := mul_le_of_le_one_right N.cast_nonneg (Real.sin_le_one θ)
  have hN : 1 ≤ N := by exact_mod_cast (by linarith : (1 : ℝ) ≤ N)
  have hpos : 0 < N * Real.sin θ := by linarith
  -- the segment from `(-1/2, -1/2)` to `(α, β)`
  let q : ℝ → ℝ × ℝ := fun s => (-1 / 2 + s * (α - -1 / 2), -1 / 2 + s * (β - -1 / 2))
  have hq (s) (hs : s ∈ Icc (0 : ℝ) 1) : (q s).1 ∈ Ioc (-1 : ℝ) Q ∧ (q s).2 ∈ Ioc (-1 : ℝ) Q :=
    ⟨(convex_Ioc (-1 : ℝ) Q).add_smul_sub_mem (x := -1 / 2) ⟨by norm_num, by linarith⟩ ⟨hα, hQ.2.1⟩ hs,
      (convex_Ioc (-1 : ℝ) Q).add_smul_sub_mem (x := -1 / 2) ⟨by norm_num, by linarith⟩ ⟨hβ, hQ.2.2⟩ hs⟩
  have h2 : |argF N (α, β, θ)| < Real.pi / 2 := by
    have h3 := abs_lt_of_cos_pos (f := fun s => argF N ((q s).1, (q s).2, θ)) isPreconnected_Icc
      ((isArgF_argF hN).continuousOn.comp (f := fun u => ((q u).1, (q u).2, θ)) (by fun_prop)
        fun u hu => ⟨(hq u hu).1.1, (hq u hu).2.1, hθ⟩) (fun s hs => ?_) (left_mem_Icc.2 zero_le_one) ?_
        (right_mem_Icc.2 zero_le_one)
    · have h5 : q 1 = (α, β) := Prod.ext (by simp only [q]; ring) (by simp only [q]; ring)
      simpa only [h5] using h3
    · have h4 := hF₁ _ (hq s hs).1 _ (hq s hs).2 N (by exact_mod_cast (by linarith : (2 * Q + 2 : ℝ) ≤ N)) θ hθ (by linarith)
      have h5 := g_pos (hq s hs).1.1 (hq s hs).2.1 hN
      have h6 : C₁ / (N * Real.sin θ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hpos two_pos]; linarith
      have h7 := (isArgF_argF hN).eq ((q s).1, (q s).2, θ) ⟨(hq s hs).1.1, (hq s hs).2.1, hθ⟩
      have h8 := congrArg re h7
      rw [re_ofReal_mul, exp_ofReal_mul_I_re] at h8
      simp only at h8
      have h9 := (abs_re_le_norm _).trans h4
      rw [sub_re, ofReal_re] at h9
      have h10 : 0 < (F (q s).1 (q s).2 N θ).re := by nlinarith [abs_le.1 h9]
      rw [h8] at h10
      exact (pos_iff_pos_of_mul_pos h10).1 (by
        by_contra! h11
        exact absurd h10 (by rw [le_antisymm h11 (norm_nonneg _)]; simp))
    · have h5 : q 0 = (-1 / 2, -1 / 2) := Prod.ext (by simp [q]) (by simp [q])
      simp only [h5, (isArgF_argF hN).zero θ hθ, abs_zero]; positivity
  have h3 := (hF₂ N (by exact_mod_cast (by linarith : (K : ℝ) ≤ N))).2 θ hθ (by linarith)
  have h4 : ‖F α β N θ - 1‖ ≤ 1 / 2 := h3.trans (by rw [div_le_div_iff₀ hpos two_pos]; linarith)
  refine ⟨h2, ?_, h3.trans (by gcongr; linarith)⟩
  have h5 := congrArg im ((isArgF_argF hN).eq (α, β, θ) ⟨hα, hβ, hθ⟩)
  rw [im_ofReal_mul, exp_ofReal_mul_I_im] at h5
  simp only at h5
  have h6 : |(F α β N θ).im| ≤ C₂ / (N * Real.sin θ) := by
    refine le_trans ?_ h3; simpa using abs_im_le_norm (F α β N θ - 1)
  have h7 : 1 / 2 ≤ ‖F α β N θ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (F α β N θ)
    rw [norm_one, norm_sub_rev] at this; linarith
  have h8 := Real.mul_abs_le_abs_sin h2.le
  rw [h5, abs_mul, abs_norm] at h6
  have h9 : |argF N (α, β, θ)| ≤ 4 * (C₂ / (N * Real.sin θ)) := by
    have h10 : |Real.sin (argF N (α, β, θ))| ≤ 2 * (C₂ / (N * Real.sin θ)) := by nlinarith [abs_nonneg (Real.sin (argF N (α, β, θ)))]
    have h11 : 1 / 2 * |argF N (α, β, θ)| ≤ 2 / Real.pi * |argF N (α, β, θ)| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      rw [div_le_div_iff₀ two_pos hπ]; linarith [Real.pi_le_four]
    linarith
  calc _ ≤ 4 * C₂ / (N * Real.sin θ) := h9.trans_eq (by ring)
    _ ≤ _ := by gcongr; linarith

/-! ### The polynomial near the end `x = 1` -/

/-- `μ_k = P_k'(1) / P_k(1)` -/
def μ (α β : ℝ) (k : ℕ) : ℝ := k * (k + α + β + 1) / (2 * (α + 1))

lemma μ_nonneg (hα : -1 < α) (hβ : -1 < β) (k : ℕ) : 0 ≤ μ α β k := by
  rcases k.eq_zero_or_pos with rfl | hk
  · simp [μ]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 0 < α + 1 := by linarith
    exact div_nonneg (mul_nonneg k.cast_nonneg (by linarith)) (by linarith)

/-- Near `x = 1`, the polynomial is close to its value at `x = 1`. -/
lemma abs_eval_P_sub_le (k : ℕ) : ∀ {α β : ℝ}, -1 < α → -1 < β → ∀ {u : ℝ}, 0 ≤ u →
    |(P k α β).eval (1 - u) - (P k α β).eval 1| ≤ (P k α β).eval 1 * (Real.exp (μ α β k * u) - 1) := by
  induction k with
  | zero => intros; simp [P, μ]
  | succ k ih =>
    intro α β hα hβ u hu
    have hα' : -1 < α + 1 := by linarith
    have hβ' : -1 < β + 1 := by linarith
    have hα0 : 0 < α + 1 := by linarith
    have hP := eval_one_P_pos k hα' (β + 1)
    have hk := k.cast_nonneg (α := ℝ)
    have h1 (t : ℝ) : HasDerivAt (fun t => (P (k + 1) α β).eval (1 - t) - (P (k + 1) α β).eval 1)
        (-((k + α + β + 2) / 2 * (P k (α + 1) (β + 1)).eval (1 - t))) t := by
      have h2 := ((P (k + 1) α β).hasDerivAt (1 - t)).comp t ((hasDerivAt_id t).const_sub 1)
      rw [derivative_P, eval_C_mul] at h2
      exact (h2.sub_const _).congr_deriv (by ring)
    have h3 (t : ℝ) : HasDerivAt (fun t => (P (k + 1) α β).eval 1 * (Real.exp (μ α β (k + 1) * t) - 1))
        ((k + α + β + 2) / 2 * ((P k (α + 1) (β + 1)).eval 1 * Real.exp (μ α β (k + 1) * t))) t := by
      have h2 := (((hasDerivAt_id t).const_mul (μ α β (k + 1))).exp.sub_const 1).const_mul ((P (k + 1) α β).eval 1)
      refine h2.congr_deriv ?_
      rw [eval_one_P_succ, μ]; push_cast; field_simp; simp only [id]; ring_nf
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := 0) (b := u)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt) (fun t _ => (h1 t).hasDerivWithinAt) (by simp) h3
      (fun t ht => ?_) ⟨hu, le_rfl⟩
    have h4 : μ (α + 1) (β + 1) k ≤ μ α β (k + 1) := by
      rw [μ, μ]; push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h5 : k * (k + (α + 1) + (β + 1) + 1) ≤ (k + 1) * (k + 1 + α + β + 1) := by nlinarith
      have h6 : 0 ≤ (k + 1) * (k + 1 + α + β + 1) := mul_nonneg (by positivity) (by linarith)
      nlinarith
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (by linarith : 0 ≤ (k + α + β + 2) / 2)]
    have h7 := ih hα' hβ' ht.1
    have h8 : |(P k (α + 1) (β + 1)).eval (1 - t)| ≤ (P k (α + 1) (β + 1)).eval 1 * Real.exp (μ (α + 1) (β + 1) k * t) := by
      have := abs_sub_abs_le_abs_sub ((P k (α + 1) (β + 1)).eval (1 - t)) ((P k (α + 1) (β + 1)).eval 1)
      rw [abs_of_pos hP] at this; linarith
    refine mul_le_mul_of_nonneg_left (h8.trans ?_) (by linarith)
    gcongr
    exact ht.1

/-- The nodes keep a distance of order `1/N` from the end `θ = 0`. -/
lemma one_le_μ_mul (hα : -1 < α) (hβ : -1 < β) {θ : ℝ} (h : (P N α β).eval (Real.cos θ) = 0) :
    1 ≤ μ α β N * θ ^ 2 := by
  have h1 := abs_eval_P_sub_le N hα hβ (u := 1 - Real.cos θ) (by linarith [Real.cos_le_one θ])
  have h2 := eval_one_P_pos N hα β
  rw [sub_sub_cancel, h, zero_sub, abs_neg, abs_of_pos h2, le_mul_iff_one_le_right h2] at h1
  have h3 : 1 / 2 ≤ μ α β N * (1 - Real.cos θ) := by
    by_contra! h4
    have h5 := Real.exp_lt_exp.2 h4
    have h6 : Real.exp (1 / 2) ^ 2 < 2 ^ 2 := by
      rw [← Real.exp_natCast_mul]; norm_num; linarith [Real.exp_one_lt_d9]
    linarith [lt_of_pow_lt_pow_left₀ 2 two_pos.le h6]
  have h4 := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := θ)) (μ_nonneg hα hβ N)
  linarith

/-- The nodes keep a distance of order `1/N` from both ends. -/
lemma exists_node_ge (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∀ N : ℕ, ∀ j : Fin N, c ≤ N * θ α β N j ∧ c ≤ N * (Real.pi - θ α β N j) := by
  have key {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : ∃ c > 0, ∀ N : ℕ, 1 ≤ N → ∀ t : ℝ, 0 < t →
      (P N α β).eval (Real.cos t) = 0 → c ≤ N * t := by
    refine ⟨√(2 * (α + 1) / (1 + |α + β + 1|)), Real.sqrt_pos.2 (div_pos (by linarith) (by positivity)),
      fun N hN t ht h => Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩⟩
    have h1 := one_le_μ_mul hα hβ h
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have hα0 : 0 < α + 1 := by linarith
    rw [μ, div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul] at h1
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans ?_
    calc N * (N + α + β + 1) * t ^ 2 ≤ N * (N * (1 + |α + β + 1|)) * t ^ 2 := by
          gcongr; nlinarith [le_abs_self (α + β + 1), abs_nonneg (α + β + 1)]
      _ = _ := by ring
  obtain ⟨c₁, hc₁, h₁⟩ := key hα hβ
  obtain ⟨c₂, hc₂, h₂⟩ := key hβ hα
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun N j => ?_⟩
  have hj := θ_mem hα hβ j
  have h0 := eval_P_node hα hβ j
  refine ⟨(min_le_left _ _).trans (h₁ N j.pos _ hj.1 h0), (min_le_right _ _).trans (h₂ N j.pos _ (by linarith [hj.2]) ?_)⟩
  have h3 := congrArg (eval (-Real.cos (θ α β N j))) (P_comp_neg N α β)
  rw [eval_comp, eval_neg, eval_X, neg_neg, h0, eval_C_mul, eq_comm, mul_eq_zero, or_iff_right (by positivity)] at h3
  rw [Real.cos_pi_sub, h3]

end Jacobi
