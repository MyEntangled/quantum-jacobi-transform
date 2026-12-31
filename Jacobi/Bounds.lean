import Jacobi.Branch

open Set MeasureTheory Filter Topology Complex

noncomputable section

namespace Jacobi

variable {α β θ : ℝ}

/-! ### The factors of `A(v, θ)` -/

lemma norm_r_sq_ge (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) :
    2 * Real.sin θ ≤ ‖r θ v‖ ^ 2 ∧ v ^ 2 ≤ ‖r θ v‖ ^ 2 := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h : (‖r θ v‖ ^ 2) ^ 2 = 4 * Real.sin θ ^ 2 * (1 + v ^ 2) + (v ^ 2) ^ 2 := by
    rw [← norm_pow, r_sq, radicand_eq, ← normSq_eq_norm_sq, normSq_add_mul_I]
    linear_combination 4 * Real.sin θ ^ 2 * Real.sin_sq_add_cos_sq θ
  constructor <;> refine abs_le_of_sq_le_sq' ?_ (sq_nonneg _) |>.2 <;> rw [h] <;>
    nlinarith [sq_nonneg v, sq_nonneg (Real.sin θ), mul_nonneg (sq_nonneg (Real.sin θ)) (sq_nonneg v)]

lemma norm_r_sq_le (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ‖r θ v‖ ^ 2 ≤ 2 * Real.sin θ + v ^ 2 := by
  rw [← norm_pow, r_sq, ← norm_one_sub_z_sq hθ]
  refine (norm_add_le _ _).trans ?_
  rw [norm_pow, norm_real, Real.norm_eq_abs, sq_abs]

lemma sq_eq_one_of {s : ℝ} (hs : s = 1 ∨ s = -1) : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num

/-- `1 - s z` keeps away from zero -/
lemma norm_one_sub_mul_z_ge {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) :
    Real.sin θ ≤ ‖1 - s * z θ‖ := by
  have h := abs_im_le_norm (1 - s * z θ)
  have hs' := Real.sin_pos_of_mem_Ioo hθ
  rcases hs with rfl | rfl <;> simpa [z_eq, -ofReal_cos, -ofReal_sin, abs_of_pos hs'] using h

lemma one_sub_mul_z_ne {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) : 1 - s * z θ ≠ 0 :=
  norm_pos_iff.1 ((Real.sin_pos_of_mem_Ioo hθ).trans_le (norm_one_sub_mul_z_ge hs hθ))

lemma B_zero {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) : B s θ 0 = 1 := by
  simp [B, τ_zero, one_sub_mul_z_ne hs hθ]

lemma B_mem_slitPlane {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : B s θ v ∈ slitPlane := by
  have h1 := τ_im_pos hθ v
  have h2 : 0 < (z θ).im := τ_zero θ ▸ τ_im_pos hθ 0
  have h3 : (0 : ℝ) < √(1 + v ^ 2) := by positivity
  have h4 : (1 - s * τ θ v) / (1 - s * z θ) * (1 - s * z θ) = 1 - s * τ θ v :=
    div_mul_cancel₀ _ (one_sub_mul_z_ne hs hθ)
  rw [B, mem_slitPlane_iff, re_ofReal_mul, im_ofReal_mul]
  generalize (1 - s * τ θ v) / (1 - s * z θ) = q at h4 ⊢
  by_contra! h
  have h5 : q.im = 0 := (mul_eq_zero.1 h.2).resolve_left h3.ne'
  have h6 : q.re ≤ 0 := by by_contra! h7; exact (mul_pos h3 h7).not_ge h.1
  have h7 := congrArg im h4
  rcases hs with rfl | rfl <;> simp [h5] at h7 <;> nlinarith

/-- `B(v) B(-v) = 1` -/
lemma B_mul_B_neg {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : B s θ v * B s θ (-v) = 1 := by
  have h1 := τ_mul_τ_neg (sq_eq_one_of hs) θ v
  have h2 := one_sub_mul_z_ne hs hθ
  have h3 : ((√(1 + v ^ 2) : ℝ) : ℂ) ^ 2 = 1 + v ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  rw [B, B, neg_sq]
  field_simp
  rw [h3, mul_assoc]; exact h1

/-- the majorant `2 (1 + v² / sin θ)` -/
def bd (θ v : ℝ) : ℝ := 2 * (1 + v ^ 2 / Real.sin θ)

lemma two_le_bd (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : 2 ≤ bd θ v := by
  have := Real.sin_pos_of_mem_Ioo hθ
  have : 0 ≤ v ^ 2 / Real.sin θ := by positivity
  rw [bd]; linarith

lemma norm_B_le {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ‖B s θ v‖ ≤ bd θ v := by
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have h1 := norm_one_sub_mul_z_ge hs hθ
  have h2 := one_sub_mul_z_ne hs hθ
  have h3 : (1 : ℝ) ≤ √(1 + v ^ 2) := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg v])
  have h4 : ((√(1 + v ^ 2) : ℝ) : ℂ) ^ 2 = 1 + v ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity)]; push_cast; ring
  have h5 : √(1 + v ^ 2) * B s θ v = 1 + v * (v - s * r θ v) / (1 - s * z θ) := by
    rw [B]; field_simp
    linear_combination (1 - s * τ θ v) * h4 - s * one_add_mul_τ θ v
  have h6 : ‖(v : ℂ) * (v - s * r θ v)‖ ≤ 2 * v ^ 2 + Real.sin θ := by
    have h7 : ‖(v : ℂ) - s * r θ v‖ ≤ |v| + ‖r θ v‖ := by
      refine (norm_sub_le _ _).trans (le_of_eq ?_)
      rw [norm_mul, norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs s,
        sq_eq_one_of hs, Real.sqrt_one, one_mul]
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    nlinarith [norm_r_sq_le hθ v, abs_nonneg v, sq_abs v, sq_nonneg (|v| - ‖r θ v‖)]
  calc ‖B s θ v‖ ≤ √(1 + v ^ 2) * ‖B s θ v‖ := le_mul_of_one_le_left (norm_nonneg _) h3
    _ = ‖1 + v * (v - s * r θ v) / (1 - s * z θ)‖ := by
      rw [← h5, norm_mul, norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ 1 + (2 * v ^ 2 + Real.sin θ) / Real.sin θ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_one, norm_div]; gcongr
    _ = bd θ v := by rw [bd]; field_simp; ring

lemma norm_B_cpow_le {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) {a : ℝ} {Q : ℕ} (ha : |a| ≤ Q) :
    ‖B s θ v ^ (a : ℂ)‖ ≤ bd θ v ^ Q := by
  have h1 := two_le_bd hθ v
  have h2 : 0 < ‖B s θ v‖ := norm_pos_iff.2 (slitPlane_ne_zero (B_mem_slitPlane hs hθ v))
  have h3 : ‖B s θ v‖ * ‖B s θ (-v)‖ = 1 := by rw [← norm_mul, B_mul_B_neg hs hθ, norm_one]
  have h4 := norm_B_le hs hθ v
  have h5 : ‖B s θ (-v)‖ ≤ bd θ v := by simpa [bd] using norm_B_le hs hθ (-v)
  have h6 : |Real.log ‖B s θ v‖| ≤ Real.log (bd θ v) := abs_le.2
    ⟨by rw [neg_le, ← Real.log_inv, ← eq_inv_of_mul_eq_one_right h3]; exact Real.log_le_log (by
          by_contra! h; nlinarith [norm_nonneg (B s θ (-v))]) h5, Real.log_le_log h2 h4⟩
  rw [norm_cpow_real, ← Real.rpow_natCast, Real.rpow_def_of_pos h2, Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
  calc Real.log ‖B s θ v‖ * a ≤ |Real.log ‖B s θ v‖| * |a| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ _ := by gcongr; exact (abs_nonneg _).trans h6

lemma norm_A_le (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) {Q : ℕ} (hα : |α| ≤ Q) (hβ : |β| ≤ Q) :
    ‖A α β v θ‖ ≤ bd θ v ^ (2 * Q) := by
  have h1 := two_le_bd hθ v
  have h2 : ‖r θ 0 / r θ v‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.2 (r_ne_zero hθ v))]
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    linarith [norm_r_sq_le hθ 0, norm_r_sq_ge hθ v]
  calc ‖A α β v θ‖ ≤ bd θ v ^ Q * bd θ v ^ Q * 1 := by
        rw [A, norm_mul, norm_mul]
        gcongr
        exacts [norm_B_cpow_le (.inl rfl) hθ v hα, norm_B_cpow_le (.inr rfl) hθ v hβ]
    _ = _ := by ring

lemma A_zero (hθ : θ ∈ Ioo 0 Real.pi) : A α β 0 θ = 1 := by
  rw [A, B_zero (.inl rfl) hθ, B_zero (.inr rfl) hθ, one_cpow, one_cpow, div_self (r_ne_zero hθ 0)]; norm_num

/-! ### The derivatives of `A(v, θ)` -/

lemma hasDerivAt_B {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) :
    HasDerivAt (B s θ) (B s θ v * (-(s + z θ / (1 + v ^ 2)) / r θ v)) v := by
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have h0' := one_add_sq_ne v
  have h2 := one_sub_mul_z_ne hs hθ
  have h3 := r_ne_zero hθ v
  have h4 : ((√(1 + v ^ 2) : ℝ) : ℂ) ^ 2 = 1 + v ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt h0.le]; push_cast; ring
  have h5 : ((√(1 + v ^ 2) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 h0).ne'
  have h6 : HasDerivAt (fun v : ℝ => √(1 + v ^ 2)) (v / √(1 + v ^ 2)) v := by
    refine (((hasDerivAt_id v).fun_pow 2).const_add 1 |>.sqrt h0.ne').congr_deriv ?_
    simp; ring
  have h7 : (s : ℂ) ^ 2 = 1 := by exact_mod_cast sq_eq_one_of hs
  refine (h6.ofReal_comp.fun_mul (((hasDerivAt_τ hθ v).const_mul (s : ℂ)).const_sub 1 |>.div_const (1 - s * z θ))).congr_deriv ?_
  rw [B, τ', ofReal_div]
  field_simp
  have h8 := one_add_mul_τ θ v
  rw [h4]
  linear_combination ((1 - s * τ θ v) * (1 + v ^ 2)) * (-h8) - (1 + (v : ℂ) ^ 2) ^ 2 * τ θ v * h7

/-- the logarithmic derivative of `A(v, θ)` in `v` -/
def Λ (α β θ v : ℝ) : ℂ := (β - α - (α + β) * (z θ / (1 + v ^ 2))) / r θ v - v / r θ v ^ 2

lemma hasDerivAt_B_cpow {s : ℝ} (hs : s = 1 ∨ s = -1) (hθ : θ ∈ Ioo 0 Real.pi) (v a : ℝ) :
    HasDerivAt (fun v => B s θ v ^ (a : ℂ)) (B s θ v ^ (a : ℂ) * (a * (-(s + z θ / (1 + v ^ 2)) / r θ v))) v := by
  have h1 := slitPlane_ne_zero (B_mem_slitPlane hs hθ v)
  refine ((hasStrictDerivAt_cpow_const (B_mem_slitPlane hs hθ v)).hasDerivAt.comp v (hasDerivAt_B hs hθ v)).congr_deriv ?_
  rw [cpow_sub _ _ h1, cpow_one]
  field_simp

lemma hasDerivAt_A (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) :
    HasDerivAt (A α β · θ) (Λ α β θ v * A α β v θ) v := by
  have h3 := r_ne_zero hθ v
  refine (((hasDerivAt_B_cpow (.inl rfl) hθ v α).fun_mul (hasDerivAt_B_cpow (.inr rfl) hθ v β)).fun_mul
    ((hasDerivAt_const v (r θ 0)).fun_div (hasDerivAt_r hθ v) h3)).congr_deriv ?_
  rw [A, Λ]
  generalize B 1 θ v ^ (α : ℂ) = b₁
  generalize B (-1) θ v ^ (β : ℂ) = b₂
  generalize z θ / (1 + v ^ 2) = q
  push_cast
  field_simp
  ring

/-- the derivative of `Λ` -/
def Λ' (α β θ v : ℝ) : ℂ := (α + β) * (2 * v * z θ / (1 + v ^ 2) ^ 2) / r θ v -
  (β - α - (α + β) * (z θ / (1 + v ^ 2))) * v / r θ v ^ 3 - 1 / r θ v ^ 2 + 2 * v ^ 2 / r θ v ^ 4

lemma hasDerivAt_Λ (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : HasDerivAt (Λ α β θ) (Λ' α β θ v) v := by
  have h3 := r_ne_zero hθ v
  have h4 := one_add_sq_ne v
  have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
  have h2 : HasDerivAt (fun v : ℝ => (1 + (v : ℂ) ^ 2 : ℂ)) (2 * v : ℂ) v := by
    simpa using ((hasDerivAt_id (v : ℂ)).pow 2).comp_ofReal.const_add 1
  have h5 := hasDerivAt_r hθ v
  refine ((((((hasDerivAt_const v (z θ)).fun_div h2 h4).const_mul ((α : ℂ) + β)).const_sub ((β : ℂ) - α)).fun_div h5 h3).fun_sub
    (h1.fun_div (h5.fun_pow 2) (pow_ne_zero 2 h3))).congr_deriv ?_
  rw [Λ']
  field_simp
  ring

lemma norm_Λ_le (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) {Q : ℕ} (hα : |α| ≤ Q) (hβ : |β| ≤ Q) :
    ‖Λ' α β θ v + Λ α β θ v ^ 2‖ ≤ (4 * Q + 2) ^ 2 / Real.sin θ := by
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have h1 := Real.sin_le_one θ
  obtain ⟨h2, h3⟩ := norm_r_sq_ge hθ v
  have h4 := norm_pos_iff.2 (r_ne_zero hθ v)
  have hq : ‖(1 : ℂ) + v ^ 2‖ = 1 + v ^ 2 := by
    rw [← Real.norm_of_nonneg (by positivity : 0 ≤ 1 + v ^ 2), ← norm_real]; push_cast; rfl
  have h5 : ‖z θ / (1 + v ^ 2)‖ ≤ 1 := by
    rw [norm_div, norm_z, hq]; exact div_le_one_of_le₀ (by nlinarith [sq_nonneg v]) (by positivity)
  have h6 : ‖2 * v * z θ / (1 + v ^ 2) ^ 2‖ ≤ 1 := by
    rw [norm_div, norm_mul, norm_mul, norm_z, norm_pow, hq, norm_real, Real.norm_eq_abs, div_le_one (by positivity)]
    norm_num
    nlinarith [sq_abs v, sq_nonneg (|v| - 1), sq_nonneg (v ^ 2)]
  have h7 : ‖(α + β : ℂ)‖ ≤ 2 * Q := by
    rw [← ofReal_add, norm_real]; exact (abs_add_le _ _).trans (by linarith)
  have h8 : ‖(β - α - (α + β) * (z θ / (1 + v ^ 2)) : ℂ)‖ ≤ 4 * Q := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, ← ofReal_sub, norm_real]
    have := mul_le_mul h7 h5 (norm_nonneg _) (by positivity)
    have := abs_sub β α
    rw [Real.norm_eq_abs]; linarith
  rw [Λ', Λ]
  generalize (β - α - (α + β) * (z θ / (1 + v ^ 2)) : ℂ) = b at h8 ⊢
  generalize (2 * v * z θ / (1 + v ^ 2) ^ 2 : ℂ) = d at h6 ⊢
  generalize (α + β : ℂ) = e at h7 ⊢
  have h9 : |v| ≤ ‖r θ v‖ := abs_le_of_sq_le_sq (by simpa using h3) h4.le
  -- everything is bounded by the powers of `1 / ‖r‖`
  have h10 : ‖b / r θ v - v / r θ v ^ 2‖ ≤ (4 * Q + 1) / ‖r θ v‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_div, norm_div, norm_pow, norm_real, Real.norm_eq_abs, add_div]
    refine add_le_add (by gcongr) ?_
    rw [div_le_div_iff₀ (by positivity) h4]; nlinarith
  have h11 : ‖e * d / r θ v - b * v / r θ v ^ 3 - 1 / r θ v ^ 2 + 2 * v ^ 2 / r θ v ^ 4‖ ≤
      2 * Q / ‖r θ v‖ + (4 * Q + 3) / ‖r θ v‖ ^ 2 := by
    have e1 : ‖e * d / r θ v‖ ≤ 2 * Q / ‖r θ v‖ := by
      rw [norm_div, norm_mul, ← mul_one (2 * (Q : ℝ))]; gcongr
    have e2 : ‖b * v / r θ v ^ 3‖ ≤ 4 * Q / ‖r θ v‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
      calc ‖b‖ * |v| * ‖r θ v‖ ^ 2 ≤ 4 * Q * ‖r θ v‖ * ‖r θ v‖ ^ 2 := by gcongr
        _ = _ := by ring
    have e3 : ‖1 / r θ v ^ 2‖ = 1 / ‖r θ v‖ ^ 2 := by rw [norm_div, norm_one, norm_pow]
    have e4 : ‖2 * (v : ℂ) ^ 2 / r θ v ^ 4‖ ≤ 2 / ‖r θ v‖ ^ 2 := by
      rw [norm_div, norm_mul, norm_pow, norm_pow, norm_real, Real.norm_eq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num
      calc 2 * v ^ 2 * ‖r θ v‖ ^ 2 ≤ 2 * ‖r θ v‖ ^ 2 * ‖r θ v‖ ^ 2 := by gcongr
        _ = _ := by ring
    calc _ ≤ 2 * Q / ‖r θ v‖ + 4 * Q / ‖r θ v‖ ^ 2 + 1 / ‖r θ v‖ ^ 2 + 2 / ‖r θ v‖ ^ 2 := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
            (add_le_add e1 e2)) e3.le)) e4)
      _ = _ := by ring
  have h12 : 1 / ‖r θ v‖ ≤ 1 / Real.sin θ :=
    one_div_le_one_div_of_le h0 (abs_le_of_sq_le_sq' (by nlinarith) h4.le).2
  have h13 : 1 / ‖r θ v‖ ^ 2 ≤ 1 / (2 * Real.sin θ) := one_div_le_one_div_of_le (by positivity) h2
  calc _ ≤ 2 * Q / ‖r θ v‖ + (4 * Q + 3) / ‖r θ v‖ ^ 2 + ((4 * Q + 1) / ‖r θ v‖) ^ 2 := by
        refine (norm_add_le _ _).trans (add_le_add h11 ?_)
        rw [norm_pow]; gcongr
    _ = 2 * Q * (1 / ‖r θ v‖) + (4 * Q + 3 + (4 * Q + 1) ^ 2) * (1 / ‖r θ v‖ ^ 2) := by ring
    _ ≤ 2 * Q * (1 / Real.sin θ) + (4 * Q + 3 + (4 * Q + 1) ^ 2) * (1 / (2 * Real.sin θ)) := by gcongr
    _ ≤ _ := by
      rw [show 2 * (Q : ℝ) * (1 / Real.sin θ) + (4 * Q + 3 + (4 * Q + 1) ^ 2) * (1 / (2 * Real.sin θ)) =
        (2 * Q + (4 * Q + 3 + (4 * Q + 1) ^ 2) / 2) / Real.sin θ by field_simp]
      gcongr
      nlinarith [Q.cast_nonneg (α := ℝ)]

/-- The even part of `A(v, θ)` is close to one. -/
lemma norm_A_even_le (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) {Q : ℕ} (hα : |α| ≤ Q) (hβ : |β| ≤ Q) :
    ‖A α β v θ + A α β (-v) θ - 2‖ ≤ 2 * (4 * Q + 2) ^ 2 * (v ^ 2 / Real.sin θ) * bd θ v ^ (2 * Q) := by
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  wlog hv : 0 ≤ v
  · simpa [bd, add_comm] using this hθ (-v) hα hβ h0 (by linarith)
  set K := (4 * Q + 2) ^ 2 / Real.sin θ * bd θ v ^ (2 * Q) with hK
  have hK0 : 0 ≤ K := by have := two_le_bd hθ v; positivity
  -- the first derivative
  have h1 (u : ℝ) : HasDerivAt (fun u => Λ α β θ u * A α β u θ)
      ((Λ' α β θ u + Λ α β θ u ^ 2) * A α β u θ) u :=
    ((hasDerivAt_Λ hθ u).fun_mul (hasDerivAt_A hθ u)).congr_deriv (by ring)
  have h2 (u : ℝ) (hu : |u| ≤ v) : ‖(Λ' α β θ u + Λ α β θ u ^ 2) * A α β u θ‖ ≤ K := by
    have h3 : bd θ u ≤ bd θ v := by
      have : u ^ 2 ≤ v ^ 2 := by rw [← sq_abs]; gcongr
      unfold bd; gcongr
    have := two_le_bd hθ u
    rw [norm_mul]
    exact mul_le_mul (norm_Λ_le hθ u hα hβ) ((norm_A_le hθ u hα hβ).trans (by gcongr)) (norm_nonneg _) (by positivity)
  have h4 (u : ℝ) (hu : u ∈ Icc 0 v) : ‖Λ α β θ u * A α β u θ - Λ α β θ (-u) * A α β (-u) θ‖ ≤ K * (2 * v) := by
    have := (convex_Icc (-v) v).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x _ => (h1 x).hasDerivWithinAt) (fun x hx => h2 x (abs_le.2 hx)) (x := -u) (y := u)
      ⟨by linarith [hu.2], by linarith [hu.1]⟩ ⟨by linarith [hu.1], hu.2⟩
    refine this.trans ?_
    rw [Real.norm_of_nonneg (by linarith [hu.1])]
    gcongr; linarith [hu.2]
  have h5 (u : ℝ) : HasDerivAt (fun u => A α β u θ + A α β (-u) θ)
      (Λ α β θ u * A α β u θ - Λ α β θ (-u) * A α β (-u) θ) u := by
    have h6 : HasDerivAt (fun u => A α β (-u) θ) (-(Λ α β θ (-u) * A α β (-u) θ)) u := by
      exact ((hasDerivAt_A (α := α) (β := β) hθ (-u)).scomp u (hasDerivAt_neg u)).congr_deriv (by simp)
    exact ((hasDerivAt_A hθ u).fun_add h6).congr_deriv (sub_eq_add_neg _ _).symm
  have h7 := norm_image_sub_le_of_norm_deriv_le_segment' (fun u _ => (h5 u).hasDerivWithinAt)
    (fun u hu => h4 u ⟨hu.1, hu.2.le⟩) v ⟨hv, le_rfl⟩
  rw [neg_zero, A_zero hθ, one_add_one_eq_two] at h7
  refine h7.trans (le_of_eq ?_)
  rw [hK]; ring

end Jacobi
