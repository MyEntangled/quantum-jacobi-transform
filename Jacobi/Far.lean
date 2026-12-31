import Jacobi.Amplitude

open Set MeasureTheory Filter Topology Complex Finset

noncomputable section

namespace Jacobi

variable {α β θ : ℝ}

/-! ### The series for large `ν_k sin θ`

The function `A(v, θ)` satisfies a linear differential equation in `v`. So it has a formal solution
`∑ (e_m + s_m v / r(v)) (v² / (1 - z²))^m`, whose coefficients satisfy a recurrence. -/

/-- The coefficients `(e_m, e_{m-1}, s_m, s_{m-1})` -/
def co (α β : ℝ) (z : ℂ) : ℕ → ℂ × ℂ × ℂ × ℂ
  | 0 => (1, 0, β - α - (α + β) * z, 0)
  | m + 1 =>
    let q := co α β z m
    let e := ((β - α - (α + β) * z) * q.2.2.1 + (β - α) * (1 - z ^ 2) * q.2.2.2 -
      (2 * m + 1 + 2 * m * (1 - z ^ 2)) * q.1 - (2 * m - 1) * (1 - z ^ 2) * q.2.1) / (2 * m + 2)
    (e, q.1, ((β - α - (α + β) * z) * e + (β - α) * (1 - z ^ 2) * q.1 - (2 * m + 1) * (1 - z ^ 2) * q.2.2.1) / (2 * m + 3), q.2.2.1)

/-- The even coefficient `e_m` -/
def ev (α β : ℝ) (z : ℂ) (m : ℕ) : ℂ := (co α β z m).1

/-- The odd coefficient `s_m` -/
def od (α β : ℝ) (z : ℂ) (m : ℕ) : ℂ := (co α β z m).2.2.1

lemma ev_zero (z : ℂ) : ev α β z 0 = 1 := rfl

lemma od_zero (z : ℂ) : od α β z 0 = β - α - (α + β) * z := rfl

lemma ev_one (z : ℂ) : 2 * ev α β z 1 = (β - α - (α + β) * z) * (β - α - (α + β) * z) - 1 := by
  simp only [ev, co]; push_cast; ring

lemma two_mul_add_ne (m : ℕ) (a : ℕ) (ha : 0 < a) : (2 * m + a : ℂ) ≠ 0 := by
  exact_mod_cast (by omega : 2 * m + a ≠ 0)

lemma od_succ (z : ℂ) (m : ℕ) : (2 * m + 3) * od α β z (m + 1) =
    (β - α - (α + β) * z) * ev α β z (m + 1) + (β - α) * (1 - z ^ 2) * ev α β z m - (2 * m + 1) * (1 - z ^ 2) * od α β z m :=
  mul_div_cancel₀ _ (two_mul_add_ne m 3 (by norm_num))

lemma ev_succ (z : ℂ) (m : ℕ) : (2 * m + 4) * ev α β z (m + 2) =
    (β - α - (α + β) * z) * od α β z (m + 1) + (β - α) * (1 - z ^ 2) * od α β z m -
      (2 * m + 3 + 2 * (m + 1) * (1 - z ^ 2)) * ev α β z (m + 1) - (2 * m + 1) * (1 - z ^ 2) * ev α β z m := by
  have h := two_mul_add_ne (m + 1) 2 (by norm_num)
  rw [show (2 * m + 4 : ℂ) = 2 * (m + 1 : ℕ) + 2 by push_cast; ring]
  refine (mul_div_cancel₀ _ h).trans ?_
  simp only [ev, od, co]; push_cast; ring

/-- The error of the partial sums -/
def res (α β : ℝ) (z r v : ℂ) (M : ℕ) : ℂ :=
  (((2 * M + 1) * od α β z M - (β - α) * ev α β z M) * (1 - z ^ 2) * (v ^ 2 / (1 - z ^ 2)) ^ (M + 1)) / (r * (1 + v ^ 2)) +
    v * (-2 * (M + 1) * ev α β z (M + 1) * (v ^ 2 / (1 - z ^ 2)) ^ M +
      ((2 * M + 1) * ev α β z M - (β - α) * od α β z M) * (1 - z ^ 2) * (v ^ 2 / (1 - z ^ 2)) ^ (M + 1)) / (r ^ 2 * (1 + v ^ 2))

lemma res_step {r v D c₀ c₁ e₀ s₀ e₁ s₁ e₂ Y M : ℂ} (hr : r ≠ 0) (hD : D ≠ 0) (hv : 1 + v ^ 2 ≠ 0) (h : r ^ 2 = D + v ^ 2)
    (hs : (2 * M + 3) * s₁ = c₀ * e₁ + c₁ * D * e₀ - (2 * M + 1) * D * s₀)
    (he : (2 * M + 4) * e₂ = c₀ * s₁ + c₁ * D * s₀ - (2 * M + 3 + 2 * (M + 1) * D) * e₁ - (2 * M + 1) * D * e₀) :
    s₁ * (1 / r - v ^ 2 / r ^ 3) * (Y * (v ^ 2 / D)) + (e₁ + v / r * s₁) * ((M + 1) * Y * (2 * v / D)) -
      ((c₀ + c₁ * v ^ 2) / (1 + v ^ 2) / r - v / r ^ 2) * ((e₁ + v / r * s₁) * (Y * (v ^ 2 / D))) =
    (((2 * M + 3) * s₁ - c₁ * e₁) * D * (Y * (v ^ 2 / D) * (v ^ 2 / D))) / (r * (1 + v ^ 2)) +
      v * (-2 * (M + 2) * e₂ * (Y * (v ^ 2 / D)) + ((2 * M + 3) * e₁ - c₁ * s₁) * D * (Y * (v ^ 2 / D) * (v ^ 2 / D))) / (r ^ 2 * (1 + v ^ 2)) -
    ((((2 * M + 1) * s₀ - c₁ * e₀) * D * (Y * (v ^ 2 / D))) / (r * (1 + v ^ 2)) +
      v * (-2 * (M + 1) * e₁ * Y + ((2 * M + 1) * e₀ - c₁ * s₀) * D * (Y * (v ^ 2 / D))) / (r ^ 2 * (1 + v ^ 2))) := by
  obtain rfl : D = r ^ 2 - v ^ 2 := by linear_combination -h
  field_simp
  linear_combination v ^ 2 * Y * r ^ 2 * hs + v ^ 3 * Y * r * he

lemma res_zero {r v D c₀ c₁ e₁ : ℂ} (hr : r ≠ 0) (hD : D ≠ 0) (hv : 1 + v ^ 2 ≠ 0) (he : 2 * e₁ = c₀ * c₀ - 1) :
    (1 / r - v ^ 2 / r ^ 3) * c₀ = ((c₀ + c₁ * v ^ 2) / (1 + v ^ 2) / r - v / r ^ 2) * (1 + v / r * c₀) +
      (((c₀ - c₁) * D * (v ^ 2 / D)) / (r * (1 + v ^ 2)) +
        v * (-2 * e₁ + (1 - c₁ * c₀) * D * (v ^ 2 / D)) / (r ^ 2 * (1 + v ^ 2))) := by
  field_simp
  linear_combination v * r * he

/-- The partial sums of the series for `A(v, θ)` -/
def As (α β θ v : ℝ) (M : ℕ) : ℂ :=
  ∑ m ∈ Finset.range (M + 1), (ev α β (z θ) m + v / r θ v * od α β (z θ) m) * (v ^ 2 / (1 - z θ ^ 2)) ^ m

lemma hasDerivAt_As (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) (M : ℕ) :
    HasDerivAt (As α β θ · M) (Λ α β θ v * As α β θ v M + res α β (z θ) (r θ v) v M) v := by
  have h3 := r_ne_zero hθ v
  have h4 := one_add_sq_ne v
  have hD : 1 - z θ ^ 2 ≠ 0 := by simpa [r_sq] using pow_ne_zero 2 (r_ne_zero hθ 0)
  have h1 : HasDerivAt (fun v : ℝ => (v : ℂ)) 1 v := (hasDerivAt_id v).ofReal_comp
  have h2 : HasDerivAt (fun v : ℝ => (v : ℂ) / r θ v) (1 / r θ v - v ^ 2 / r θ v ^ 3) v := by
    refine (h1.fun_div (hasDerivAt_r hθ v) h3).congr_deriv ?_
    field_simp
  have hΛ : Λ α β θ v = ((β - α - (α + β) * z θ) + (β - α) * v ^ 2) / (1 + v ^ 2) / r θ v - v / r θ v ^ 2 := by
    rw [Λ]; field_simp; ring
  induction M with
  | zero =>
    have h5 := h2.mul_const (od α β (z θ) 0)
    simp only [As, zero_add, Finset.sum_range_one, pow_zero, mul_one]
    refine (h5.const_add (ev α β (z θ) 0)).congr_deriv ?_
    have h8 := res_zero (c₁ := β - α) h3 hD h4 (ev_one (α := α) (β := β) (z θ))
    rw [← hΛ] at h8
    simp only [res, zero_add, pow_zero, pow_one, ev_zero, od_zero]
    push_cast
    linear_combination h8
  | succ M ih =>
    have h5 : HasDerivAt (fun v : ℝ => ((v : ℂ) ^ 2 / (1 - z θ ^ 2)) ^ (M + 1))
        ((M + 1) * (v ^ 2 / (1 - z θ ^ 2)) ^ M * (2 * v / (1 - z θ ^ 2))) v := by
      refine (((h1.fun_pow 2).div_const (1 - z θ ^ 2)).fun_pow (M + 1)).congr_deriv ?_
      push_cast; simp
    have h6 := ih.fun_add ((((h2.mul_const (od α β (z θ) (M + 1))).const_add (ev α β (z θ) (M + 1)))).fun_mul h5)
    have h7 (v : ℝ) : As α β θ v (M + 1) = As α β θ v M + (ev α β (z θ) (M + 1) + v / r θ v * od α β (z θ) (M + 1)) * (v ^ 2 / (1 - z θ ^ 2)) ^ (M + 1) := by
      rw [As, Finset.sum_range_succ]; rfl
    simp only [h7]
    refine h6.congr_deriv ?_
    have h8 := res_step (Y := (v ^ 2 / (1 - z θ ^ 2)) ^ M) h3 hD h4 (r_sq θ v) (od_succ (α := α) (β := β) (z θ) M) (ev_succ (z θ) M)
    rw [← hΛ] at h8
    simp only [res]
    push_cast
    simp only [pow_succ] at h8 ⊢
    linear_combination h8

/-- The coefficients grow at most geometrically. -/
lemma co_bound (α β : ℝ) : ∃ K ≥ 1, |α| + |β| + 1 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ m, ‖ev α β z m‖ ≤ K ^ (m + 1) ∧ ‖od α β z m‖ ≤ K ^ (m + 1) := by
  set a := |α| + |β| + 1
  have ha : 1 ≤ a := by simp only [a]; linarith [abs_nonneg α, abs_nonneg β]
  refine ⟨4 * a ^ 2 + 17 * a + 11, by nlinarith, by nlinarith, fun z hz => ?_⟩
  set K := 4 * a ^ 2 + 17 * a + 11
  have hc₁ : ‖(β - α : ℂ)‖ ≤ a := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; simp only [a]; linarith
  have hc₀ : ‖(β - α - (α + β) * z : ℂ)‖ ≤ 3 * a := by
    have h1 : ‖(α + β : ℂ)‖ ≤ a := by
      refine (norm_add_le _ _).trans ?_; rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; simp only [a]; linarith
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [mul_le_mul h1 hz (norm_nonneg _) (by linarith)]
  have hD : ‖(1 - z ^ 2 : ℂ)‖ ≤ 5 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_pow]; nlinarith [norm_nonneg z]
  have key (m : ℕ) : ‖ev α β z m‖ ≤ K ^ (m + 1) ∧ ‖(co α β z m).2.1‖ ≤ K ^ (m + 1) ∧ ‖od α β z m‖ ≤ K ^ (m + 1) ∧
      ‖(co α β z m).2.2.2‖ ≤ K ^ (m + 1) := by
    induction m with
    | zero =>
      simp only [ev, od, co, zero_add, pow_one, norm_one, norm_zero]
      refine ⟨by nlinarith, by nlinarith, hc₀.trans (by nlinarith), by nlinarith⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      set b := K ^ (m + 1)
      have hb : 0 ≤ b := (norm_nonneg _).trans h1
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have h5 : ‖ev α β z (m + 1)‖ ≤ (4 * a + 11) * b := by
        have h7 : ‖(2 * m + 2 : ℂ)‖ = 2 * m + 2 := by exact_mod_cast norm_natCast (2 * m + 2)
        have h8 : ‖(2 * m + 1 + 2 * m * (1 - z ^ 2) : ℂ)‖ ≤ 12 * m + 1 := by
          have h9 : ‖(2 * m + 1 : ℂ)‖ = 2 * m + 1 := by exact_mod_cast norm_natCast (2 * m + 1)
          have h10 : ‖(2 * m : ℂ)‖ = 2 * m := by exact_mod_cast norm_natCast (2 * m)
          refine (norm_add_le _ _).trans ?_
          rw [h9, norm_mul, h10]; nlinarith
        have h9 : ‖(2 * m - 1 : ℂ)‖ ≤ 2 * m + 1 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, show ‖(2 * m : ℂ)‖ = 2 * m by exact_mod_cast norm_natCast (2 * m)]
        rw [ev, co, norm_div, h7, div_le_iff₀ (by positivity)]
        refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl).trans ?_)
        simp only [norm_mul]
        have e1 := mul_le_mul hc₀ h3 (norm_nonneg _) (by linarith)
        have e2 := mul_le_mul (mul_le_mul hc₁ hD (norm_nonneg _) (by linarith)) h4 (norm_nonneg _) (by linarith)
        have e3 := mul_le_mul h8 h1 (norm_nonneg _) (by linarith)
        have e4 := mul_le_mul (mul_le_mul h9 hD (norm_nonneg _) (by linarith)) h2 (norm_nonneg _) (by linarith)
        simp only [ev, od] at e1 e3
        nlinarith [mul_nonneg hm hb, mul_nonneg (mul_nonneg hm hb) (show 0 ≤ a by linarith)]
      have h6 : ‖od α β z (m + 1)‖ ≤ (a * (4 * a + 11) + 2 * a + 5) * b := by
        have h7 : ‖(2 * m + 3 : ℂ)‖ = 2 * m + 3 := by exact_mod_cast norm_natCast (2 * m + 3)
        have h8 : ‖(2 * m + 1 : ℂ)‖ = 2 * m + 1 := by exact_mod_cast norm_natCast (2 * m + 1)
        have h9 := congrArg norm (od_succ (α := α) (β := β) z m)
        rw [norm_mul, h7] at h9
        refine le_of_mul_le_mul_left (h9.le.trans ?_) (show (0 : ℝ) < 2 * m + 3 by positivity)
        refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
        simp only [norm_mul, h8]
        have e1 := mul_le_mul hc₀ h5 (norm_nonneg _) (by linarith)
        have e2 := mul_le_mul (mul_le_mul hc₁ hD (norm_nonneg _) (by linarith)) h1 (norm_nonneg _) (by linarith)
        have e3 := mul_le_mul (mul_le_mul_of_nonneg_left hD (show (0 : ℝ) ≤ 2 * m + 1 by linarith)) h3 (norm_nonneg _) (by linarith)
        have e4 : 0 ≤ m * b := mul_nonneg hm hb
        have e5 : 0 ≤ a * b := mul_nonneg (by linarith) hb
        have e6 : 0 ≤ m * (a * b) := mul_nonneg hm e5
        have e7 : 0 ≤ a * (a * b) := mul_nonneg (by linarith) e5
        have e8 : 0 ≤ m * (a * (a * b)) := mul_nonneg hm e7
        nlinarith
      have h7 : K ^ (m + 1 + 1) = K * b := pow_succ' _ _
      rw [h7]
      refine ⟨h5.trans (mul_le_mul_of_nonneg_right (by nlinarith) hb), h1.trans (le_mul_of_one_le_left hb (by nlinarith)),
        h6.trans (mul_le_mul_of_nonneg_right (by nlinarith) hb), h3.trans (le_mul_of_one_le_left hb (by nlinarith))⟩
  exact fun m => ⟨(key m).1, (key m).2.2.1⟩

/-- The moments `∫ v^(2m) (1 + v²)^(-ν - 1/2) dv` divided by the moment for `m = 0` -/
def mom (ν : ℝ) (m : ℕ) : ℝ := ∏ i ∈ Finset.range m, ((i + 1 / 2) / (ν - 1 - i))

lemma mom_succ (ν : ℝ) (m : ℕ) : mom ν (m + 1) = mom ν m * ((m + 1 / 2) / (ν - 1 - m)) := Finset.prod_range_succ _ _

lemma mom_shift {ν : ℝ} : ∀ {m : ℕ}, (m : ℝ) + 1 < ν → (ν - 1 - m) * mom (ν - 1) m = (ν - 1) * mom ν m
  | 0, _ => by simp [mom]
  | m + 1, h => by
    push_cast at h
    have h1 := mom_shift (ν := ν) (m := m) (by linarith)
    have h2 : ν - 1 - 1 - m ≠ 0 := by linarith
    have h3 : ν - 1 - m ≠ 0 := by linarith
    rw [mom_succ, mom_succ]; push_cast
    field_simp
    linear_combination (ν - 1 - 1 - m) * h1

lemma integral_mom : ∀ {m : ℕ} {ν : ℝ}, (m : ℝ) < ν → Integrable (fun v : ℝ => v ^ (2 * m) * (1 + v ^ 2) ^ (-(ν + 1 / 2))) ∧
    ∫ v : ℝ, v ^ (2 * m) * (1 + v ^ 2) ^ (-(ν + 1 / 2)) = J (ν + 1 / 2) * mom ν m
  | 0, ν, h => by
    have h1 := integrable_J (s := ν + 1 / 2) (by simp at h; linarith)
    simpa [mom, J] using h1
  | m + 1, ν, h => by
    push_cast at h
    obtain ⟨h1, h2⟩ := integral_mom (m := m) (ν := ν) (by linarith)
    obtain ⟨h3, h4⟩ := integral_mom (m := m) (ν := ν - 1) (by linarith)
    have h5 (v : ℝ) : v ^ (2 * (m + 1)) * (1 + v ^ 2) ^ (-(ν + 1 / 2)) =
        v ^ (2 * m) * (1 + v ^ 2) ^ (-(ν - 1 + 1 / 2)) - v ^ (2 * m) * (1 + v ^ 2) ^ (-(ν + 1 / 2)) := by
      have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
      rw [show -(ν - 1 + 1 / 2) = -(ν + 1 / 2) + 1 by ring, Real.rpow_add_one h0.ne']; ring
    simp only [h5]
    refine ⟨h3.sub h1, ?_⟩
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [integral_sub h3 h1, h2, h4, mom_succ]
    have h6 := J_succ (s := ν - 1 + 1 / 2) (by linarith)
    rw [show ν - 1 + 1 / 2 + 1 = ν + 1 / 2 by ring] at h6
    have h7 := mom_shift (ν := ν) (m := m) h
    have h8 : ν - 1 - m ≠ 0 := by linarith
    have h9 : ν - 1 ≠ 0 := by linarith
    refine mul_left_cancel₀ (mul_ne_zero h8 h9) ?_
    rw [show (ν - 1 - m) * (ν - 1) * (J (ν + 1 / 2) * (mom ν m * ((m + 1 / 2) / (ν - 1 - m)))) =
      (ν - 1) * (J (ν + 1 / 2) * (mom ν m * (m + 1 / 2))) by field_simp]
    linear_combination J (ν - 1 + 1 / 2) * (ν - 1) * h7 - (ν - 1) * mom ν m / 2 * h6

lemma norm_inv_A_le (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) {Q : ℕ} (hα : |α| ≤ Q) (hβ : |β| ≤ Q) :
    A α β v θ ≠ 0 ∧ ‖(A α β v θ)⁻¹‖ ≤ bd θ v ^ (2 * Q + 1) := by
  have h1 := two_le_bd hθ v
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have hB {s : ℝ} (hs : s = 1 ∨ s = -1) := slitPlane_ne_zero (B_mem_slitPlane hs hθ v)
  have h2 : ‖r θ v / r θ 0‖ ≤ bd θ v := by
    rw [norm_div, div_le_iff₀ (norm_pos_iff.2 (r_ne_zero hθ 0))]
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have h3 := norm_r_sq_le hθ v
    have h4 := (norm_r_sq_ge hθ 0).1
    have h5 : 1 + v ^ 2 / Real.sin θ ≤ bd θ v ^ 2 := by rw [bd] at h1 ⊢; nlinarith
    have h6 : v ^ 2 = v ^ 2 / Real.sin θ * Real.sin θ := by field_simp
    calc ‖r θ v‖ ^ 2 ≤ 2 * Real.sin θ + v ^ 2 := h3
      _ ≤ (1 + v ^ 2 / Real.sin θ) * (2 * Real.sin θ) := by nlinarith [sq_nonneg v]
      _ ≤ bd θ v ^ 2 * ‖r θ 0‖ ^ 2 := mul_le_mul h5 h4 (by positivity) (by positivity)
      _ = _ := by ring
  constructor
  · rw [A]
    exact mul_ne_zero (mul_ne_zero (cpow_ne_zero_iff.2 (.inl (hB (.inl rfl)))) (cpow_ne_zero_iff.2 (.inl (hB (.inr rfl)))))
      (div_ne_zero (r_ne_zero hθ 0) (r_ne_zero hθ v))
  · rw [A, mul_inv, mul_inv, inv_div, ← cpow_neg, ← cpow_neg, ← ofReal_neg, ← ofReal_neg, norm_mul, norm_mul, pow_succ, two_mul, pow_add]
    gcongr
    exacts [norm_B_cpow_le (.inl rfl) hθ v (by rwa [abs_neg]), norm_B_cpow_le (.inr rfl) hθ v (by rwa [abs_neg])]

/-- The error of the partial sums, multiplied by `v` -/
lemma norm_res_le {K : ℝ} (hK : 1 ≤ K) (hK' : |α| + |β| + 1 ≤ K)
    (h : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ m, ‖ev α β z m‖ ≤ K ^ (m + 1) ∧ ‖od α β z m‖ ≤ K ^ (m + 1)) (hθ : θ ∈ Ioo 0 Real.pi) {u v : ℝ} (hu : |u| ≤ |v|)
    (M : ℕ) : |v| * ‖res α β (z θ) (r θ u) u M‖ ≤
      10 * (M + 1) * K ^ (M + 2) * (1 + v ^ 2 / (2 * Real.sin θ)) * (v ^ 2 / (2 * Real.sin θ)) ^ (M + 1) := by
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  set σ := 2 * Real.sin θ
  have hσ : 0 < σ := by positivity
  have hσ' : σ ≤ 2 := by simp only [σ]; linarith [Real.sin_le_one θ]
  set Y := v ^ 2 / σ
  have hY : 0 ≤ Y := by positivity
  obtain ⟨h1, h2⟩ := h (z θ) (by rw [norm_z]; norm_num) M
  obtain ⟨h3, -⟩ := h (z θ) (by rw [norm_z]; norm_num) (M + 1)
  have hD : ‖(1 - z θ ^ 2 : ℂ)‖ = σ := norm_one_sub_z_sq hθ
  have hy : ‖((u : ℂ) ^ 2 / (1 - z θ ^ 2))‖ ≤ Y := by
    rw [norm_div, hD, norm_pow, norm_real, Real.norm_eq_abs]
    exact div_le_div_of_nonneg_right (by rw [← sq_abs v]; gcongr) hσ.le
  have hu1 : 1 ≤ ‖(1 + (u : ℂ) ^ 2 : ℂ)‖ := by
    rw [show (1 + (u : ℂ) ^ 2 : ℂ) = ((1 + u ^ 2 : ℝ) : ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg (by positivity)]
    nlinarith [sq_nonneg u]
  have hρ := norm_pos_iff.2 (r_ne_zero hθ u)
  have hρ2 := (norm_r_sq_ge hθ u).1
  set ρ := ‖r θ u‖
  have hK0 : 0 < K := by linarith
  have hc₁ : ‖(β - α : ℂ)‖ ≤ K := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_real, norm_real, Real.norm_eq_abs, Real.norm_eq_abs]; linarith
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have hM1 : ‖(2 * M + 1 : ℂ)‖ = 2 * M + 1 := by exact_mod_cast norm_natCast (2 * M + 1)
  set G := 2 * (M + 1) * K ^ (M + 2)
  have hKK : K ^ (M + 1) * K = K ^ (M + 2) := (pow_succ _ _).symm
  have hG (a b : ℂ) (ha : ‖a‖ ≤ K ^ (M + 1)) (hb : ‖b‖ ≤ K ^ (M + 1)) : ‖(2 * M + 1) * a - (β - α) * b‖ ≤ G := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul, hM1]
    have e1 := mul_le_mul_of_nonneg_left ha (show (0 : ℝ) ≤ 2 * M + 1 by linarith)
    have e2 := mul_le_mul hc₁ hb (norm_nonneg _) hK0.le
    have e3 : K ^ (M + 1) ≤ K ^ (M + 2) := pow_le_pow_right₀ hK (by omega)
    simp only [G]; nlinarith
  have hG0 : 0 ≤ G := by positivity
  have hyp (n : ℕ) : ‖((u : ℂ) ^ 2 / (1 - z θ ^ 2)) ^ n‖ ≤ Y ^ n := by rw [norm_pow]; gcongr
  have t1 : ‖(((2 * M + 1) * od α β (z θ) M - (β - α) * ev α β (z θ) M) * (1 - z θ ^ 2) * (u ^ 2 / (1 - z θ ^ 2)) ^ (M + 1)) / (r θ u * (1 + u ^ 2))‖ ≤
      G * σ * Y ^ (M + 1) / ρ := by
    rw [norm_div, norm_mul, norm_mul, norm_mul, hD]
    gcongr
    · exact hG _ _ h2 h1
    · exact hyp _
    · exact le_mul_of_one_le_right hρ.le hu1
  have t2 : ‖u * (-2 * (M + 1) * ev α β (z θ) (M + 1) * (u ^ 2 / (1 - z θ ^ 2)) ^ M +
      ((2 * M + 1) * ev α β (z θ) M - (β - α) * od α β (z θ) M) * (1 - z θ ^ 2) * (u ^ 2 / (1 - z θ ^ 2)) ^ (M + 1)) / (r θ u ^ 2 * (1 + u ^ 2))‖ ≤
      |v| * (G * Y ^ M + G * σ * Y ^ (M + 1)) / ρ ^ 2 := by
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    have e1 : ‖(-2 * (M + 1) * ev α β (z θ) (M + 1) : ℂ)‖ ≤ G := by
      rw [norm_mul, show (-2 * (M + 1) : ℂ) = -((2 * (M + 1) : ℕ) : ℂ) by push_cast; ring, norm_neg, norm_natCast]
      push_cast; exact mul_le_mul_of_nonneg_left h3 (by positivity)
    gcongr
    · refine (norm_add_le _ _).trans (add_le_add ((norm_mul_le _ _).trans ?_) ?_)
      · gcongr; exact hyp _
      · rw [norm_mul, norm_mul, hD]
        gcongr
        exacts [hG _ _ h1 h2, hyp _]
    · exact le_mul_of_one_le_right (by positivity) hu1
  have e1 : v ^ 2 / ρ ^ 2 ≤ Y := div_le_div_of_nonneg_left (sq_nonneg _) hσ hρ2
  have e2 : |v| / ρ ≤ (1 + Y) / 2 := by
    have : (|v| / ρ) ^ 2 = v ^ 2 / ρ ^ 2 := by rw [div_pow, sq_abs]
    nlinarith [sq_nonneg (|v| / ρ - 1)]
  have e3 : 0 ≤ Y ^ (M + 1) := by positivity
  calc |v| * ‖res α β (z θ) (r θ u) u M‖ ≤ |v| * (G * σ * Y ^ (M + 1) / ρ + |v| * (G * Y ^ M + G * σ * Y ^ (M + 1)) / ρ ^ 2) := by
        gcongr; exact (norm_add_le _ _).trans (add_le_add t1 t2)
    _ = G * Y ^ (M + 1) * (σ * (|v| / ρ)) + G * (v ^ 2 / ρ ^ 2) * (Y ^ M + σ * Y ^ (M + 1)) := by rw [← sq_abs v]; ring
    _ ≤ G * Y ^ (M + 1) * (2 * ((1 + Y) / 2)) + G * Y * (Y ^ M + 2 * Y ^ (M + 1)) := by gcongr
    _ = G * Y ^ (M + 1) * (2 + 3 * Y) := by ring
    _ ≤ _ := by
      have : 0 ≤ (M + 1) * K ^ (M + 2) * Y ^ (M + 1) := by positivity
      simp only [G]; nlinarith [mul_nonneg this hY]

lemma norm_As_sub_A_le {K : ℝ} (hK : 1 ≤ K) (hK' : |α| + |β| + 1 ≤ K)
    (h : ∀ z : ℂ, ‖z‖ ≤ 2 → ∀ m, ‖ev α β z m‖ ≤ K ^ (m + 1) ∧ ‖od α β z m‖ ≤ K ^ (m + 1)) (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ)
    {Q : ℕ} (hα : |α| ≤ Q) (hβ : |β| ≤ Q) (M : ℕ) : ‖As α β θ v M - A α β v θ‖ ≤
      bd θ v ^ (4 * Q + 1) * (10 * (M + 1) * K ^ (M + 2) * (1 + v ^ 2 / (2 * Real.sin θ)) * (v ^ 2 / (2 * Real.sin θ)) ^ (M + 1)) := by
  set E := 10 * (M + 1) * K ^ (M + 2) * (1 + v ^ 2 / (2 * Real.sin θ)) * (v ^ 2 / (2 * Real.sin θ)) ^ (M + 1)
  have h0 := Real.sin_pos_of_mem_Ioo hθ
  have hE : 0 ≤ E := by positivity
  have hb := two_le_bd hθ v
  have h1 (u : ℝ) : HasDerivAt (fun u => As α β θ u M / A α β u θ) (res α β (z θ) (r θ u) u M / A α β u θ) u := by
    have h2 := (norm_inv_A_le hθ u hα hβ).1
    refine ((hasDerivAt_As hθ u M).fun_div (hasDerivAt_A hθ u) h2).congr_deriv ?_
    field_simp; ring
  have h2 (u : ℝ) (hu : u ∈ uIcc 0 v) : |u| ≤ |v| := by simpa using abs_sub_left_of_mem_uIcc hu
  rcases eq_or_ne v 0 with rfl | hv
  · have : As α β θ 0 M = 1 := by
      rw [As, Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by simp]; simp [ev_zero]
    rw [this, A_zero hθ, sub_self, norm_zero]; positivity
  have hv' : 0 < |v| := abs_pos.2 hv
  have h3 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := uIcc 0 v) (C := E * bd θ v ^ (2 * Q + 1) / |v|)
    (fun u _ => (h1 u).hasDerivWithinAt) (fun u hu => ?_) (convex_uIcc 0 v) left_mem_uIcc right_mem_uIcc
  · have h4 : As α β θ 0 M / A α β 0 θ = 1 := by
      rw [A_zero hθ, div_one, As, Finset.sum_range_succ', Finset.sum_eq_zero fun m _ => by simp]; simp [ev_zero]
    rw [h4, sub_zero, Real.norm_eq_abs, div_mul_cancel₀ _ hv'.ne'] at h3
    have h5 := (norm_inv_A_le hθ v hα hβ).1
    calc ‖As α β θ v M - A α β v θ‖ = ‖A α β v θ‖ * ‖As α β θ v M / A α β v θ - 1‖ := by
          rw [← norm_mul]; congr 1; field_simp
      _ ≤ bd θ v ^ (2 * Q) * (E * bd θ v ^ (2 * Q + 1)) := by gcongr; exact norm_A_le hθ v hα hβ
      _ = _ := by ring
  · have h4 := norm_res_le hK hK' h hθ (h2 u hu) M
    have h5 : bd θ u ≤ bd θ v := by
      have : u ^ 2 ≤ v ^ 2 := sq_le_sq.2 (h2 u hu)
      unfold bd; gcongr
    have h6 := (norm_inv_A_le hθ u hα hβ).2
    have h7 := two_le_bd hθ u
    rw [div_eq_mul_inv, norm_mul, le_div_iff₀ hv']
    calc _ = |v| * ‖res α β (z θ) (r θ u) u M‖ * ‖(A α β u θ)⁻¹‖ := by ring
      _ ≤ E * bd θ v ^ (2 * Q + 1) := by gcongr; exact h6.trans (by gcongr)

lemma mom_nonneg {ν : ℝ} {m : ℕ} (h : (m : ℝ) ≤ ν) : 0 ≤ mom ν m := by
  refine Finset.prod_nonneg fun i hi => ?_
  have : (i : ℝ) + 1 ≤ m := by exact_mod_cast Finset.mem_range.1 hi
  exact div_nonneg (by positivity) (by linarith)

lemma mom_le {ν s η : ℝ} {m n : ℕ} (hs : 0 < s) (hs' : s ≤ 1) (hη : 0 < η) (hη' : η ≤ 1 / 2) (hm : m ≤ n) (hn : (n : ℝ) ≤ η * (ν * s)) :
    0 ≤ mom ν m ∧ mom ν m / (2 * s) ^ m ≤ η ^ m := by
  have key : ∀ i ∈ Finset.range m, 0 < ν - 1 - i ∧ (i + 1 / 2) / (ν - 1 - i) / (2 * s) ≤ η := fun i hi => by
    have h1 : (i : ℝ) + 1 ≤ n := by exact_mod_cast (Finset.mem_range.1 hi).trans_le hm
    have h2 : (0 : ℝ) ≤ i := i.cast_nonneg
    have h3 : 0 < ν * s := by by_contra! h; nlinarith
    have h4 : 0 < ν := pos_of_mul_pos_left h3 hs.le
    have h5 : ν * s ≤ ν := mul_le_of_le_one_right h4.le hs'
    have h6 : 0 < ν - 1 - i := by nlinarith
    refine ⟨h6, ?_⟩
    rw [div_div, div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hη.le hs.le, mul_le_mul hη' hs' hs.le (by norm_num)]
  constructor
  · exact Finset.prod_nonneg fun i hi => div_nonneg (by positivity) (key i hi).1.le
  · rw [mom, ← Finset.card_range m, ← Finset.prod_const, ← Finset.prod_const, Finset.card_range, ← Finset.prod_div_distrib]
    exact Finset.prod_le_prod₀ (fun i hi => div_nonneg (div_nonneg (by positivity) (key i hi).1.le) (by positivity)) fun i hi => (key i hi).2

/-- The partial sums for the signal `F_k`, divided by `g_k` -/
def Fs (α β : ℝ) (M : ℕ) (ν : ℝ) (z : ℂ) : ℂ := ∑ m ∈ Finset.range (M + 1), ev α β z m * (mom ν m / (1 - z ^ 2) ^ m)

/-- **The series for large `ν_k sin θ`** -/
lemma far (hα : -1 < α) (hβ : -1 < β) : ∃ C₁ > 0, ∃ C > 0, ∀ (M k : ℕ), ∀ θ ∈ Ioo 0 Real.pi, C₁ * (M + 1) ≤ ν α β k * Real.sin θ →
    ‖F α β k θ - g α β k * Fs α β M (ν α β k) (z θ)‖ ≤ g α β k * (C / 2 ^ M) := by
  obtain ⟨K, hK, hK', hco⟩ := co_bound α β
  obtain ⟨Q, hQ⟩ := exists_nat_ge (|α| + |β|)
  have hαQ : |α| ≤ Q := by linarith [abs_nonneg β]
  have hβQ : |β| ≤ Q := by linarith [abs_nonneg α]
  set P := 4 * Q + 2
  refine ⟨4 * K * (P + 1), by positivity, 20 * 8 ^ P * K, by positivity, fun M k θ hθ h => ?_⟩
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hs1 := Real.sin_le_one θ
  set s := Real.sin θ
  set ν := ν α β k
  set η := 1 / (4 * K)
  have hK0 : 0 < K := by linarith
  have hη : 0 < η := by positivity
  have hη' : η ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by linarith)
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have hn : ((M + 1 + P : ℕ) : ℝ) ≤ η * (ν * s) := by
    have h1 : (P + 1 : ℝ) * (M + 1) = η * (4 * K * (P + 1) * (M + 1)) := by simp only [η]; field_simp
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h hη.le, mul_nonneg hM (P.cast_nonneg (α := ℝ))]
  have hνs : 2 * ((M + 1 + P : ℕ) : ℝ) ≤ ν * s := by
    have : 0 ≤ ν * s := by by_contra! h'; nlinarith [(M + 1 + P : ℕ).cast_nonneg (α := ℝ)]
    nlinarith
  have hn1 : (1 : ℝ) ≤ (M + 1 + P : ℕ) := by exact_mod_cast (by omega : 1 ≤ M + 1 + P)
  have hν0 : 0 < ν := pos_of_mul_pos_left (by linarith) hs.le
  have hν : 2 * ((M + 1 + P : ℕ) : ℝ) ≤ ν := hνs.trans (mul_le_of_le_one_right hν0.le hs1)
  set W : ℝ → ℝ := fun v => (1 + v ^ 2) ^ (-(ν + 1 / 2))
  have hW (v : ℝ) : 0 < W v := by positivity
  have hW' (v : ℝ) : W (-v) = W v := by simp only [W, neg_sq]
  have hq (f : ℂ) (v : ℝ) : f / ((1 + v ^ 2) ^ (ν + 1 / 2) : ℝ) = f * W v := by
    simp only [W]; rw [Real.rpow_neg (by positivity), ofReal_inv, div_eq_mul_inv]
  set c₂ := 10 * (M + 1) * K ^ (M + 2) * 8 ^ P
  have hD : (1 - z θ ^ 2 : ℂ) ≠ 0 := by simpa [r_sq] using pow_ne_zero 2 (r_ne_zero hθ 0)
  set E : ℝ → ℂ := fun v => ∑ m ∈ Finset.range (M + 1), ev α β (z θ) m * (v ^ 2 / (1 - z θ ^ 2)) ^ m
  -- the two functions differ by a small amount
  have h1 (v : ℝ) : ‖(A α β v θ + A α β (-v) θ) / 2 - E v‖ ≤ c₂ * ((v ^ 2 / (2 * s)) ^ (M + 1) + (v ^ 2 / (2 * s)) ^ (M + 1 + P)) := by
    set Y := v ^ 2 / (2 * s)
    have hY : 0 ≤ Y := by positivity
    have e1 : E v = (As α β θ v M + As α β θ (-v) M) / 2 := by
      simp only [E, As, ← Finset.sum_add_distrib, Finset.sum_div, r_neg]
      refine Finset.sum_congr rfl fun m _ => ?_
      push_cast; rw [neg_sq]; ring
    have e2 := norm_As_sub_A_le hK hK' hco hθ v hαQ hβQ M
    have e3 := norm_As_sub_A_le hK hK' hco hθ (-v) hαQ hβQ M
    rw [neg_sq, show bd θ (-v) = bd θ v by simp [bd]] at e3
    have e4 : bd θ v ^ (4 * Q + 1) * (1 + Y) ≤ 8 ^ P * (1 + Y ^ P) := by
      have e5 : bd θ v ≤ 4 * (1 + Y) := by
        rw [bd, show v ^ 2 / Real.sin θ = 2 * Y by simp only [Y, s]; field_simp]; linarith
      calc bd θ v ^ (4 * Q + 1) * (1 + Y) ≤ (4 * (1 + Y)) ^ (4 * Q + 1) * (4 * (1 + Y)) :=
            mul_le_mul (pow_le_pow_left₀ (by linarith [two_le_bd hθ v]) e5 _) (by linarith) (by positivity) (by positivity)
        _ = 4 ^ P * (1 + Y) ^ P := by rw [← pow_succ, mul_pow]
        _ ≤ 4 ^ P * (2 ^ P * (1 + Y ^ P)) := by
          gcongr
          refine (add_pow_le zero_le_one hY P).trans ?_
          rw [one_pow]
          gcongr
          exacts [one_le_two, Nat.sub_le _ _]
        _ = _ := by rw [← mul_assoc, ← mul_pow]; norm_num
    calc _ = ‖((As α β θ v M - A α β v θ) + (As α β θ (-v) M - A α β (-v) θ)) / 2‖ := by rw [e1, ← norm_neg]; congr 1; ring
      _ ≤ bd θ v ^ (4 * Q + 1) * (10 * (M + 1) * K ^ (M + 2) * (1 + Y) * Y ^ (M + 1)) := by
        rw [norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
        exact (norm_add_le _ _).trans (by linarith)
      _ = 10 * (M + 1) * K ^ (M + 2) * (bd θ v ^ (4 * Q + 1) * (1 + Y)) * Y ^ (M + 1) := by ring
      _ ≤ 10 * (M + 1) * K ^ (M + 2) * (8 ^ P * (1 + Y ^ P)) * Y ^ (M + 1) := by gcongr
      _ = _ := by simp only [c₂]; ring
  have i1 : Integrable fun v => A α β v θ * W v := by
    have h1' : 1 ≤ ν * s := by linarith
    have h2 := (norm_integral_le (f := (A α β · θ)) (D := 2 ^ (2 * Q)) (m := 2 * Q) (k := ν) (s := ν + 1 / 2) hν0
      (by push_cast at hν ⊢; simp only [P] at hν; push_cast at hν; linarith) (by linarith) (continuous_A hθ) fun v => ?_).1
    · simpa only [hq] using h2
    · refine (norm_A_le hθ v hαQ hβQ).trans ?_
      rw [← mul_pow]
      refine pow_le_pow_left₀ (by linarith [two_le_bd hθ v]) ?_ _
      have : v ^ 2 / Real.sin θ ≤ ν * v ^ 2 := by rw [div_le_iff₀ hs]; nlinarith [mul_le_mul_of_nonneg_left h1' (sq_nonneg v)]
      rw [bd]; linarith
  have hm' (m : ℕ) (hm : m ≤ M + 1 + P) : (m : ℝ) < ν := by
    have : (m : ℝ) ≤ (M + 1 + P : ℕ) := by exact_mod_cast hm
    linarith
  have i2 : Integrable (fun v => E v * W v) ∧ ∫ v, E v * W v = J (ν + 1 / 2) * Fs α β M ν (z θ) := by
    have e1 (v : ℝ) : E v * W v = ∑ m ∈ Finset.range (M + 1), ev α β (z θ) m / (1 - z θ ^ 2) ^ m * ((v ^ (2 * m) * W v : ℝ) : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [div_pow, ← pow_mul]; push_cast; ring
    have e2 (m) (hm : m ∈ Finset.range (M + 1)) := integral_mom (hm' m (by have := Finset.mem_range.1 hm; omega))
    simp only [e1]
    have e3 (m) (hm : m ∈ Finset.range (M + 1)) : Integrable fun v : ℝ => ev α β (z θ) m / (1 - z θ ^ 2) ^ m * ((v ^ (2 * m) * W v : ℝ) : ℂ) :=
      (e2 m hm).1.ofReal.const_mul _
    refine ⟨integrable_finsetSum _ e3, ?_⟩
    rw [integral_finsetSum _ e3, Fs, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [integral_const_mul, integral_complex_ofReal, (e2 m hm).2]
    push_cast; ring
  have i3 (m : ℕ) (hm : m ≤ M + 1 + P) : Integrable (fun v => (v ^ 2 / (2 * s)) ^ m * W v) ∧
      ∫ v, (v ^ 2 / (2 * s)) ^ m * W v ≤ J (ν + 1 / 2) * η ^ m := by
    obtain ⟨e1, e2⟩ := integral_mom (hm' m hm)
    have e3 (v : ℝ) : (v ^ 2 / (2 * s)) ^ m * W v = 1 / (2 * s) ^ m * (v ^ (2 * m) * W v) := by rw [div_pow, ← pow_mul]; ring
    simp only [e3]
    refine ⟨e1.const_mul _, ?_⟩
    rw [integral_const_mul, e2]
    have e4 := (mom_le (ν := ν) hs hs1 hη hη' hm hn).2
    have hJ : 0 ≤ J (ν + 1 / 2) := (Real.sqrt_nonneg _).trans (J_ge (by linarith))
    calc _ = J (ν + 1 / 2) * (mom ν m / (2 * s) ^ m) := by ring
      _ ≤ _ := by gcongr
  have hJ : 0 ≤ J (ν + 1 / 2) := (Real.sqrt_nonneg _).trans (J_ge (by linarith))
  have h2 : (∫ v, A α β v θ * W v) - J (ν + 1 / 2) * Fs α β M ν (z θ) = ∫ v, ((A α β v θ + A α β (-v) θ) / 2 - E v) * W v := by
    have i4 : Integrable fun v => A α β (-v) θ * W v := by simpa [hW'] using i1.comp_neg
    have e1 : ∫ v, A α β (-v) θ * W v = ∫ v, A α β v θ * W v := by
      simpa [hW'] using integral_neg_eq_self (fun v => A α β v θ * W v) volume
    calc _ = ∫ v, ((1 / 2 : ℂ) * (A α β v θ * W v + A α β (-v) θ * W v) - E v * W v) := by
          rw [integral_sub ((i1.fun_add i4).const_mul _) i2.1, integral_const_mul, integral_add i1 i4, e1, i2.2]; ring
      _ = _ := by congr 1; funext v; ring
  have h3 : ‖∫ v, ((A α β v θ + A α β (-v) θ) / 2 - E v) * W v‖ ≤ c₂ * (J (ν + 1 / 2) * η ^ (M + 1) + J (ν + 1 / 2) * η ^ (M + 1 + P)) := by
    obtain ⟨i5, e5⟩ := i3 (M + 1) (by omega)
    obtain ⟨i6, e6⟩ := i3 (M + 1 + P) le_rfl
    refine (norm_integral_le_of_norm_le ((i5.fun_add i6).const_mul c₂) (.of_forall fun v => ?_)).trans ?_
    · rw [norm_mul, norm_real, Real.norm_of_nonneg (hW v).le]
      exact (mul_le_mul_of_nonneg_right (h1 v) (hW v).le).trans (le_of_eq (by ring))
    · rw [integral_const_mul, integral_add i5 i6]
      gcongr
  have hc := c_pos hα hβ k
  have h4 : F α β k θ = c α β k * ∫ v, A α β v θ * W v := by
    rw [F]; congr 2; funext v; exact hq _ v
  calc ‖F α β k θ - g α β k * Fs α β M ν (z θ)‖ = c α β k * ‖(∫ v, A α β v θ * W v) - J (ν + 1 / 2) * Fs α β M ν (z θ)‖ := by
        rw [h4, g, ofReal_mul, mul_assoc, ← mul_sub, norm_mul, norm_real, Real.norm_of_nonneg hc.le]
    _ ≤ c α β k * (c₂ * (J (ν + 1 / 2) * η ^ (M + 1) + J (ν + 1 / 2) * η ^ (M + 1 + P))) := by rw [h2]; gcongr
    _ ≤ c α β k * (c₂ * (J (ν + 1 / 2) * η ^ (M + 1) + J (ν + 1 / 2) * η ^ (M + 1))) := by
        gcongr ?_ * (?_ * (_ + _ * ?_))
        exact pow_le_pow_of_le_one hη.le (by linarith) (by omega)
    _ = g α β k * (2 * c₂ * η ^ (M + 1)) := by rw [g]; ring
    _ ≤ g α β k * (20 * 8 ^ P * K / 2 ^ M) := by
        have hg : 0 ≤ g α β k := mul_nonneg hc.le hJ
        refine mul_le_mul_of_nonneg_left ?_ hg
        have e1 : (M + 1 : ℝ) ≤ 2 ^ (M + 1) := by exact_mod_cast Nat.lt_two_pow_self.le
        have e2 : η ^ (M + 1) * K ^ (M + 2) = K / 4 ^ (M + 1) := by
          simp only [η]; rw [div_pow, one_pow, mul_pow, pow_succ K (M + 1)]; field_simp
        calc 2 * c₂ * η ^ (M + 1) = 20 * 8 ^ P * (M + 1) * (η ^ (M + 1) * K ^ (M + 2)) := by simp only [c₂]; ring
          _ = 20 * 8 ^ P * K * ((M + 1) / 4 ^ (M + 1)) := by rw [e2]; ring
          _ ≤ 20 * 8 ^ P * K * (1 / 2 ^ M) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, show (4 : ℝ) ^ (M + 1) = 2 ^ (M + 1) * 2 ^ (M + 1) by
              rw [← mul_pow]; norm_num]
            exact mul_le_mul e1 (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
          _ = _ := by ring

end Jacobi
