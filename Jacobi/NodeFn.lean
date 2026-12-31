import Jacobi.Far
import Jacobi.Remainder
import Jacobi.Tame

open Metric Finset

noncomputable section

namespace Jacobi

variable {α β : ℝ}

/-! ### The nodes as analytic functions of the label

The phase at the nodes is a known number. We solve this equation for the angle by finitely many steps of an iteration, which also
works for complex labels. -/

section iteration

variable {G u : ℂ → ℂ} {z₀ : ℂ} {R b : ℝ}

lemma lip_of_bdd (hR : 0 < R) (hG : DifferentiableOn ℂ G (ball z₀ (3 * R / 2))) (hb : ∀ ζ ∈ ball z₀ (3 * R / 2), ‖G ζ‖ ≤ b)
    {x y : ℂ} (hx : x ∈ ball z₀ R) (hy : y ∈ ball z₀ R) : ‖G y - G x‖ ≤ b / (R / 2) * ‖y - x‖ := by
  have h1 {x : ℂ} (hx : x ∈ ball z₀ R) : closedBall x (R / 2) ⊆ ball z₀ (3 * R / 2) :=
    closedBall_subset_ball' (by linarith [mem_ball.1 hx])
  refine (convex_ball z₀ R).norm_image_sub_le_of_norm_deriv_le (𝕜 := ℂ) (fun x hx => hG.differentiableAt
    (isOpen_ball.mem_nhds (ball_subset_ball (by linarith) hx))) (fun x hx => ?_) hx hy
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) (hG.diffContOnCl_ball (h1 hx))
    fun z hz => hb z (h1 hx (sphere_subset_closedBall hz))

/-- the iteration for the equation `ζ = u - G ζ` -/
def iter (G u : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0 => u
  | m + 1 => fun w => u w - G (iter G u m w)

lemma iter_mem {U : Set ℂ} (hb0 : 0 ≤ b) (hG : DifferentiableOn ℂ G (ball z₀ (3 * R / 2))) (hb : ∀ ζ ∈ ball z₀ (3 * R / 2), ‖G ζ‖ ≤ b)
    (hu : DifferentiableOn ℂ u U) (hu' : ∀ w ∈ U, ‖u w - z₀‖ + b < R) (m : ℕ) :
    DifferentiableOn ℂ (iter G u m) U ∧ ∀ w ∈ U, iter G u m w ∈ ball z₀ R := by
  induction m with
  | zero => exact ⟨hu, fun w hw => by rw [mem_ball, dist_eq_norm]; exact (le_add_of_nonneg_right hb0).trans_lt (hu' w hw)⟩
  | succ m ih =>
    have h1 (w) (hw : w ∈ U) : iter G u m w ∈ ball z₀ (3 * R / 2) := by
      have h2 := ih.2 w hw
      have h3 : 0 < R := pos_of_mem_ball h2
      exact ball_subset_ball (by linarith) h2
    refine ⟨hu.sub (hG.comp ih.1 fun w hw => h1 w hw), fun w hw => ?_⟩
    rw [mem_ball, dist_eq_norm, iter, sub_right_comm]
    exact (norm_sub_le _ _).trans_lt ((add_le_add le_rfl (hb _ (h1 w hw))).trans_lt (hu' w hw))

lemma iter_error {w θ : ℂ} {δ : ℝ} (hb0 : 0 ≤ b) (hG : DifferentiableOn ℂ G (ball z₀ (3 * R / 2)))
    (hb : ∀ ζ ∈ ball z₀ (3 * R / 2), ‖G ζ‖ ≤ b) (hu' : ‖u w - z₀‖ + b < R) (hbR : 4 * b ≤ R) (hθ : θ ∈ ball z₀ R)
    (h : ‖u w - G θ - θ‖ ≤ δ) (m : ℕ) : ‖iter G u m w - θ‖ ≤ 2 * R * (1 / 2) ^ m + 2 * δ := by
  have hR : 0 < R := pos_of_mem_ball hθ
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  have h1 (m) := (iter_mem (U := {w}) hb0 hG hb (differentiableOn_singleton) (fun w' hw' => by rw [Set.mem_singleton_iff.1 hw']; exact hu') m).2 w rfl
  induction m with
  | zero =>
    have h2 := mem_ball.1 (h1 0)
    have h3 := mem_ball.1 hθ
    rw [← dist_eq_norm, pow_zero, mul_one]
    exact (dist_triangle_right _ _ z₀).trans (by linarith)
  | succ m ih =>
    have h2 := lip_of_bdd hR hG hb (h1 m) hθ
    have h3 : b / (R / 2) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by positivity) two_pos]; linarith
    calc ‖iter G u (m + 1) w - θ‖ = ‖(u w - G θ - θ) + (G θ - G (iter G u m w))‖ := by rw [iter]; congr 1; ring
      _ ≤ δ + 1 / 2 * ‖θ - iter G u m w‖ := (norm_add_le _ _).trans (add_le_add h (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))))
      _ ≤ δ + 1 / 2 * (2 * R * (1 / 2) ^ m + 2 * δ) := by rw [norm_sub_rev]; gcongr
      _ = _ := by rw [pow_succ]; ring

end iteration

/-! ### The series for complex angles -/

lemma differentiable_co (m : ℕ) : Differentiable ℂ (fun z => (co α β z m).1) ∧ Differentiable ℂ (fun z => (co α β z m).2.1) ∧
    Differentiable ℂ (fun z => (co α β z m).2.2.1) ∧ Differentiable ℂ (fun z => (co α β z m).2.2.2) := by
  induction m with
  | zero => simp only [co]; exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop⟩
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    simp only [co]
    exact ⟨by fun_prop, h1, by fun_prop, h3⟩

lemma co_conj (z : ℂ) (m : ℕ) : co α β (starRingEnd ℂ z) m = (starRingEnd ℂ (co α β z m).1, starRingEnd ℂ (co α β z m).2.1,
    starRingEnd ℂ (co α β z m).2.2.1, starRingEnd ℂ (co α β z m).2.2.2) := by
  induction m with
  | zero => simp [co]
  | succ m ih => simp only [co, ih, map_add, map_sub, map_mul, map_div₀, map_pow, Complex.conj_ofReal, map_one, map_ofNat, map_natCast]

lemma Fs_conj (M : ℕ) (ν : ℝ) (z : ℂ) : Fs α β M ν (starRingEnd ℂ z) = starRingEnd ℂ (Fs α β M ν z) := by
  simp only [Fs, map_sum, ev, co_conj, map_mul, map_div₀, map_pow, map_sub, map_one, Complex.conj_ofReal]

/-- The series is close to one, also for complex angles. -/
lemma exists_Fs_sub_one (α β : ℝ) : ∃ C₀ ≥ 1, ∀ (M : ℕ) (ν σ : ℝ) (z : ℂ), 0 < σ → σ ≤ 1 → ‖z‖ ≤ 2 → 2 * σ ≤ ‖1 - z ^ 2‖ → C₀ * M ≤ ν * σ → 0 < ν →
    ‖Fs α β M ν z - 1‖ ≤ 1 / 2 := by
  obtain ⟨K, hK, -, hco⟩ := co_bound α β
  have hK0 : 0 < K := by linarith
  refine ⟨4 * K ^ 2, by nlinarith, fun M ν σ z hσ hσ1 hz hz2 hM hν => ?_⟩
  have h1 : (M : ℝ) ≤ 1 / (4 * K ^ 2) * (ν * σ) := by rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]; linarith
  have hη : 1 / (4 * K ^ 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by nlinarith)
  have h2 (m : ℕ) (hm : m ≤ M) : ‖ev α β z m * (mom ν m / (1 - z ^ 2) ^ m)‖ ≤ K * (1 / (4 * K)) ^ m := by
    obtain ⟨h3, h4⟩ := mom_le hσ hσ1 (by positivity) hη hm h1
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg h3]
    calc _ ≤ K ^ (m + 1) * (1 / (4 * K ^ 2)) ^ m := by
          refine mul_le_mul (hco z hz m).1 (le_trans ?_ h4) (by positivity) (by positivity)
          gcongr
      _ = _ := by rw [pow_succ, mul_right_comm, ← mul_pow, mul_comm]; congr 2; field_simp
  rw [Fs, sum_range_succ', show ev α β z 0 * (mom ν 0 / (1 - z ^ 2) ^ 0) = 1 by simp [ev_zero, mom], add_sub_cancel_right]
  have h5 : 1 / (4 * K) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h6 : 0 ≤ 1 / (4 * K) := by positivity
  calc _ ≤ ∑ m ∈ range M, 1 / 4 * (1 / 4 : ℝ) ^ m := (norm_sum_le _ _).trans (sum_le_sum fun m hm => by
        refine (h2 (m + 1) (mem_range.1 hm)).trans ?_
        rw [pow_succ, mul_comm (_ ^ m), ← mul_assoc, show K * (1 / (4 * K)) = 1 / 4 by field_simp]
        gcongr)
    _ ≤ 1 / 4 * (1 / (1 - 1 / 4)) := by
        rw [← mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        rw [one_div (1 - 1 / 4 : ℝ), ← tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _ fun _ _ => by positivity
    _ ≤ _ := by norm_num

lemma sin_ge_div {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 2.2) : x / 5 ≤ Real.sin x := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  rcases le_total x (Real.pi / 2) with h | h
  · refine le_trans ?_ (Real.mul_le_sin h0 h)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith
  · have h2 := Real.mul_le_sin (x := Real.pi - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h2
    refine le_trans ?_ h2
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by linarith)]; nlinarith

/-- The point `e^{±iζ}` stays away from `±1`. -/
lemma region {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 7 / 4) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) {ζ : ℂ} (hζ : ζ ∈ ball (s * t : ℂ) (s / 4)) {σ : ℝ}
    (hσ : |σ| = 1) : ‖Complex.exp (σ * ζ * Complex.I)‖ ≤ 2 ∧ 2 * (s / 40) ≤ ‖1 - Complex.exp (σ * ζ * Complex.I) ^ 2‖ := by
  rw [mem_ball, dist_eq_norm] at hζ
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hζ)
  have h2 := (Complex.abs_im_le_norm _).trans_lt hζ
  rw [show (ζ - s * t).re = ζ.re - s * t by simp] at h1
  rw [show (ζ - s * t).im = ζ.im by simp] at h2
  have h3 : s * (1 / 2) ≤ s * t := mul_le_mul_of_nonneg_left ht.1 hs.le
  have h4 : s * t ≤ s * 1 := mul_le_mul_of_nonneg_left ht.2 hs.le
  have h5 : ‖Complex.exp (σ * ζ * Complex.I)‖ = Real.exp (-(σ * ζ.im)) := by rw [Complex.norm_exp]; congr 1; simp
  have h6 : |σ * ζ.im| ≤ 1 / 2 := by rw [abs_mul, hσ, one_mul]; linarith
  have h7 := abs_le.1 h6
  have h8 : ‖Complex.exp (σ * ζ * Complex.I)‖ ≤ 2 := by
    have h9 := Real.add_one_le_exp (σ * ζ.im)
    rw [h5, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) two_pos]; linarith
  have h9 : 1 / 2 ≤ ‖Complex.exp (σ * ζ * Complex.I)‖ := by
    rw [h5]; linarith [Real.add_one_le_exp (-(σ * ζ.im))]
  refine ⟨h8, ?_⟩
  have h10 : 1 - Complex.exp (σ * ζ * Complex.I) ^ 2 = Complex.exp (σ * ζ * Complex.I) * (-2 * Complex.I * Complex.sin (σ * ζ)) := by
    have h11 : Complex.exp (σ * ζ * Complex.I) * Complex.exp (-(σ * ζ) * Complex.I) = 1 := by rw [← Complex.exp_add]; simp
    rw [Complex.sin]
    linear_combination (-1) * h11 + (Complex.exp (σ * ζ * Complex.I) * Complex.exp (-(σ * ζ) * Complex.I) - Complex.exp (σ * ζ * Complex.I) ^ 2) * Complex.I_sq
  have h11 : ζ.re / 5 ≤ ‖Complex.sin (σ * ζ)‖ := by
    have h12 : ‖Complex.sin (σ * ζ)‖ = ‖Complex.sin ζ‖ := by
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;> simp
    rw [h12]
    refine (sin_ge_div (x := ζ.re) (by linarith) (by linarith)).trans ((?_ : _ ≤ (Complex.sin ζ).re).trans (Complex.re_le_norm _))
    rw [Complex.sin_eq, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.mul_im, mul_zero, zero_mul, add_zero, sub_zero, mul_one]
    exact le_mul_of_one_le_right (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three])) (Real.one_le_cosh _)
  rw [h10, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
  have h12 : 0 ≤ ζ.re / 5 := by linarith
  nlinarith [mul_le_mul h9 h11 h12 (norm_nonneg _)]

/-- the logarithm of the series at the angle `ζ`, for the sign `σ = ±1` -/
def lFs (α β : ℝ) (M N : ℕ) (σ : ℝ) (ζ : ℂ) : ℂ := Complex.log (Fs α β M (ν α β N) (Complex.exp (σ * ζ * Complex.I)))

lemma differentiableAt_Fs {M : ℕ} {ν : ℝ} {z : ℂ} (hz : 1 - z ^ 2 ≠ 0) : DifferentiableAt ℂ (Fs α β M ν) z := by
  refine .fun_sum fun m _ => ((differentiable_co m).1 z).mul ?_
  fun_prop (disch := exact pow_ne_zero _ hz)

lemma lFs_spec {C₀ : ℝ} (h : ∀ (M : ℕ) (ν σ : ℝ) (z : ℂ), 0 < σ → σ ≤ 1 → ‖z‖ ≤ 2 → 2 * σ ≤ ‖1 - z ^ 2‖ → C₀ * M ≤ ν * σ → 0 < ν →
    ‖Fs α β M ν z - 1‖ ≤ 1 / 2) {M N : ℕ} {s t : ℝ} (hν : 0 < ν α β N) (hs : 0 < s) (hs' : s ≤ 7 / 4) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hM : C₀ * M ≤ ν α β N * (s / 40)) {σ : ℝ} (hσ : |σ| = 1) {ζ : ℂ} (hζ : ζ ∈ ball (s * t : ℂ) (s / 4)) :
    ‖Fs α β M (ν α β N) (Complex.exp (σ * ζ * Complex.I)) - 1‖ ≤ 1 / 2 ∧ Fs α β M (ν α β N) (Complex.exp (σ * ζ * Complex.I)) ∈ Complex.slitPlane ∧
      DifferentiableAt ℂ (lFs α β M N σ) ζ ∧ ‖lFs α β M N σ ζ‖ ≤ 1 := by
  obtain ⟨h1, h2⟩ := region hs hs' ht hζ hσ
  have h3 := h M (ν α β N) (s / 40) _ (by positivity) (by linarith) h1 h2 hM hν
  have h4 : 1 - Complex.exp (σ * ζ * Complex.I) ^ 2 ≠ 0 := norm_pos_iff.1 (by linarith)
  have h5 : Fs α β M (ν α β N) (Complex.exp (σ * ζ * Complex.I)) ∈ Complex.slitPlane := by
    refine .inl ?_
    have := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3)).1
    rw [Complex.sub_re, Complex.one_re] at this; linarith
  refine ⟨h3, h5, .clog (DifferentiableAt.comp (g := Fs α β M (ν α β N)) ζ (differentiableAt_Fs h4) (by fun_prop)) h5, ?_⟩
  have h6 := Complex.norm_log_one_add_half_le_self h3
  rw [add_sub_cancel] at h6
  rw [lFs]; linarith

/-- For real angles, the two logarithms are conjugate to each other. -/
lemma lFs_real {M N : ℕ} {θ : ℝ} (h : Fs α β M (ν α β N) (z θ) ∈ Complex.slitPlane) :
    lFs α β M N 1 θ = Complex.log (Fs α β M (ν α β N) (z θ)) ∧ lFs α β M N (-1) θ = starRingEnd ℂ (Complex.log (Fs α β M (ν α β N) (z θ))) := by
  constructor
  · rw [lFs, z, Complex.ofReal_one, one_mul]
  · rw [← Complex.log_conj _ (Complex.mem_slitPlane_iff_arg.1 h).1, ← Fs_conj, lFs, z, ← Complex.exp_conj]
    congr 3; simp

/-- the correction to the angle -/
def Gs (α β : ℝ) (M N : ℕ) (ζ : ℂ) : ℂ := (lFs α β M N 1 ζ - lFs α β M N (-1) ζ) / (2 * Complex.I) / ν α β N

/-- the logarithm of the modulus of the series -/
def Hs (α β : ℝ) (M N : ℕ) (ζ : ℂ) : ℂ := (lFs α β M N 1 ζ + lFs α β M N (-1) ζ) / 2

/-- the first approximation to the angle -/
def us (α β : ℝ) (N : ℕ) (w : ℂ) : ℂ := (Real.pi * (w + 1 / 2) + χ α) / ν α β N

/-- Two angles are close if their points on the unit circle are close. -/
lemma abs_sub_le_of_exp {x y : ℝ} (h : |x - y| ≤ Real.pi) :
    |x - y| ≤ Real.pi / 2 * ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ := by
  have hπ := Real.pi_pos
  have h1 : ‖Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I)‖ = 2 * |Real.sin ((x - y) / 2)| := by
    rw [show Complex.exp (x * Complex.I) - Complex.exp (y * Complex.I) = Complex.exp (y * Complex.I) * (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) by
      rw [mul_sub, ← Complex.exp_add, mul_one]; congr 2; push_cast; ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, abs_two]
  have h2 := Real.mul_abs_le_abs_sin (x := (x - y) / 2) (by rw [abs_div, abs_two]; linarith)
  rw [abs_div, abs_two] at h2
  rw [h1]
  calc |x - y| = Real.pi * (2 / Real.pi * (|x - y| / 2)) := by field_simp
    _ ≤ Real.pi * |Real.sin ((x - y) / 2)| := by gcongr
    _ = _ := by ring

lemma norm_sub_polar_le {a b : ℂ} {g : ℝ} (hg : 0 < g) {φ ψ : ℝ} (ha : a = ‖a‖ * Complex.exp (φ * Complex.I)) (hb : b = ‖b‖ * Complex.exp (ψ * Complex.I)) :
    g * ‖b‖ * ‖Complex.exp (φ * Complex.I) - Complex.exp (ψ * Complex.I)‖ ≤ 2 * ‖a - g * b‖ := by
  have h1 : (g * ‖b‖ : ℝ) * (Complex.exp (φ * Complex.I) - Complex.exp (ψ * Complex.I)) =
      ((g * ‖b‖ - ‖a‖ : ℝ) : ℂ) * Complex.exp (φ * Complex.I) + (a - g * b) := by
    conv_rhs => rw [show a - g * b = ‖a‖ * Complex.exp (φ * Complex.I) - g * (‖b‖ * Complex.exp (ψ * Complex.I)) by rw [← ha, ← hb]]
    push_cast; ring
  have h2 : |g * ‖b‖ - ‖a‖| ≤ ‖a - g * b‖ := by
    have h3 : ‖(g * b : ℂ)‖ = g * ‖b‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hg.le]
    rw [← h3, norm_sub_rev]; exact abs_norm_sub_norm_le _ _
  calc _ = ‖((g * ‖b‖ : ℝ) : ℂ) * (Complex.exp (φ * Complex.I) - Complex.exp (ψ * Complex.I))‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    _ ≤ |g * ‖b‖ - ‖a‖| * 1 + ‖a - g * b‖ := by
        rw [h1]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs]
    _ ≤ _ := by linarith

/-- The approximation of `ν_N θ_j / (j + 1/2)` by an analytic function of the label `j` -/
def gθ (α β : ℝ) (M N m : ℕ) (w : ℂ) : ℂ := ν α β N * iter (Gs α β M N) (us α β N) m w / (w + 1 / 2)

/-- The approximation of `|F_N(θ_j)|` by an analytic function of the label `j` -/
def gF (α β : ℝ) (M N m : ℕ) (w : ℂ) : ℂ := g α β N * Complex.exp (Hs α β M N (iter (Gs α β M N) (us α β N) m w))

/-- The labels of size about `a` belong to angles of size about `s`, and there the series is close to one. -/
structure NodeScale (α β : ℝ) (M N : ℕ) (a s : ℝ) : Prop where
  N_pos : 1 ≤ N
  ν_pos : 0 < ν α β N
  a_large : 20 + 8 * |χ α| ≤ a
  a_le : 2 * a ≤ N
  s_pos : 0 < s
  νs : ν α β N * s = Real.pi * a
  g_mem : g α β N ∈ Set.Icc (1 / 2) (3 / 2)
  spec : ∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, ∀ σ : ℝ, |σ| = 1 → ∀ ζ ∈ ball (s * t : ℂ) (3 * (s / 6) / 2),
    ‖Fs α β M (ν α β N) (Complex.exp (σ * ζ * Complex.I)) - 1‖ ≤ 1 / 2 ∧ Fs α β M (ν α β N) (Complex.exp (σ * ζ * Complex.I)) ∈ Complex.slitPlane ∧
      DifferentiableAt ℂ (lFs α β M N σ) ζ ∧ ‖lFs α β M N σ ζ‖ ≤ 1

lemma exists_nodeScale (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, ∀ (M N : ℕ) (a : ℝ), C * (M + 1) ≤ a → 2 * a ≤ N →
    NodeScale α β M N a (Real.pi * a / ν α β N) := by
  obtain ⟨C₅, hC₅, hFs⟩ := exists_Fs_sub_one α β
  obtain ⟨C₆, hC₆, K₆, hg⟩ := exists_g_bound hα hβ
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have h3 := abs_nonneg (ρ α β)
  have h4 := abs_nonneg (χ α)
  have h5 : (0 : ℝ) ≤ K₆ := K₆.cast_nonneg
  refine ⟨20 + 6 * |ρ α β| + 14 * C₅ + 8 * |χ α| + K₆ + 2 * C₆, fun M N a ha haN => ?_⟩
  set C := 20 + 6 * |ρ α β| + 14 * C₅ + 8 * |χ α| + K₆ + 2 * C₆ with hC
  have hM : (0 : ℝ) ≤ M := M.cast_nonneg
  have hC0 : 0 ≤ C := by positivity
  have haC : C ≤ a := le_trans (by nlinarith) ha
  have hCM : 14 * C₅ * M ≤ a := le_trans (by nlinarith) ha
  have ha0 : 0 < a := by linarith
  obtain ⟨hN1, hg1⟩ := hg N (by exact_mod_cast (show (K₆ : ℝ) ≤ N by linarith))
  have hN0 : (0 : ℝ) < N := by linarith
  have hν : 0 < ν α β N := Jacobi.ν_pos hα hβ hN1
  have hνs : ν α β N * (Real.pi * a / ν α β N) = Real.pi * a := by field_simp
  refine ⟨hN1, hν, by linarith, haN, by positivity, hνs, ?_, fun t ht σ hσ ζ hζ => ?_⟩
  · have h6 : C₆ / N ≤ 1 / 2 := by rw [div_le_iff₀ hN0]; linarith
    have := abs_le.1 (hg1.trans h6); constructor <;> linarith
  · rw [show 3 * (Real.pi * a / ν α β N / 6) / 2 = Real.pi * a / ν α β N / 4 by ring] at hζ
    refine lFs_spec (s := Real.pi * a / ν α β N) hFs hν (by positivity) ?_ ht (by rw [← mul_div_assoc, hνs]; nlinarith) hσ hζ
    rw [div_le_iff₀ hν, ν]
    nlinarith [neg_abs_le (ρ α β)]

namespace NodeScale

variable {M N : ℕ} {a s t : ℝ} (h : NodeScale α β M N a s)

include h

lemma G_spec (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : DifferentiableOn ℂ (Gs α β M N) (ball (s * t) (3 * (s / 6) / 2)) ∧
    ∀ ζ ∈ ball (s * t : ℂ) (3 * (s / 6) / 2), ‖Gs α β M N ζ‖ ≤ 1 / ν α β N := by
  refine ⟨fun ζ hζ => (((h.spec t ht 1 abs_one ζ hζ).2.2.1.sub (h.spec t ht (-1) (by simp) ζ hζ).2.2.1).div_const _ |>.div_const _).differentiableWithinAt, fun ζ hζ => ?_⟩
  rw [Gs, norm_div, Complex.norm_real, Real.norm_of_nonneg h.ν_pos.le]
  refine div_le_div_of_nonneg_right ?_ h.ν_pos.le
  rw [norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, div_le_one two_pos]
  exact (norm_sub_le _ _).trans (by linarith [(h.spec t ht 1 abs_one ζ hζ).2.2.2, (h.spec t ht (-1) (by simp) ζ hζ).2.2.2])

lemma H_spec (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) : DifferentiableOn ℂ (fun ζ => Complex.exp (Hs α β M N ζ)) (ball (s * t) (3 * (s / 6) / 2)) ∧
    ∀ ζ ∈ ball (s * t : ℂ) (3 * (s / 6) / 2), ‖Complex.exp (Hs α β M N ζ)‖ ≤ 3 := by
  refine ⟨fun ζ hζ => (((h.spec t ht 1 abs_one ζ hζ).2.2.1.add (h.spec t ht (-1) (by simp) ζ hζ).2.2.1).div_const _).cexp.differentiableWithinAt, fun ζ hζ => ?_⟩
  refine (Complex.norm_exp_le_exp_norm _).trans ((Real.exp_le_exp.2 (?_ : _ ≤ (1 : ℝ))).trans (by linarith [Real.exp_one_lt_d9]))
  rw [Hs, norm_div, Complex.norm_ofNat, div_le_one two_pos]
  exact (norm_add_le _ _).trans (by linarith [(h.spec t ht 1 abs_one ζ hζ).2.2.2, (h.spec t ht (-1) (by simp) ζ hζ).2.2.2])

lemma u_spec {w : ℂ} (hw : w ∈ ball (a * t : ℂ) (a / 8)) : ‖us α β N w - s * t‖ + 1 / ν α β N < s / 6 := by
  have hν := h.ν_pos
  have hπ := Real.pi_gt_d2
  have ha := h.a_large
  have h4 := abs_nonneg (χ α)
  have hs : s = Real.pi * a / ν α β N := by rw [← h.νs]; field_simp
  rw [mem_ball, dist_eq_norm] at hw
  have h6 : us α β N w - s * t = (Real.pi * (w - a * t) + (Real.pi / 2 + χ α : ℝ)) / ν α β N := by
    have : (ν α β N : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    rw [us, hs]; push_cast; field_simp; ring
  have h7 : ‖(Real.pi * (w - a * t) + (Real.pi / 2 + χ α : ℝ) : ℂ)‖ ≤ Real.pi * (a / 8) + (Real.pi / 2 + |χ α|) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]; gcongr
    · rw [Complex.norm_real, Real.norm_eq_abs]
      exact (abs_add_le _ _).trans (by rw [abs_of_pos (by positivity)])
  rw [h6, norm_div, Complex.norm_real, Real.norm_of_nonneg hν.le, ← add_div, hs, div_div, div_lt_div_iff₀ hν (by positivity)]
  have h8 : 6 * (Real.pi * (a / 8) + (Real.pi / 2 + |χ α|) + 1) < Real.pi * a := by nlinarith
  calc _ ≤ (Real.pi * (a / 8) + (Real.pi / 2 + |χ α|) + 1) * (ν α β N * 6) := by gcongr
    _ = 6 * (Real.pi * (a / 8) + (Real.pi / 2 + |χ α|) + 1) * ν α β N := by ring
    _ < _ := mul_lt_mul_of_pos_right h8 hν

lemma iter_spec (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (m : ℕ) : DifferentiableOn ℂ (iter (Gs α β M N) (us α β N) m) (ball (a * t : ℂ) (a / 8)) ∧
    ∀ w ∈ ball (a * t : ℂ) (a / 8), iter (Gs α β M N) (us α β N) m w ∈ ball (s * t : ℂ) (s / 6) :=
  iter_mem (one_div_nonneg.2 h.ν_pos.le) (h.G_spec ht).1 (h.G_spec ht).2 (by unfold us; fun_prop) (fun _ hw => h.u_spec hw) m

lemma ball_sub (z₀ : ℂ) : ball z₀ (s / 6) ⊆ ball z₀ (3 * (s / 6) / 2) := ball_subset_ball (by linarith [h.s_pos])

lemma gF_spec (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (m : ℕ) : DifferentiableOn ℂ (gF α β M N m) (ball (a * t) (a / 8)) ∧
    ∀ w ∈ ball (a * t : ℂ) (a / 8), ‖gF α β M N m w‖ ≤ 5 := by
  obtain ⟨h1, h2⟩ := h.g_mem
  refine ⟨((h.H_spec ht).1.comp (h.iter_spec ht m).1 fun w hw => h.ball_sub _ ((h.iter_spec ht m).2 w hw)).const_mul _, fun w hw => ?_⟩
  rw [gF, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  calc _ ≤ 3 / 2 * 3 := mul_le_mul h2 ((h.H_spec ht).2 _ (h.ball_sub _ ((h.iter_spec ht m).2 w hw))) (norm_nonneg _) (by norm_num)
    _ ≤ _ := by norm_num

lemma gθ_spec (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (m : ℕ) : DifferentiableOn ℂ (gθ α β M N m) (ball (a * t) (a / 8)) ∧
    ∀ w ∈ ball (a * t : ℂ) (a / 8), ‖gθ α β M N m w‖ ≤ 10 := by
  have ha0 : 0 < a := by linarith [h.a_large, abs_nonneg (χ α)]
  have hs := h.s_pos
  have hν := h.ν_pos
  have hre (w : ℂ) (hw : w ∈ ball (a * t : ℂ) (a / 8)) : 3 * a / 8 ≤ (w + 1 / 2).re := by
    rw [mem_ball, dist_eq_norm] at hw
    have h6 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [show (w - a * t).re = w.re - a * t by simp] at h6
    rw [show (w + 1 / 2).re = w.re + 1 / 2 by simp]
    nlinarith [mul_le_mul_of_nonneg_left ht.1 ha0.le]
  refine ⟨(((h.iter_spec ht m).1.const_mul _).div (by fun_prop) fun w hw h => ?_), fun w hw => ?_⟩
  · have := hre w hw
    rw [h, Complex.zero_re] at this; linarith
  · have h6 := (h.iter_spec ht m).2 w hw
    rw [mem_ball, dist_eq_norm] at h6
    have h7 : ‖iter (Gs α β M N) (us α β N) m w‖ ≤ 7 / 6 * s := by
      have h8 : ‖(s * t : ℂ)‖ ≤ s := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg (by linarith [ht.1])]
        exact mul_le_of_le_one_right hs.le ht.2
      linarith [norm_le_norm_add_norm_sub (s * t : ℂ) (iter (Gs α β M N) (us α β N) m w), norm_sub_rev (s * t : ℂ) (iter (Gs α β M N) (us α β N) m w)]
    rw [gθ, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hν.le]
    calc _ ≤ ν α β N * (7 / 6 * s) / (3 * a / 8) := by
          gcongr; exact (hre w hw).trans (Complex.re_le_norm _)
      _ = 28 / 9 * Real.pi := by rw [mul_left_comm, h.νs]; field_simp; ring
      _ ≤ _ := by linarith [Real.pi_lt_d2]

lemma real_spec {θ : ℝ} (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (hθ : (θ : ℂ) ∈ ball (s * t : ℂ) (s / 6)) :
    1 / 2 ≤ ‖Fs α β M (ν α β N) (z θ)‖ ∧ |(Fs α β M (ν α β N) (z θ)).arg| ≤ 1 ∧
      Gs α β M N θ = ((Fs α β M (ν α β N) (z θ)).arg / ν α β N : ℝ) ∧ Complex.exp (Hs α β M N θ) = (‖Fs α β M (ν α β N) (z θ)‖ : ℝ) := by
  obtain ⟨h13, h14, -, h15⟩ := h.spec t ht 1 abs_one θ (h.ball_sub _ hθ)
  rw [show Complex.exp ((1 : ℝ) * θ * Complex.I) = z θ by rw [z, Complex.ofReal_one, one_mul]] at h13 h14
  obtain ⟨h16, h17⟩ := lFs_real h14
  set E := Fs α β M (ν α β N) (z θ)
  have h18 : 1 / 2 ≤ ‖E‖ := by
    have := norm_sub_norm_le (1 : ℂ) E
    rw [norm_one, norm_sub_rev] at this; linarith
  refine ⟨h18, ?_, ?_, ?_⟩
  · rw [← Complex.log_im, ← h16]; exact (Complex.abs_im_le_norm _).trans h15
  · rw [Gs, h16, h17, Complex.sub_conj, Complex.log_im]; push_cast; field_simp
  · rw [Hs, h16, h17, Complex.add_conj, Complex.log_re, show ((2 * Real.log ‖E‖ : ℝ) : ℂ) / 2 = (Real.log ‖E‖ : ℝ) by push_cast; ring,
      ← Complex.ofReal_exp, Real.exp_log (by linarith)]

/-- The values at the nodes -/
lemma values (hα : -1 < α) (hβ : -1 < β) {k : Fin N} (hk : a / 2 ≤ k) (hk' : k ≤ a) {C : ℝ} (hC : 0 < C)
    (hF : ‖F α β N (θ α β N k) - g α β N * Fs α β M (ν α β N) (z (θ α β N k))‖ ≤ g α β N * (C * (1 / 2) ^ M))
    (hφ : |argF N (α, β, θ α β N k)| < Real.pi / 2) (m : ℕ) :
    |ν α β N * θ α β N k / (k + 1 / 2) - (gθ α β M N m k).re| ≤ 3 * (1 / 2) ^ m + 2 * C * (1 / 2) ^ M ∧
    |‖F α β N (θ α β N k)‖ - (gF α β M N m k).re| ≤ 18 * (1 / 2) ^ m + 20 * C * (1 / 2) ^ M := by
  have hπ := Real.pi_gt_d2
  have hπ' := Real.pi_lt_d2
  have ha1 : 20 ≤ a := by linarith [h.a_large, abs_nonneg (χ α)]
  have ha0 : 0 < a := by linarith
  have hs := h.s_pos
  have hν := h.ν_pos
  obtain ⟨hg1, hg2⟩ := h.g_mem
  have hka : (k : ℝ) / a ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by rw [le_div_iff₀ ha0]; linarith, (div_le_one ha0).2 hk'⟩
  set t := (k : ℝ) / a
  have hat : a * t = k := by simp only [t]; field_simp
  set θ' := θ α β N k
  have hθ : θ' ∈ Set.Ioo 0 Real.pi := θ_mem hα hβ k
  have h11 : ν α β N * θ' = Real.pi * (k + 1 / 2) + χ α - argF N (α, β, θ') := by rw [argF_node hα hβ k]; ring
  have h12 : (θ' : ℂ) ∈ ball (s * t : ℂ) (s / 6) := by
    rw [mem_ball, dist_eq_norm, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      show θ' - s * t = (Real.pi / 2 + χ α - argF N (α, β, θ')) / ν α β N by
        rw [eq_div_iff hν.ne']; linear_combination h11 - t * h.νs - Real.pi * hat, abs_div, abs_of_pos hν, div_lt_div_iff₀ hν (by norm_num), mul_comm s, h.νs]
    have h13 : |Real.pi / 2 + χ α - argF N (α, β, θ')| ≤ Real.pi + |χ α| := by
      have := abs_le.1 (le_refl |χ α|); have := abs_lt.1 hφ
      rw [abs_le]; constructor <;> linarith
    nlinarith [h.a_large, abs_nonneg (χ α)]
  -- the series at the node
  obtain ⟨h18, h23, h19, h20⟩ := h.real_spec hka h12
  set E := Fs α β M (ν α β N) (z θ')
  set x : ℝ := (1 / 2) ^ m
  set y : ℝ := (1 / 2) ^ M
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hy' : 0 < C * y := by positivity
  have hgpos : 0 < g α β N := by linarith
  have h22 : |argF N (α, β, θ') - E.arg| ≤ 7 * (C * y) := by
    have h24 : |argF N (α, β, θ') - E.arg| ≤ Real.pi := by
      have := abs_lt.1 hφ; have := abs_le.1 h23
      rw [abs_le]; constructor <;> linarith
    have h25 := norm_sub_polar_le hgpos ((isArgF_argF h.N_pos).eq (α, β, θ') ⟨hα, hβ, hθ⟩) (Complex.norm_mul_exp_arg_mul_I E).symm
    have h26 : ‖Complex.exp (argF N (α, β, θ') * Complex.I) - Complex.exp (E.arg * Complex.I)‖ ≤ 4 * (C * y) := by
      refine le_of_mul_le_mul_left (h25.trans ((mul_le_mul_of_nonneg_left hF two_pos.le).trans ?_)) (show 0 < g α β N * ‖E‖ by positivity)
      have h27 : 0 ≤ g α β N * (C * y) := by positivity
      nlinarith
    calc _ ≤ Real.pi / 2 * (4 * (C * y)) := (abs_sub_le_of_exp h24).trans (by gcongr)
      _ ≤ _ := by nlinarith
  have h27 : ‖us α β N k - Gs α β M N θ' - θ'‖ ≤ 7 * (C * y) / ν α β N := by
    have hνC : (ν α β N : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
    have h28 : us α β N k - Gs α β M N θ' - θ' = ((argF N (α, β, θ') - E.arg) / ν α β N : ℝ) := by
      have h29 := congrArg (fun x : ℝ => (x : ℂ)) h11
      push_cast at h29
      rw [h19, us]; push_cast; field_simp
      linear_combination (-2) * h29
    rw [h28, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hν]
    exact div_le_div_of_nonneg_right h22 hν.le
  have hk0 : (k : ℂ) ∈ ball (a * t : ℂ) (a / 8) := by
    rw [← Complex.ofReal_mul, hat, Complex.ofReal_natCast]; exact mem_ball_self (by positivity)
  have h24 := iter_error (one_div_nonneg.2 hν.le) (h.G_spec hka).1 (h.G_spec hka).2 (h.u_spec hk0)
    (by rw [← mul_div_assoc, mul_one, div_le_div_iff₀ hν (by norm_num), mul_comm s, h.νs]; nlinarith) h12 h27 m
  have h28 := (h.iter_spec hka m).2 _ hk0
  have hgθ : gθ α β M N m k = ν α β N * iter (Gs α β M N) (us α β N) m k / (k + 1 / 2) := rfl
  have hgF : gF α β M N m k = g α β N * Complex.exp (Hs α β M N (iter (Gs α β M N) (us α β N) m k)) := rfl
  rw [hgθ, hgF]
  generalize iter (Gs α β M N) (us α β N) m (k : ℂ) = ζ at h24 h28 ⊢
  have h25 : ν α β N * ‖ζ - θ'‖ ≤ Real.pi * a / 3 * x + 14 * (C * y) := by
    calc _ ≤ ν α β N * (2 * (s / 6) * x + 2 * (7 * (C * y) / ν α β N)) := by gcongr
      _ = (ν α β N * s) / 3 * x + 14 * (C * y) := by field_simp; ring
      _ = _ := by rw [h.νs]
  have hk1 : 0 < (k : ℝ) + 1 / 2 := by linarith
  constructor
  · calc _ = |((ν α β N * (θ' - ζ) / ((k + 1 / 2 : ℝ) : ℂ) : ℂ)).re| := by
          congr 1
          rw [mul_sub, sub_div, Complex.sub_re]; congr 1
          · rw [← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_re]
          · push_cast; rfl
      _ ≤ ν α β N * ‖ζ - θ'‖ / (k + 1 / 2) := by
          refine (Complex.abs_re_le_norm _).trans (le_of_eq ?_)
          rw [norm_div, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hν.le, Real.norm_of_nonneg hk1.le, norm_sub_rev]
      _ ≤ (Real.pi * a / 3 * x + 14 * (C * y)) / (a / 2) := by gcongr; linarith
      _ = 2 * Real.pi / 3 * x + 28 / a * (C * y) := by field_simp; ring
      _ ≤ _ := by
          have h29 : 28 / a ≤ 2 := by rw [div_le_iff₀ ha0]; linarith
          nlinarith
  · have h30 : ‖Complex.exp (Hs α β M N ζ) - (‖E‖ : ℝ)‖ ≤ 36 / s * ‖ζ - θ'‖ := by
      have h31 := lip_of_bdd (R := s / 6) (by positivity) (h.H_spec hka).1 (h.H_spec hka).2 h12 h28
      rw [h20, show 3 / (s / 6 / 2) = 36 / s by field_simp; ring] at h31
      exact h31
    have h31 : 36 / s * ‖ζ - θ'‖ ≤ 12 * x + 9 * (C * y) := by
      have h32 : 36 / s * ‖ζ - θ'‖ = 36 / (Real.pi * a) * (ν α β N * ‖ζ - θ'‖) := by rw [← h.νs]; field_simp
      rw [h32]
      calc _ ≤ 36 / (Real.pi * a) * (Real.pi * a / 3 * x + 14 * (C * y)) := by gcongr
        _ = 12 * x + 504 / (Real.pi * a) * (C * y) := by field_simp; ring
        _ ≤ _ := by
          have h33 : 504 / (Real.pi * a) ≤ 9 := by rw [div_le_iff₀ (by positivity)]; nlinarith
          nlinarith
    calc _ = |(‖F α β N θ'‖ - g α β N * ‖E‖) - ((g α β N : ℂ) * (Complex.exp (Hs α β M N ζ) - (‖E‖ : ℝ))).re| := by
          rw [Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re, Complex.ofReal_re]; congr 1; ring
      _ ≤ g α β N * (C * y) + g α β N * (36 / s * ‖ζ - θ'‖) := by
          refine (abs_sub _ _).trans (add_le_add ?_ ?_)
          · refine le_trans ?_ hF
            rw [show g α β N * ‖E‖ = ‖(g α β N * E : ℂ)‖ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgpos.le]]
            exact abs_norm_sub_norm_le _ _
          · refine (Complex.abs_re_le_norm _).trans ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hgpos.le]; gcongr
      _ ≤ 3 / 2 * (C * y) + 3 / 2 * (12 * x + 9 * (C * y)) := by gcongr
      _ ≤ _ := by nlinarith

end NodeScale

end Jacobi
