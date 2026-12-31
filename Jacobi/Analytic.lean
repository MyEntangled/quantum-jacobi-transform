import Jacobi.Good

open Metric Finset

noncomputable section

namespace Jacobi

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)}

/-! ### Analytic functions with fixed-point arithmetic -/

/-- Integers that we can compute exactly -/
def GoodInt (S : Setting X) (y : ∀ i, X i → ℤ) : Prop :=
  ∃ C : ℕ, ∀ i, ∃ G : Set (X i → Fin 2), Reach (C * S.p i ^ 2) (S.F C i) (C * S.p i ^ 3) (C * S.p i ^ 2) G ∧
    Has G (y i) ∧ Small (C * S.p i) (y i)

lemma GoodInt.good {y : ∀ i, X i → ℤ} (h : GoodInt S y) (T : I → ℕ) : Good S D fun i x _ => y i x / 2 ^ T i :=
  .of_reach fun _ => h.imp fun C hC i => let ⟨G, h1, h2, h3⟩ := hC i
    ⟨fun _ => y i, G, T i, h1, fun _ _ => ⟨h2, h3, fun x _ => by rw [sub_self, abs_zero]; positivity⟩⟩

lemma GoodInt.map {y y' : ∀ i, X i → ℤ} (h : GoodInt S y) (h' : ∀ C, ∃ K, ∀ i, Small (C * S.p i) (y i) →
    Small (K * S.p i) (y' i) ∧ ∀ G, S.F K i ⊆ G → Has G (y i) → Calc G (K * S.p i ^ 2) (y' i)) : GoodInt S y' := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨K, hK⟩ := h' C
  refine ⟨C + 15 * K + 3, fun i => ?_⟩
  obtain ⟨G, h1, h2, h3⟩ := hC i
  obtain ⟨h4, h5⟩ := hK i h3
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by norm_num)
  obtain ⟨G', h6, h7, h8⟩ := h1.mono_left (W := (C + 15 * K + 3) * p ^ 2) (Nat.mul_le_mul_right _ (by omega))
    (S.mono (show C ≤ C + 15 * K + 3 by omega) i)
  obtain ⟨G'', h9, h10, h11⟩ := h6.keep (h5 G' ((S.mono (by omega) i).trans h8) (h2.mono h7)) (Nat.mul_le_mul_right _ (by omega)) h4
  exact ⟨G'', h9.le (by nlinarith) (by nlinarith), h11, h4.mono (Nat.mul_le_mul_right _ (by omega))⟩

namespace Good

variable {f g : ∀ i, X i → ℕ → ℝ} {u : ∀ i, X i → ℝ}

lemma approx_int (h : Good S D fun i x _ => u i x) (A : ℕ) :
    ∃ y, GoodInt S y ∧ ∀ i, ∀ x ∈ D i, |u i x - y i x / 2 ^ ((A + 1) * S.p i)| ≤ 1 / 2 ^ (A * S.p i) := by
  obtain ⟨C, hC⟩ := h (A + 1)
  choose z G h1 h2 using hC
  have h3 (i) := h2 i 0 (Nat.mul_pos (by omega) (S.one_le i))
  have h4 : GoodInt S fun i => z i 0 := ⟨C, fun i => ⟨G i, h1 i, (h3 i).1, (h3 i).2.1⟩⟩
  refine ⟨fun i x => z i 0 x / 2 ^ S.p i, h4.map fun C => ⟨C, fun i h => ⟨h.div_two_pow _, fun G _ h =>
    (h.div _).calc.mono (Nat.zero_le _)⟩⟩, fun i x hx => ?_⟩
  have h5 := (h3 i).2.2 x hx
  have h6 := abs_ediv_sub_le (z i 0 x) (S.p i)
  have h7 : (0 : ℝ) < 2 ^ ((A + 1) * S.p i) := by positivity
  have h8 : |(z i 0 x : ℝ) / 2 ^ ((A + 1 + 1) * S.p i) - (z i 0 x / 2 ^ S.p i : ℤ) / 2 ^ ((A + 1) * S.p i)| ≤ 1 / 2 ^ ((A + 1) * S.p i) := by
    rw [show (z i 0 x : ℝ) / 2 ^ ((A + 1 + 1) * S.p i) - (z i 0 x / 2 ^ S.p i : ℤ) / 2 ^ ((A + 1) * S.p i) =
      -((z i 0 x / 2 ^ S.p i : ℤ) - z i 0 x / 2 ^ S.p i) / 2 ^ ((A + 1) * S.p i) by
      rw [add_mul (A + 1) 1, one_mul, pow_add]; field_simp; ring, abs_div, abs_neg, abs_of_pos h7]
    exact div_le_div_of_nonneg_right h6 h7.le
  have h9 : (1 : ℝ) / 2 ^ ((A + 1) * S.p i) ≤ 1 / 2 ^ (A * S.p i + 1) := one_div_two_pow_le (by nlinarith [S.one_le i])
  rw [← one_div_two_pow_succ]
  exact (abs_sub_le _ _ _).trans (add_le_add (h5.trans h9) (h8.trans h9))

/-- The classes that belong to the values of a function -/
lemma ind {u : ∀ i, X i → ℤ} (h : Good S D fun i x _ => u i x) : Good S D fun i x m => if m = u i x then 1 else 0 := by
  refine .of_calc (J := Unit) (f := fun _ => _) (fun _ => h) fun A => ⟨2, fun C => ⟨10 * (C + A + 6) + 15, fun i y hy => ?_⟩⟩
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  obtain ⟨h1, h2⟩ := hy () 0 (show 0 < 2 * p by omega)
  obtain ⟨T, hT⟩ : ∃ T, 3 * p = T + 1 := ⟨3 * p - 1, by omega⟩
  set W := (C + A + 6) * p
  let t : ℕ → X i → ℤ := fun m x => (y () 0 x + (2 ^ T - m * 2 ^ (T + 1)) + (((0 : Fin 2) : ℕ) : ℤ)) / 2 ^ (T + 1)
  have hW : W = C * p + A * p + 6 * p := by simp only [W]; ring
  have h3 (m : ℕ) (hm : m ≤ A * p) : |(2 : ℤ) ^ T - m * 2 ^ (T + 1)| < 2 ^ (A * p + 4 * p) := by
    have h4 : ((m : ℤ) + 1) * 2 ^ (T + 1) ≤ 2 ^ (A * p + 4 * p) := by
      rw [show A * p + 4 * p = A * p + p + (T + 1) by omega, pow_add _ (A * p + p)]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc (m : ℤ) + 1 ≤ 2 ^ m := by exact_mod_cast Nat.lt_two_pow_self
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    have h5 : (0 : ℤ) < 2 ^ T := by positivity
    rw [pow_succ] at h4 ⊢
    rw [abs_lt]; constructor <;> nlinarith
  have h4 (m : ℕ) (hm : m ≤ A * p) : Small W (t m) := by
    refine Small.div_two_pow (z := fun x => y () 0 x + (2 ^ T - m * 2 ^ (T + 1)) + ((0 : Fin 2).val : ℤ)) (small_of_abs_lt fun x => ?_) _
    have h5 := abs_le_of_small (x := x) h1
    have h6 : (2 : ℤ) ^ (C * p) ≤ 2 ^ (C * p + A * p + 4 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h7 : (2 : ℤ) ^ (A * p + 4 * p) ≤ 2 ^ (C * p + A * p + 4 * p) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h8 : (2 : ℤ) * 2 ^ (C * p + A * p + 4 * p) ≤ 2 ^ W := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by omega)
    rw [Fin.val_zero, Nat.cast_zero, add_zero]
    exact (abs_add_le _ _).trans_lt (by linarith [h3 m hm])
  refine ⟨fun m x => 2 * 0 + ((digit (t (m + 1) x) W + digit (t m x) W : Fin 2).val : ℤ), 0, fun m hm => ⟨fun x => ?_, fun G hG h5 _ => ?_, fun x hx => ?_⟩⟩
  · have h5 : (2 : ℤ) ^ 1 ≤ 2 ^ ((10 * (C + A + 6) + 15) * p) := pow_le_pow_right₀ (by norm_num) (by nlinarith)
    dsimp only; omega
  · have hc := (S.const _ i).mono hG
    have h6 (m : ℕ) (hm : m ≤ A * p) : Comp G (5 * W + 7) {fun x => digit (t m x) W} :=
      ((Calc.add (w := W) hc (h1.mono (by omega)) (fun _ => by
          have := abs_lt.1 (h3 m hm)
          have h7 : (2 : ℤ) ^ (A * p + 4 * p) ≤ 2 ^ W := pow_le_pow_right₀ (by norm_num) (by omega)
          constructor <;> linarith) (h5 () 0 (by nlinarith)) (Has.const hc _) hc.1).div (T + 1)).comp_digit W
    obtain h7 := (h6 (m + 1) (by omega)).union (h6 m (by omega))
    refine ⟨_, (h7.trans (step_add (hc.mono Set.subset_union_left) (.inr (.inl rfl)) (.inr (.inr rfl)))).mono subset_rfl ?_ subset_rfl,
      Has.two_mul_add (Has.const (hc.mono Set.subset_union_left) 0) (.inr (.inr rfl))⟩
    calc 5 * W + 7 + (5 * W + 7) + 1 ≤ (10 * (C + A + 6) + 15) * p := by simp only [W]; nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  · have h5 : (y () 0 x + 2 ^ T) / 2 ^ (T + 1) = u i x := by
      refine ediv_eq_of_abs_le ?_
      have := h2 x hx
      rw [show (2 + 1) * p = T + 1 by omega] at this
      exact this.trans ((one_div_two_pow_le (a := 2) (by nlinarith)).trans (by norm_num))
    have h6 (m : ℕ) : t m x = u i x - m := by
      simp only [t]
      rw [show y () 0 x + (2 ^ T - m * 2 ^ (T + 1)) + ((0 : Fin 2).val : ℤ) = y () 0 x + 2 ^ T + (-m) * 2 ^ (T + 1) by
        rw [Fin.val_zero]; push_cast; ring, Int.add_mul_ediv_right _ _ (by positivity), h5]; ring
    have h7 : (digit (t (m + 1) x) W + digit (t m x) W : Fin 2) = if (m : ℤ) = u i x then 1 else 0 := by
      rw [digit_sign (h4 _ (by omega)), digit_sign (h4 _ (by omega)), h6, h6]
      push_cast
      split_ifs <;> first | rfl | omega
    dsimp only
    rw [h7, pow_zero, div_one]
    split_ifs <;> simp

/-- The class for a pair of classes -/
lemma pair {cl cl' : ∀ i, X i → ℕ} (h : Good S D fun i x m => if m = cl i x then 1 else 0)
    (h' : Good S D fun i x m => if m = cl' i x then 1 else 0) {c : ℕ} (hc : ∀ i, ∀ x ∈ D i, cl' i x < c) :
    Good S D fun i x m => if m = c * cl i x + cl' i x then 1 else 0 := by
  refine ((h.reindex (fun _ m => m / c) 1 fun i m => ?_).mul (h'.reindex (fun _ m => m % c) 1 fun i m => ?_)).congr fun i x hx m => ?_
  · have := Nat.div_le_self m c; omega
  · have := Nat.mod_le m c; omega
  · have h1 := hc i x hx
    have h2 : m = c * cl i x + cl' i x ↔ m / c = cl i x ∧ m % c = cl' i x := by
      refine ⟨fun h2 => ?_, fun ⟨h2, h3⟩ => by rw [← h2, ← h3, Nat.div_add_mod]⟩
      rw [h2, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1]
      exact ⟨rfl, rfl⟩
    simp only [h2, ite_and, mul_ite, mul_one, mul_zero]
    split_ifs <;> rfl

lemma le_two_pow_mul (B : ℕ) (i : I) : (B : ℝ) ≤ 2 ^ (B * S.p i) :=
  (show (B : ℝ) ≤ 2 ^ B by exact_mod_cast Nat.lt_two_pow_self.le).trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ (S.one_le i)))

/-- **Power series.** The function depends on the class, and it is analytic and bounded on a disk. -/
lemma analytic {cl : ∀ i, X i → ℕ} (hcl : Good S D fun i x m => if m = cl i x then 1 else 0) {C₀ : ℕ}
    (hcl' : ∀ i, ∀ x ∈ D i, cl i x < C₀ * S.p i) {φ : I → ℕ → ℂ → ℂ} {r : ℝ} {B : ℕ} (hr : 0 < r)
    (hφ : ∀ i, ∀ j < C₀ * S.p i, DifferentiableOn ℂ (φ i j) (ball 0 (2 * r)) ∧ ∀ z ∈ ball 0 (2 * r), ‖φ i j z‖ ≤ 2 ^ (B * S.p i))
    (hu : Good S D fun i x _ => u i x) (hu' : ∀ i, ∀ x ∈ D i, |u i x| ≤ r / 2) :
    Good S D fun i x _ => (φ i (cl i x) (u i x)).re := by
  set c : I → ℕ → ℕ → ℝ := fun i j m => (iteratedDeriv m (φ i j) 0 * r ^ m / m.factorial).re
  have hc (i) (j) (hj : j < C₀ * S.p i) (m : ℕ) : |c i j m| ≤ 2 ^ (B * S.p i) := by
    have h1 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m hr (f := φ i j) (c := 0) (C := 2 ^ (B * S.p i))
      ((hφ i j hj).1.diffContOnCl_ball (closedBall_subset_ball (by linarith)))
      fun z hz => (hφ i j hj).2 z (closedBall_subset_ball (by linarith) (sphere_subset_closedBall hz))
    refine (Complex.abs_re_le_norm _).trans ?_
    have h2 : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
    rw [norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, div_le_iff₀ h2]
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  have h1 : Good S D fun i x m => c i (cl i x) m * (u i x / r) ^ m :=
    (table hcl hcl' c fun A => ⟨B, fun i j hj m _ => hc i j hj m⟩).mul
    (pow (f := fun i x _ => u i x / r) ((hu.const_mul r⁻¹).congr fun _ _ _ _ => by ring) ⟨1 / 2, fun i x hx => by
      rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]; linarith [hu' i x hx]⟩)
  refine .of_approx fun A => ⟨_, h1.sum_range (fun i => (A + B + 1) * S.p i) (A + B + 1) fun _ => le_rfl, fun i m _ x hx => ?_⟩
  have hp := S.one_le i
  set M := (A + B + 1) * S.p i
  have h2 : ‖(u i x : ℂ)‖ ≤ r / 2 := by simpa using hu' i x hx
  have h3 := Complex.hasSum_re (Complex.hasSum_taylorSeries_on_ball (hφ i _ (hcl' i x hx)).1 (z := u i x) (mem_ball_zero_iff.2 (by linarith)))
  have h4 (n : ℕ) : (((n.factorial : ℂ)⁻¹ • ((u i x : ℂ) - 0) ^ n • iteratedDeriv n (φ i (cl i x)) 0)).re =
      c i (cl i x) n * (u i x / r) ^ n := by
    have h5 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    simp only [c]
    rw [← Complex.re_mul_ofReal, smul_eq_mul, smul_eq_mul]
    congr 1; push_cast; rw [sub_zero, div_pow]; field_simp
  simp only [h4] at h3
  have h5 (n : ℕ) : ‖c i (cl i x) n * (u i x / r) ^ n‖ ≤ 2 ^ (B * S.p i) * (1 / 2) ^ n := by
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact mul_le_mul (hc i _ (hcl' i x hx) n) (pow_le_pow_left₀ (by positivity) (by rw [div_le_iff₀ hr]; linarith [hu' i x hx]) _)
      (by positivity) (by positivity)
  have h6 := norm_sub_le_of_geometric_bound_of_hasSum (by norm_num) h5 h3 M
  rw [norm_sub_rev, Real.norm_eq_abs] at h6
  refine h6.trans ?_
  have h7 : (2 : ℝ) * 2 ^ (B * S.p i) ≤ 2 ^ (M - A * S.p i) := by
    rw [← pow_succ']
    exact pow_le_pow_right₀ one_le_two (by rw [show M = A * S.p i + (B * S.p i + S.p i) by simp only [M]; ring, Nat.add_sub_cancel_left]; omega)
  have h8 : M = M - A * S.p i + A * S.p i := (Nat.sub_add_cancel (Nat.mul_le_mul_right _ (by omega))).symm
  calc 2 ^ (B * S.p i) * (1 / 2) ^ M / (1 - 1 / 2) = 2 * 2 ^ (B * S.p i) / 2 ^ M := by rw [one_div_pow]; ring
    _ ≤ 2 ^ (M - A * S.p i) / 2 ^ M := div_le_div_of_nonneg_right h7 (by positivity)
    _ = 1 / 2 ^ (A * S.p i) := by rw [h8, Nat.add_sub_cancel, pow_add]; field_simp

/-- The function `e^{2πi u}` -/
lemma cos_sin (hu : Good S D fun i x _ => u i x) (w : ℂ) :
    Good S D fun i x _ => (w * Complex.exp (2 * Real.pi * Complex.I * u i x)).re := by
  refine .of_approx fun A => ?_
  obtain ⟨K, hK⟩ : ∃ K : ℕ, ‖w‖ * 7 ≤ 2 ^ K := ⟨⌈‖w‖ * 7⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  obtain ⟨y, h1, h2⟩ := hu.approx_int (A + K)
  set T : I → ℕ := fun i => (A + K + 1) * S.p i
  have hT (i) : T i - 1 + 1 = T i := Nat.sub_add_cancel (Nat.mul_pos (by omega) (S.one_le i))
  have h3 : GoodInt S fun i x => wrap (T i - 1) (y i x) := h1.map fun C => ⟨A + K + 1, fun i _ =>
    ⟨(small_wrap _ _).mono (Nat.sub_le _ _), fun G _ h => (h.wrap _).calc.mono (Nat.zero_le _)⟩⟩
  have h4 := (real 0).ind (S := S) (D := D) (u := fun _ _ => 0)
  refine ⟨_, analytic (D := D) (cl := fun _ _ => 0) (C₀ := 1) (φ := fun _ _ z => w * Complex.exp (2 * Real.pi * Complex.I * z)) (r := 1)
    (B := ⌈‖w‖ * Real.exp (4 * Real.pi)⌉₊) (by simpa using h4) (fun i _ _ => by simpa using Nat.lt_of_lt_of_le Nat.zero_lt_one (S.one_le i)) one_pos (fun i j _ => ⟨by fun_prop, fun z hz => ?_⟩)
    (h3.good T) fun i x _ => ?_, fun i m _ x hx => ?_⟩
  · refine le_trans ?_ ((Nat.le_ceil _).trans (le_two_pow_mul _ i))
    rw [norm_mul, Complex.norm_exp]
    have h5 := (Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.1 hz).le
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
    rw [show (2 * Real.pi * Complex.I * z).re = -(2 * Real.pi * z.im) by simp]
    nlinarith [Real.pi_pos, (abs_le.1 h5).1]
  · have h5 : (0 : ℝ) < 2 ^ (T i - 1) := by positivity
    obtain ⟨h6, h7⟩ := small_wrap (T i - 1) (y i) x
    have h6' : (-2 ^ (T i - 1) : ℝ) ≤ wrap (T i - 1) (y i x) := by exact_mod_cast h6
    have h7' : (wrap (T i - 1) (y i x) : ℝ) ≤ 2 ^ (T i - 1) := by exact_mod_cast h7.le
    rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ T i) (by positivity), show (2 : ℝ) ^ T i = 2 ^ (T i - 1) * 2 by rw [← pow_succ, hT],
      div_le_iff₀ (by positivity)]
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨n, hn⟩ : ∃ n : ℤ, wrap (T i - 1) (y i x) = y i x + n * 2 ^ T i := by
      refine ⟨-((y i x + 2 ^ (T i - 1)) / 2 ^ (T i - 1 + 1)), ?_⟩
      have := Int.emod_add_mul_ediv (y i x + 2 ^ (T i - 1)) (2 ^ (T i - 1 + 1))
      rw [hT] at this ⊢
      rw [wrap, hT]; linear_combination this
    have h5 : (0 : ℝ) < 2 ^ T i := by positivity
    rw [show Complex.exp (2 * Real.pi * Complex.I * ((wrap (T i - 1) (y i x) / 2 ^ T i : ℝ) : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((y i x / 2 ^ T i : ℝ) : ℂ)) from Complex.exp_eq_exp_iff_exists_int.2 ⟨n, by
        rw [hn]; push_cast; field_simp⟩, ← Complex.sub_re, ← mul_sub]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, show Complex.exp (2 * Real.pi * Complex.I * u i x) - Complex.exp (2 * Real.pi * Complex.I * ((y i x / 2 ^ T i : ℝ) : ℂ)) =
      Complex.exp (((2 * Real.pi * (y i x / 2 ^ T i) : ℝ) : ℂ) * Complex.I) * (Complex.exp (Complex.I * ((2 * Real.pi * (u i x - y i x / 2 ^ T i) : ℝ) : ℂ)) - 1) by
      rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; congr 2 <;> ring, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    refine (mul_le_mul_of_nonneg_left Real.norm_exp_I_mul_ofReal_sub_one_le (norm_nonneg _)).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
    calc ‖w‖ * (2 * Real.pi * |u i x - y i x / 2 ^ T i|) ≤ ‖w‖ * (7 * (1 / 2 ^ ((A + K) * S.p i))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul (by linarith [Real.pi_lt_d2]) (h2 i x hx) (abs_nonneg _) (by norm_num)) (norm_nonneg _)
      _ = ‖w‖ * 7 * (1 / 2 ^ ((A + K) * S.p i)) := by ring
      _ ≤ 2 ^ (K * S.p i) * (1 / 2 ^ ((A + K) * S.p i)) := mul_le_mul_of_nonneg_right (hK.trans (pow_le_pow_right₀ (by norm_num)
          (Nat.le_mul_of_pos_right _ (S.one_le i)))) (by positivity)
      _ = _ := by rw [add_mul, pow_add]; field_simp

/-- **Analytic functions** near an interval, which can depend on the class -/
lemma comp {cl : ∀ i, X i → ℕ} (hcl : Good S D fun i x m => if m = cl i x then 1 else 0) {C₀ : ℕ}
    (hcl' : ∀ i, ∀ x ∈ D i, cl i x < C₀ * S.p i) {φ : I → ℕ → ℂ → ℂ} {a b r : ℝ} {B : ℕ} (hr : 0 < r)
    (hφ : ∀ i, ∀ j < C₀ * S.p i, ∀ t ∈ Set.Icc a b, DifferentiableOn ℂ (φ i j) (ball t r) ∧ ∀ z ∈ ball (t : ℂ) r, ‖φ i j z‖ ≤ 2 ^ (B * S.p i))
    (hu : Good S D fun i x _ => u i x) (hu' : ∀ i, ∀ x ∈ D i, u i x ∈ Set.Icc a b) :
    Good S D fun i x _ => (φ i (cl i x) (u i x)).re := by
  classical
  refine .of_approx fun A => ?_
  set K := B
  set v : ∀ i, X i → ℝ := fun i x => 4 / r * (u i x - a) + 1
  have hv : Good S D fun i x _ => v i x := ((hu.sub (real a)).const_mul (4 / r)).add (real 1)
  obtain ⟨y, h1, h2⟩ := hv.approx_int (A + K + 1)
  set T : I → ℕ := fun i => (A + K + 1 + 1) * S.p i
  have h3 : GoodInt S fun i x => y i x / 2 ^ T i := h1.map fun C => ⟨C, fun i h => ⟨h.div_two_pow _, fun G _ h =>
    (h.div _).calc.mono (Nat.zero_le _)⟩⟩
  have h3' : Good S D fun i x _ => (y i x / 2 ^ T i : ℤ) := (h3.good fun _ => 0).congr fun i x _ m => by simp
  obtain ⟨N, hN⟩ : ∃ N : ℕ, 4 / r * (b - a) + 2 ≤ N := ⟨_, Nat.le_ceil _⟩
  have h4 (i) (x) (hx : x ∈ D i) : |v i x - y i x / 2 ^ T i| ≤ 1 / 2 := (h2 i x hx).trans
    ((one_div_two_pow_le (a := 1) (by nlinarith [S.one_le i])).trans (by norm_num))
  have h5 (i) (x) (hx : x ∈ D i) : 1 ≤ v i x ∧ v i x ≤ N - 1 := by
    obtain ⟨h6, h7⟩ := hu' i x hx
    have h8 : 0 ≤ 4 / r := by positivity
    simp only [v]; constructor <;> nlinarith
  have h6 (i) (x) : ((y i x / 2 ^ T i : ℤ) : ℝ) ≤ y i x / 2 ^ T i ∧ (y i x : ℝ) / 2 ^ T i < (y i x / 2 ^ T i : ℤ) + 1 := by
    have h7 : (0 : ℤ) < 2 ^ T i := by positivity
    have h8 : (0 : ℝ) < 2 ^ T i := by positivity
    rw [le_div_iff₀ h8, div_lt_iff₀ h8]
    exact ⟨by exact_mod_cast Int.ediv_mul_le _ h7.ne', by exact_mod_cast Int.lt_ediv_add_one_mul_self _ h7⟩
  have h7 (i) (x) (hx : x ∈ D i) : ∃ c : ℕ, y i x / 2 ^ T i = (c : ℤ) ∧ c < N := by
    have h8 := abs_le.1 (h4 i x hx)
    have h9 := h5 i x hx
    have h10 : (-1 : ℝ) < (y i x / 2 ^ T i : ℤ) := by linarith [(h6 i x).2]
    have h11 : ((y i x / 2 ^ T i : ℤ) : ℝ) < N := by linarith [(h6 i x).1]
    have h12 : (0 : ℤ) ≤ y i x / 2 ^ T i := by have : (-1 : ℤ) < y i x / 2 ^ T i := by exact_mod_cast h10
                                               omega
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le h12
    exact ⟨c, hc, by rw [hc] at h11; exact_mod_cast h11⟩
  set cl' : ∀ i, X i → ℕ := fun i x => (y i x / 2 ^ T i).toNat
  have h8 (i) (x) (hx : x ∈ D i) : ((cl' i x : ℕ) : ℤ) = y i x / 2 ^ T i ∧ cl' i x < N := by
    obtain ⟨c, hc, hc'⟩ := h7 i x hx
    simp only [cl', hc, Int.toNat_natCast, hc', and_self]
  have h9 : Good S D fun i x m => if m = N * cl i x + cl' i x then 1 else 0 :=
    pair hcl (h3'.ind.congr fun i x hx m => by rw [← (h8 i x hx).1]; simp only [Nat.cast_inj]) fun i x hx => (h8 i x hx).2
  set ψ : ℕ → ℂ → ℂ := fun c w => ((a + r / 4 * (c - 1 / 2) : ℝ) : ℂ) + (r / 4 : ℝ) * w
  refine ⟨_, analytic (D := D) h9 (C₀ := N * C₀) (r := 1) (B := B) (φ := fun i j w =>
    if ∃ t ∈ Set.Icc a b, |t - (a + r / 4 * ((j % N : ℕ) - 1 / 2))| ≤ r / 4 then φ i (j / N) (ψ (j % N) w) else 0)
    (fun i x hx => ?_) one_pos (fun i j hj => ?_)
    (u := fun i x => y i x / 2 ^ T i - (y i x / 2 ^ T i : ℤ) - 1 / 2) (((h1.good T).sub h3').sub (real _)) fun i x hx => ?_, fun i m _ x hx => ?_⟩
  · have := hcl' i x hx; have := (h8 i x hx).2; nlinarith
  · have hj' : j / N < C₀ * S.p i := Nat.div_lt_of_lt_mul (by rw [← mul_assoc]; exact hj)
    by_cases h10 : ∃ t ∈ Set.Icc a b, |t - (a + r / 4 * ((j % N : ℕ) - 1 / 2))| ≤ r / 4
    · simp only [h10, ite_true]
      obtain ⟨t, ht, h11⟩ := h10
      have h12 : Set.MapsTo (ψ (j % N)) (ball 0 (2 * 1)) (ball (t : ℂ) r) := fun w hw => by
        rw [mem_ball_zero_iff] at hw
        rw [mem_ball_iff_norm, show ψ (j % N) w - t = -((t - (a + r / 4 * ((j % N : ℕ) - 1 / 2)) : ℝ) : ℂ) + (r / 4 : ℝ) * w by
          simp only [ψ]; push_cast; ring]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_neg, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show 0 < r / 4 by positivity)]
        nlinarith
      exact ⟨(hφ i _ hj' t ht).1.comp (by fun_prop) h12, fun w hw => (hφ i _ hj' t ht).2 _ (h12 hw)⟩
    · simp only [h10, ite_false]
      exact ⟨differentiableOn_const _, fun _ _ => by simp⟩
  · have := h6 i x; rw [abs_le]; constructor <;> linarith
  · obtain ⟨h10, h11⟩ := h8 i x hx
    have hN' : 0 < N := by omega
    have h12 : (N * cl i x + cl' i x) / N = cl i x ∧ (N * cl i x + cl' i x) % N = cl' i x := by
      rw [Nat.mul_add_div hN', Nat.mul_add_mod, Nat.div_eq_of_lt h11, Nat.mod_eq_of_lt h11]; exact ⟨rfl, rfl⟩
    have h13 : ((cl' i x : ℕ) : ℝ) = (y i x / 2 ^ T i : ℤ) := by exact_mod_cast h10
    have h14 := h6 i x
    have h15 := abs_le.1 (h4 i x hx)
    have h16 : u i x = a + r / 4 * (v i x - 1) := by simp only [v]; field_simp; ring
    have h17 : ∃ t ∈ Set.Icc a b, |t - (a + r / 4 * ((cl' i x : ℕ) - 1 / 2))| ≤ r / 4 := by
      refine ⟨u i x, hu' i x hx, ?_⟩
      rw [h16, h13, show a + r / 4 * (v i x - 1) - (a + r / 4 * ((y i x / 2 ^ T i : ℤ) - 1 / 2)) = r / 4 * (v i x - 1 / 2 - (y i x / 2 ^ T i : ℤ)) by ring,
        abs_mul, abs_of_pos (show 0 < r / 4 by positivity)]
      refine mul_le_of_le_one_right (by positivity) (abs_le.2 ⟨?_, ?_⟩) <;> linarith
    simp only [h12, h17, ite_true]
    set ũ : ℝ := a + r / 4 * (y i x / 2 ^ T i - 1)
    rw [show ψ (cl' i x) ((y i x / 2 ^ T i - (y i x / 2 ^ T i : ℤ) - 1 / 2 : ℝ) : ℂ) = ũ by simp only [ψ, ũ, h13]; push_cast; ring, ← Complex.sub_re]
    refine (Complex.abs_re_le_norm _).trans ?_
    obtain ⟨h18, h19⟩ := hφ i _ (hcl' i x hx) _ (hu' i x hx)
    have h20 : dist (ũ : ℂ) (u i x) ≤ r / 4 * (1 / 2 ^ ((A + K + 1) * S.p i)) := by
      rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, h16, show ũ - (a + r / 4 * (v i x - 1)) = -(r / 4 * (v i x - y i x / 2 ^ T i)) by
        simp only [ũ]; ring, abs_neg, abs_mul, abs_of_pos (show 0 < r / 4 by positivity)]
      exact mul_le_mul_of_nonneg_left (h2 i x hx) (by positivity)
    have h21 : (1 : ℝ) / 2 ^ ((A + K + 1) * S.p i) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have h22 : dist (φ i (cl i x) (ũ : ℂ)) (φ i (cl i x) (u i x)) ≤ 2 * 2 ^ (B * S.p i) / r * dist (ũ : ℂ) (u i x) :=
      Complex.dist_le_div_mul_dist_of_mapsTo_ball h18 (fun z hz => by
        rw [mem_closedBall, dist_eq_norm]
        exact (norm_sub_le _ _).trans (by linarith [h19 z hz, h19 _ (mem_ball_self hr)])) (mem_ball.2 (h20.trans_lt (by nlinarith)))
    rw [← dist_eq_norm, dist_comm]
    calc _ ≤ 2 * 2 ^ (B * S.p i) / r * (r / 4 * (1 / 2 ^ ((A + K + 1) * S.p i))) := h22.trans (mul_le_mul_of_nonneg_left h20 (by positivity))
      _ = 2 ^ (B * S.p i) / 2 * (1 / 2 ^ ((A + K + 1) * S.p i)) := by field_simp; ring
      _ ≤ 2 ^ (K * S.p i) * (1 / 2 ^ ((A + K + 1) * S.p i)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : (0 : ℝ) ≤ 2 ^ (B * S.p i) := by positivity
        linarith
      _ = 1 / 2 ^ ((A + 1) * S.p i) := by rw [show (A + K + 1) * S.p i = K * S.p i + (A + 1) * S.p i by ring, pow_add]; field_simp
      _ ≤ _ := one_div_two_pow_le (Nat.mul_le_mul_right _ (by omega))

end Good

end Jacobi
