import Jacobi.Defs

open Polynomial Set MeasureTheory

noncomputable section

namespace Jacobi

variable {α β : ℝ}

/-! ### The weight -/

lemma w_pos {x : ℝ} (hx : x ∈ Ioo (-1) 1) : 0 < w α β x :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [hx.2]) _) (Real.rpow_pos_of_pos (by linarith [hx.1]) _)

lemma w_neg (x : ℝ) : w α β (-x) = w β α x := by simp [w, sub_eq_add_neg, mul_comm]

lemma w_succ {x : ℝ} (hx : x ∈ Ioo (-1) 1) : w (α + 1) (β + 1) x = (1 - x ^ 2) * w α β x := by
  rw [w, w, Real.rpow_add_one (by linarith [hx.2]), Real.rpow_add_one (by linarith [hx.1])]; ring

lemma hasDerivAt_w {x : ℝ} (hx : x ∈ Ioo (-1) 1) :
    HasDerivAt (w (α + 1) (β + 1)) (w α β x * (β - α - (α + β + 2) * x)) x := by
  have h1 : 1 - x ≠ 0 := by linarith [hx.2]
  have h2 : 1 + x ≠ 0 := by linarith [hx.1]
  refine ((((hasDerivAt_id x).const_sub 1).rpow_const (p := α + 1) (.inl h1)).mul
    (((hasDerivAt_id x).const_add 1).rpow_const (p := β + 1) (.inl h2))).congr_deriv ?_
  simp only [id, w, add_sub_cancel_right, Real.rpow_add_one h1, Real.rpow_add_one h2]; ring

lemma continuous_w (hα : -1 < α) (hβ : -1 < β) : Continuous (w (α + 1) (β + 1)) :=
  ((continuous_const.sub continuous_id).rpow_const fun _ => .inr (by linarith)).mul
    ((continuous_const.add continuous_id).rpow_const fun _ => .inr (by linarith))

lemma intervalIntegrable_w (hα : -1 < α) (hβ : -1 < β) :
    IntervalIntegrable (w α β) volume (-1) 1 := by
  have key : ∀ {α β : ℝ}, -1 < β → IntervalIntegrable (w α β) volume (-1) 0 := fun {α β} hβ => by
    have h : IntervalIntegrable (fun x : ℝ => (1 + x) ^ β) volume (-1) 0 := by
      simpa [add_comm] using
        (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) hβ).comp_add_right 1
    refine h.continuousOn_mul fun x hx => ContinuousAt.continuousWithinAt ?_
    rw [uIcc_of_le (by norm_num)] at hx
    exact (continuousAt_const.sub continuousAt_id).rpow_const
      (.inl (show (1 : ℝ) - x ≠ 0 by linarith [hx.2]))
  refine (key hβ).trans ?_
  simpa [w_neg] using ((IntervalIntegrable.iff_comp_neg (by finiteness)).1 (key (β := α) hα)).symm

lemma intervalIntegrable_eval (hα : -1 < α) (hβ : -1 < β) (f : ℝ[X]) :
    IntervalIntegrable (fun x => f.eval x * w α β x) volume (-1) 1 :=
  (intervalIntegrable_w hα hβ).continuousOn_mul f.continuous.continuousOn

/-! ### Integrals of polynomials against the weight -/

/-- The integral `∫ f w` of a polynomial `f` over `[-1, 1]`. -/
def Int (α β : ℝ) (f : ℝ[X]) : ℝ := ∫ x in (-1)..1, f.eval x * w α β x

lemma Int_add (hα : -1 < α) (hβ : -1 < β) (f g : ℝ[X]) :
    Int α β (f + g) = Int α β f + Int α β g := by
  simp only [Int, eval_add, add_mul]
  exact intervalIntegral.integral_add (intervalIntegrable_eval hα hβ f)
    (intervalIntegrable_eval hα hβ g)

lemma Int_C_mul (a : ℝ) (f : ℝ[X]) : Int α β (C a * f) = a * Int α β f := by
  simp [Int, mul_assoc]

/-- The operator with `w · (D f) = (w (1 - x²) f)'`. -/
def D (α β : ℝ) (f : ℝ[X]) : ℝ[X] :=
  (1 - X ^ 2) * derivative f + (C (β - α) - C (α + β + 2) * X) * f

lemma hasDerivAt_D {x : ℝ} (hx : x ∈ Ioo (-1) 1) (f : ℝ[X]) :
    HasDerivAt (fun x => w (α + 1) (β + 1) x * f.eval x) ((D α β f).eval x * w α β x) x := by
  refine ((hasDerivAt_w hx).mul (f.hasDerivAt x)).congr_deriv ?_
  simp only [w_succ hx, D, eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C]; ring

lemma Int_D (hα : -1 < α) (hβ : -1 < β) (f : ℝ[X]) : Int α β (D α β f) = 0 := by
  rw [Int, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
    ((continuous_w hα hβ).mul f.continuous).continuousOn (fun x hx => hasDerivAt_D hx f)
    (intervalIntegrable_eval hα hβ _)]
  simp [w, Real.zero_rpow (by linarith : α + 1 ≠ 0), Real.zero_rpow (by linarith : β + 1 ≠ 0)]

/-- Partial integration. -/
lemma Int_D_mul (hα : -1 < α) (hβ : -1 < β) (f g : ℝ[X]) :
    Int α β (D α β f * g) = -Int (α + 1) (β + 1) (f * derivative g) := by
  have h : Int (α + 1) (β + 1) (f * derivative g) = Int α β ((1 - X ^ 2) * (f * derivative g)) :=
    intervalIntegral.integral_congr_Ioo_of_le (by norm_num) fun x hx => by
      simp only [w_succ hx, eval_mul, eval_sub, eval_one, eval_pow, eval_X]; ring
  have h' : D α β (f * g) = D α β f * g + (1 - X ^ 2) * (f * derivative g) := by
    simp only [D, derivative_mul]; ring
  have := Int_D hα hβ (f * g)
  rw [h', Int_add hα hβ] at this
  linarith

lemma Int_one (hα : -1 < α) (hβ : -1 < β) : Int α β 1 = h α β 0 := by
  have h1 : ((∫ t in (0 : ℝ)..1, t ^ β * (1 - t) ^ α : ℝ) : ℂ) =
      Complex.betaIntegral (β + 1 : ℝ) (α + 1 : ℝ) := by
    rw [Complex.betaIntegral, ← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp [Complex.ofReal_cpow ht.1, Complex.ofReal_cpow (sub_nonneg.2 ht.2)]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simpa using by linarith)
    (by simpa using by linarith), Complex.Gamma_ofReal, Complex.Gamma_ofReal, ← Complex.ofReal_add,
    Complex.Gamma_ofReal] at h1
  norm_cast at h1
  have h2 : ∫ t in (0 : ℝ)..1, w α β (2 * t + -1) = 2⁻¹ * ∫ x in (-1)..1, w α β x := by
    rw [intervalIntegral.integral_comp_mul_add _ two_ne_zero]; norm_num
  have h3 : ∫ x in (0 : ℝ)..1, w α β (2 * x + -1) = 2 ^ (α + β) * ∫ t in (0 : ℝ)..1, t ^ β * (1 - t) ^ α := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [w]
    rw [show 1 - (2 * t + -1) = 2 * (1 - t) by ring, show 1 + (2 * t + -1) = 2 * t by ring,
      Real.mul_rpow two_pos.le (sub_nonneg.2 ht.2), Real.mul_rpow two_pos.le ht.1,
      Real.rpow_add two_pos]
    ring
  simp only [Int, eval_one, one_mul, h, ρ]
  rw [show ∫ x in (-1)..1, w α β x = 2 * (2⁻¹ * ∫ x in (-1)..1, w α β x) by ring, ← h2, h3, h1,
    show 2 * ((α + β + 1) / 2) = α + β + 1 by ring, Real.rpow_add_one two_ne_zero]
  simp only [CharP.cast_eq_zero, zero_add, Nat.factorial_zero, Nat.cast_one, ite_true, one_mul]
  rw [show α + β + 1 + 1 = β + 1 + (α + 1) by ring]
  ring

/-! ### The classical Jacobi polynomials -/

/-- The Jacobi polynomial `P_k^(α,β)`, defined by Rodrigues' formula
`-2k w P_k^(α,β) = (w (1 - x²) P_{k-1}^(α+1,β+1))'`. -/
def P : ℕ → ℝ → ℝ → ℝ[X]
  | 0, _, _ => 1
  | k + 1, α, β => C ((-1 : ℝ) / (2 * (k + 1))) * D α β (P k (α + 1) (β + 1))

lemma natDegree_D_le {f : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n) : (D α β f).natDegree ≤ n + 1 := by
  have h1 : (derivative f).natDegree ≤ n - 1 := (natDegree_derivative_le f).trans (by omega)
  rw [D]
  rcases n with _ | n
  · rw [eq_C_of_natDegree_le_zero hf]
    simp only [derivative_C, mul_zero, zero_add]
    compute_degree
  · refine natDegree_add_le_of_degree_le ((natDegree_mul_le_of_le (m := 2) (n := n) ?_ h1).trans
      (by omega)) ((natDegree_mul_le_of_le (m := 1) ?_ hf).trans (by omega)) <;> compute_degree

lemma coeff_D {f : ℝ[X]} {n : ℕ} (hf : f.natDegree ≤ n) :
    (D α β f).coeff (n + 1) = -(n + α + β + 2) * f.coeff n := by
  have h1 : f.coeff (n + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  have h2 : f.coeff (n + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
  rw [D, sub_mul, one_mul, sub_mul, mul_assoc, coeff_add, coeff_sub, coeff_sub, coeff_C_mul,
    coeff_C_mul, coeff_X_mul, coeff_derivative, h1, h2]
  rcases n with _ | n
  · simp [coeff_X_pow_mul']; ring
  · rw [show n + 1 + 1 = n + 2 from rfl, coeff_X_pow_mul, coeff_derivative]; push_cast; ring

lemma natDegree_P_le (k : ℕ) (α β : ℝ) : (P k α β).natDegree ≤ k := by
  induction k generalizing α β with
  | zero => simp [P]
  | succ k ih => exact (natDegree_C_mul_le _ _).trans (natDegree_D_le (ih _ _))

lemma coeff_P_succ (k : ℕ) (α β : ℝ) : (P (k + 1) α β).coeff (k + 1) =
    (k + α + β + 2) / (2 * (k + 1)) * (P k (α + 1) (β + 1)).coeff k := by
  rw [P, coeff_C_mul, coeff_D (natDegree_P_le _ _ _)]; ring

lemma coeff_P_pos (k : ℕ) (hα : -1 < α) (hβ : -1 < β) : 0 < (P k α β).coeff k := by
  induction k generalizing α β with
  | zero => simp [P]
  | succ k ih =>
    rw [coeff_P_succ]
    exact mul_pos (div_pos (by linarith [k.cast_nonneg (α := ℝ)]) (by positivity))
      (ih (by linarith) (by linarith))

lemma natDegree_P (k : ℕ) (hα : -1 < α) (hβ : -1 < β) : (P k α β).natDegree = k :=
  (natDegree_P_le k α β).antisymm (le_natDegree_of_ne_zero (coeff_P_pos k hα hβ).ne')

/-- `P_k` is orthogonal to all polynomials of lower degree. -/
lemma Int_P_mul (k : ℕ) (hα : -1 < α) (hβ : -1 < β) {q : ℝ[X]} (hq : q.natDegree ≤ k) :
    Int α β (P k α β * q) = q.coeff k * (Int (α + k) (β + k) 1 / 2 ^ k) := by
  induction k generalizing α β q with
  | zero => rw [eq_C_of_natDegree_le_zero hq, P, mul_comm, Int_C_mul]; simp
  | succ k ih =>
    rw [P, mul_assoc, Int_C_mul, Int_D_mul hα hβ, ih (by linarith) (by linarith)
      ((natDegree_derivative_le q).trans (by omega)), coeff_derivative, Nat.cast_succ,
      show α + 1 + k = α + (k + 1) by ring, show β + 1 + k = β + (k + 1) by ring, pow_succ]
    field_simp

lemma h_succ (k : ℕ) (hα : -1 < α) (hβ : -1 < β) :
    h α β (k + 1) = (k + α + β + 2) / (4 * (k + 1)) * h (α + 1) (β + 1) k := by
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : (2 : ℝ) ^ (α + 1 + (β + 1) + 1) = 4 * 2 ^ (α + β + 1) := by
    rw [show α + 1 + (β + 1) + 1 = α + β + 1 + (2 : ℕ) by push_cast; ring,
      Real.rpow_add_natCast two_ne_zero]; ring
  have h2 : Real.Gamma (k + (α + β + 2) + 1) = (k + (α + β + 2)) * Real.Gamma (k + (α + β + 2)) :=
    Real.Gamma_add_one (by linarith)
  have h3 : 0 < Real.Gamma (k + (α + β + 2)) := Real.Gamma_pos_of_pos (by linarith)
  have h4 : (k : ℝ) + (α + β + 2) ≠ 0 := by linarith
  have h5 : (k : ℝ) + 1 + (α + β + 1) / 2 ≠ 0 := by linarith
  have h6 : (k.factorial : ℝ) ≠ 0 := by positivity
  simp only [h, ρ, ν, mul_div_cancel₀ _ (two_ne_zero (α := ℝ)), h1, Nat.factorial_succ,
    ite_eq_right k.succ_ne_zero]
  push_cast
  rw [show (k : ℝ) + 1 + (α + β + 1) = k + (α + β + 2) by ring,
    show (k : ℝ) + 1 + α + 1 = k + (α + 1) + 1 by ring,
    show (k : ℝ) + 1 + β + 1 = k + (β + 1) + 1 by ring]
  rcases k with _ | k
  · simp at *
    rw [show α + 1 + (β + 1) + 1 + 1 = α + β + 2 + 1 + 1 by ring,
      Real.Gamma_add_one (s := α + β + 2 + 1) (by linarith), h2]
    field_simp
    ring
  · rw [ite_eq_right k.succ_ne_zero, show ((k + 1 : ℕ) : ℝ) + (α + 1 + (β + 1) + 1) =
      (k + 1 : ℕ) + (α + β + 2) + 1 by ring, h2, show ((k + 1 : ℕ) : ℝ) + (α + 1 + (β + 1) + 1) / 2 =
      (k + 1 : ℕ) + 1 + (α + β + 1) / 2 by ring]
    field_simp
    ring

lemma Int_P_sq (k : ℕ) (hα : -1 < α) (hβ : -1 < β) : Int α β (P k α β * P k α β) = h α β k := by
  induction k generalizing α β with
  | zero => simpa [P] using Int_one hα hβ
  | succ k ih =>
    have := ih (α := α + 1) (β := β + 1) (by linarith) (by linarith)
    rw [Int_P_mul _ (by linarith) (by linarith) (natDegree_P_le _ _ _)] at this
    rw [h_succ k hα hβ, ← this, Int_P_mul _ hα hβ (natDegree_P_le _ _ _), coeff_P_succ, Nat.cast_succ,
      show α + 1 + k = α + (k + 1) by ring, show β + 1 + k = β + (k + 1) by ring, pow_succ]
    field_simp
    ring

lemma h_pos (k : ℕ) (hα : -1 < α) (hβ : -1 < β) : 0 < h α β k := by
  have h0 : ∀ {α β : ℝ}, -1 < α → -1 < β → 0 < h α β 0 := fun hα hβ => by
    simp only [h, ρ, Nat.cast_zero, zero_add, ite_true, Nat.factorial_zero, Nat.cast_one, one_mul]
    exact div_pos (mul_pos (by positivity) (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)))) (Real.Gamma_pos_of_pos (by linarith))
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have hα' : -1 < α + k := by linarith
  have hβ' : -1 < β + k := by linarith
  rw [← Int_P_sq k hα hβ, Int_P_mul k hα hβ (natDegree_P_le _ _ _), Int_one hα' hβ']
  exact mul_pos (coeff_P_pos k hα hβ) (div_pos (h0 hα' hβ') (by positivity))

/-! ### The zeros -/

/-- The zeros of `P_k` in `(-1, 1)`. -/
def Z (k : ℕ) (α β : ℝ) : Finset ℝ := {y ∈ (P k α β).roots.toFinset | y ∈ Ioo (-1 : ℝ) 1}

lemma mem_Z {k : ℕ} (hα : -1 < α) (hβ : -1 < β) {y : ℝ} :
    y ∈ Z k α β ↔ (P k α β).eval y = 0 ∧ y ∈ Ioo (-1 : ℝ) 1 := by
  have : P k α β ≠ 0 := fun h => (coeff_P_pos k hα hβ).ne' (by simp [h])
  simp [Z, this]

/-- By Rolle's theorem and Rodrigues' formula, `P_k` has `k` zeros in `(-1, 1)`. -/
lemma card_Z (k : ℕ) (hα : -1 < α) (hβ : -1 < β) : (Z k α β).card = k := by
  refine le_antisymm (((Finset.card_filter_le _ _).trans (Multiset.toFinset_card_le _)).trans
    ((card_roots' _).trans (natDegree_P_le k α β))) ?_
  induction k generalizing α β with
  | zero => simp
  | succ k ih =>
    have hα' : -1 < α + 1 := by linarith
    have hβ' : -1 < β + 1 := by linarith
    have ih := ih hα' hβ'
    let s : Finset ℝ := insert (-1) (insert 1 (Z k (α + 1) (β + 1)))
    have h0 : ∀ x ∈ s, x ∈ Icc (-1 : ℝ) 1 ∧
        w (α + 1) (β + 1) x * (P k (α + 1) (β + 1)).eval x = 0 := by
      intro x hx
      simp only [s, Finset.mem_insert, mem_Z hα' hβ'] at hx
      rcases hx with rfl | rfl | hx
      · simp [w, Real.zero_rpow (by linarith : β + 1 ≠ 0)]
      · simp [w, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
      · exact ⟨Ioo_subset_Icc_self hx.2, by simp [hx.1]⟩
    have hs : s.card = (Z k (α + 1) (β + 1)).card + 2 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem]
      · simp [mem_Z hα' hβ']
      · simp [mem_Z hα' hβ']; norm_num
    have := Finset.card_le_of_interleaved (s := s) (t := Z (k + 1) α β) fun x hx y hy hxy _ => by
      obtain ⟨c, hc, h⟩ := exists_hasDerivAt_eq_zero (f' := fun x =>
        (D α β (P k (α + 1) (β + 1))).eval x * w α β x) hxy
        ((continuous_w hα hβ).mul (P k _ _).continuous).continuousOn
        ((h0 x hx).2.trans (h0 y hy).2.symm) fun t ht => hasDerivAt_D
          ⟨(h0 x hx).1.1.trans_lt ht.1, ht.2.trans_le (h0 y hy).1.2⟩ _
      have hc' : c ∈ Ioo (-1 : ℝ) 1 := ⟨(h0 x hx).1.1.trans_lt hc.1, hc.2.trans_le (h0 y hy).1.2⟩
      exact ⟨c, (mem_Z hα hβ).2 ⟨by simp [P, (mul_eq_zero.1 h).resolve_right (w_pos hc').ne'], hc'⟩, hc⟩
    omega

/-! ### The orthonormal polynomials -/

lemma isOrthonormal_P (hα : -1 < α) (hβ : -1 < β) :
    IsOrthonormal α β fun k => C (1 / √(h α β k)) * P k α β := by
  have hc := fun k => one_div_pos.2 (Real.sqrt_pos.2 (h_pos k hα hβ))
  refine ⟨fun k => ?_, fun k => ?_, fun k l => ?_⟩
  · rw [natDegree_C_mul (hc k).ne', natDegree_P k hα hβ]
  · rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff, natDegree_P k hα hβ]
    exact mul_pos (hc k) (coeff_P_pos k hα hβ)
  · have key : ∀ k l, k ≤ l → Int α β (P k α β * P l α β) = if k = l then h α β k else 0 := by
      intro k l hkl
      split_ifs with hkl'
      · rw [← hkl', Int_P_sq k hα hβ]
      · rw [mul_comm, Int_P_mul l hα hβ ((natDegree_P_le _ _ _).trans hkl),
          coeff_eq_zero_of_natDegree_lt ((natDegree_P_le _ _ _).trans_lt (by omega)), zero_mul]
    have h1 : Int α β (P k α β * P l α β) = if k = l then h α β k else 0 := by
      rcases le_total k l with hkl | hkl
      · exact key k l hkl
      · rw [mul_comm, key l k hkl]
        rcases eq_or_ne k l with rfl | hkl
        exacts [rfl, by simp [hkl, hkl.symm]]
    calc _ = 1 / √(h α β k) * (1 / √(h α β l)) * Int α β (P k α β * P l α β) := by
          rw [Int, ← intervalIntegral.integral_const_mul]
          simp only [eval_mul, eval_C]; congr 1; ext x; ring
      _ = _ := by
          rw [h1]
          split_ifs with hkl
          · rw [← hkl, ← mul_div_mul_comm, one_mul, Real.mul_self_sqrt (h_pos k hα hβ).le,
              one_div_mul_cancel (h_pos k hα hβ).ne']
          · simp

lemma IsOrthonormal.Int_mul {q : ℕ → ℝ[X]} (hq : IsOrthonormal α β q) (k l : ℕ) :
    Int α β (q k * q l) = if k = l then 1 else 0 := by simpa [Int] using hq.integral k l

/-- The orthonormal polynomials are unique. -/
lemma IsOrthonormal.eq_P (hα : -1 < α) (hβ : -1 < β) {q : ℕ → ℝ[X]} (hq : IsOrthonormal α β q)
    (k : ℕ) : q k = C (1 / √(h α β k)) * P k α β := by
  have hP := isOrthonormal_P hα hβ
  set p := fun k => C (1 / √(h α β k)) * P k α β
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have hp : (p k).leadingCoeff ≠ 0 := (hP.leadingCoeff_pos k).ne'
  set a := (q k).leadingCoeff / (p k).leadingCoeff with ha
  have hqa : q k = C a * p k := by
    rw [← sub_eq_zero]
    by_contra hd
    set d := q k - C a * p k with hd'
    have hdk : d.coeff k = 0 := by
      have h1 : (q k).coeff k = (q k).leadingCoeff := by rw [leadingCoeff, hq.natDegree]
      have h2 : (p k).coeff k = (p k).leadingCoeff := by rw [leadingCoeff, hP.natDegree]
      rw [hd', coeff_sub, coeff_C_mul, h1, h2, ha, div_mul_cancel₀ _ hp, sub_self]
    have hdn : d.natDegree ≤ k := (natDegree_sub_le_of_le (hq.natDegree k).le
      ((natDegree_C_mul_le _ _).trans (hP.natDegree k).le)).trans (max_self k).le
    have hdk' : d.natDegree < k := hdn.lt_of_ne fun h => hd (leadingCoeff_eq_zero.1 (by rwa [leadingCoeff, h]))
    have h1 : Int α β (P d.natDegree α β * d) ≠ 0 := by
      have := Int_P_sq d.natDegree hα hβ ▸ (h_pos d.natDegree hα hβ).ne'
      rw [Int_P_mul _ hα hβ (natDegree_P_le _ _ _)] at this
      rw [Int_P_mul _ hα hβ le_rfl]
      exact mul_ne_zero (leadingCoeff_ne_zero.2 hd) (right_ne_zero_of_mul this)
    have h2 : Int α β (p d.natDegree * d) = 0 := by
      have : p d.natDegree * d = q d.natDegree * q k + C (-a) * (p d.natDegree * p k) := by
        rw [ih _ hdk', hd', C_neg]; ring
      rw [this, Int_add hα hβ, Int_C_mul, hq.Int_mul, hP.Int_mul, ite_eq_right hdk'.ne]
      simp
    rw [show p d.natDegree = _ from rfl, mul_assoc, Int_C_mul] at h2
    exact h1 ((mul_eq_zero.1 h2).resolve_left
      (one_div_pos.2 (Real.sqrt_pos.2 (h_pos _ hα hβ))).ne')
  have ha0 : 0 < a := div_pos (hq.leadingCoeff_pos k) (hP.leadingCoeff_pos k)
  have h1 := hq.Int_mul k k
  rw [hqa, show C a * p k * (C a * p k) = C (a * a) * (p k * p k) by rw [C_mul]; ring, Int_C_mul,
    hP.Int_mul, ite_eq_left rfl, mul_one] at h1
  rw [hqa, (mul_self_eq_one_iff.1 h1).resolve_right (by linarith), C_1, one_mul]

lemma isOrthonormal_p (hα : -1 < α) (hβ : -1 < β) : IsOrthonormal α β (p α β) :=
  Classical.epsilon_spec ⟨_, isOrthonormal_P hα hβ⟩

lemma p_eq (hα : -1 < α) (hβ : -1 < β) (k : ℕ) : p α β k = C (1 / √(h α β k)) * P k α β :=
  (isOrthonormal_p hα hβ).eq_P hα hβ k

end Jacobi
