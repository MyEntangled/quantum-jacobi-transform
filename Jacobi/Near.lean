import Jacobi.Ratios
import Jacobi.Kernel

open Finset Polynomial

noncomputable section

namespace Jacobi

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)} {α β : ℝ}

/-! ### The series near the ends -/

/-- the ratio of two successive terms of the hypergeometric series -/
def nr (α β k y : ℝ) (m : ℕ) : ℝ := -((k - m) * (k + 2 * ρ α β + m) * y / ((α + 1 + m) * (m + 1)))

/-- the terms of the hypergeometric series -/
def nt (α β k y : ℝ) (m : ℕ) : ℝ := ∏ l ∈ range m, nr α β k y l

lemma nt_succ (k y : ℝ) (m : ℕ) : nt α β k y (m + 1) = nr α β k y m * nt α β k y m := by rw [nt, prod_range_succ, mul_comm]; rfl

lemma nt_eq (k y : ℝ) (m : ℕ) : nt α β k y m = nt α β k 1 m * y ^ m := by
  induction m with
  | zero => simp [nt]
  | succ m ih => rw [nt_succ, nt_succ, ih, pow_succ]; simp only [nr]; ring

lemma nt_shift (hα : -1 < α) (k : ℝ) (m : ℕ) :
    nt α β (k + 1) 1 (m + 1) * (m + 1) = -((k + 1) * (k + 1 + 2 * ρ α β) / (α + 1)) * nt (α + 1) (β + 1) k 1 m := by
  have h0 : α + 1 ≠ 0 := by linarith
  induction m with
  | zero => simp [nt, nr]
  | succ m ih =>
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h3 : α + 1 + (m + 1) ≠ 0 := by linarith
    have h4 : α + 1 + 1 + m ≠ 0 := by linarith
    rw [nt_succ (α := α) (k + 1) 1 (m + 1), nt_succ (α := α + 1) k 1 m, eq_div_of_mul_eq h1 ih]
    simp only [nr, ρ]; push_cast
    field_simp
    ring

lemma hasDerivAt_eval_one_sub (Q : ℝ[X]) (y : ℝ) : HasDerivAt (fun y => Q.eval (1 - 2 * y)) (-(2 * (derivative Q).eval (1 - 2 * y))) y := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - 2 * y) (-2) y := (((hasDerivAt_id y).const_mul 2).const_sub 1).congr_deriv (by ring)
  have h2 := (Q.hasDerivAt (1 - 2 * y)).comp (h := fun y : ℝ => 1 - 2 * y) y h1
  exact h2.congr_deriv (by ring)

lemma hasDerivAt_nt (k : ℝ) (n : ℕ) (y : ℝ) : HasDerivAt (fun y => ∑ m ∈ range (n + 1), nt α β k y m)
    (∑ m ∈ range n, nt α β k 1 (m + 1) * (m + 1) * y ^ m) y := by
  have h1 : (fun y => ∑ m ∈ range (n + 1), nt α β k y m) = fun y => ∑ m ∈ range n, nt α β k 1 (m + 1) * y ^ (m + 1) + 1 :=
    funext fun y => by rw [sum_range_succ', sum_congr rfl fun m _ => nt_eq k y (m + 1)]; rfl
  rw [h1]
  refine (HasDerivAt.fun_sum fun m _ => ?_).add_const 1
  exact ((hasDerivAt_pow (m + 1) y).const_mul _).congr_deriv (by rw [Nat.add_sub_cancel]; push_cast; ring)

lemma eval_P_eq (k : ℕ) : ∀ {α β : ℝ}, -1 < α → ∀ y, (P k α β).eval (1 - 2 * y) = (P k α β).eval 1 * ∑ m ∈ range (k + 1), nt α β k y m := by
  induction k with
  | zero => intro α β _ y; simp [P, nt]
  | succ k ih =>
    intro α β hα y
    have h0 : α + 1 ≠ 0 := by linarith
    set f : ℝ → ℝ := fun y => (P (k + 1) α β).eval (1 - 2 * y) - (P (k + 1) α β).eval 1 * ∑ m ∈ range (k + 1 + 1), nt α β (k + 1 : ℕ) y m
    have h1 (y : ℝ) : HasDerivAt f 0 y := by
      refine ((hasDerivAt_eval_one_sub _ y).sub ((hasDerivAt_nt _ _ y).const_mul _)).congr_deriv ?_
      rw [derivative_P, eval_C_mul, ih (by linarith : -1 < α + 1), eval_one_P_succ]
      push_cast
      simp only [nt_shift hα, mul_assoc, ← mul_sum, ← nt_eq]
      rw [ρ]
      have h4 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    have h2 := is_const_of_deriv_eq_zero (fun y => (h1 y).differentiableAt) (fun y => (h1 y).deriv) y 0
    have h3 : ∑ m ∈ range (k + 1 + 1), nt α β (k + 1 : ℕ) 0 m = 1 := by
      rw [sum_range_succ', sum_eq_zero fun m _ => by rw [nt_eq, pow_succ, mul_zero, mul_zero], zero_add]; rfl
    simp only [f] at h2
    rw [h3, mul_zero, sub_zero, mul_one, sub_self] at h2
    exact sub_eq_zero.1 h2

lemma exp_nat_le (n : ℕ) : Real.exp n ≤ 2 ^ (2 * n) := by
  rw [← mul_one (n : ℝ), Real.exp_natCast_mul, pow_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _

/-- Products whose factors are at most `(B p / (m + 1))²` -/
lemma Good.recur_fact {v s : ∀ i, X i → ℕ → ℝ} (hv : Good S D v) (h0 : ∀ i, ∀ x ∈ D i, s i x 0 = 1)
    (hs : ∀ i, ∀ x ∈ D i, ∀ m, s i x (m + 1) = v i x m * s i x m)
    (hB : ∀ A : ℕ, ∃ B : ℕ, ∀ i, ∀ x ∈ D i, ∀ m < A * S.p i, |v i x m| ≤ (B * S.p i / (m + 1)) ^ 2) : Good S D s := by
  refine Good.system (J := Unit) (u := fun _ _ _ m => if m = 0 then 1 else 0) (v := fun _ _ i x m => v i x (m - 1)) (s := fun _ => s)
    (fun _ => .const (fun _ m => if m = 0 then 1 else 0) fun A => ⟨0, fun i m _ => by split_ifs <;> simp⟩)
    (fun _ _ => hv.reindex (fun _ m => m - 1) 1 fun _ m => by omega) (fun i x hx _ => by simpa using h0 i x hx) (fun i x hx _ m => by simpa using hs i x hx m) (fun A => ?_) ()
  obtain ⟨B, hB⟩ := hB A
  refine ⟨A + 4 * B, fun i x hx => ?_⟩
  set x' : ℝ := B * S.p i
  have hx' : 0 ≤ x' := by positivity
  set E : ℕ → ℝ := fun m => ∑ j ∈ range (m + 1), x' ^ j / j.factorial
  have h1 (m : ℕ) : 1 ≤ E m := by
    simp only [E, sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    exact le_add_of_nonneg_left (sum_nonneg fun _ _ => by positivity)
  have h2 (m : ℕ) : x' / (m + 1) * E m ≤ E (m + 1) := by
    simp only [E]
    rw [sum_range_succ' _ (m + 1), mul_sum]
    refine le_add_of_le_of_nonneg (sum_le_sum fun j hj => ?_) (by positivity)
    have h3 : (j : ℝ) + 1 ≤ m + 1 := by exact_mod_cast mem_range.1 hj
    rw [pow_succ, Nat.factorial_succ, div_mul_div_comm, mul_comm x']
    push_cast
    gcongr
  have h3 (m : ℕ) : E m ^ 2 ≤ 2 ^ (4 * B * S.p i) := by
    have h4 : E m ≤ Real.exp x' := Real.sum_le_exp_of_nonneg hx' _
    have h5 : Real.exp x' ≤ 2 ^ (2 * B * S.p i) := by simpa [x', mul_assoc] using exp_nat_le (B * S.p i)
    calc E m ^ 2 ≤ (2 ^ (2 * B * S.p i)) ^ 2 := pow_le_pow_left₀ (zero_le_one.trans (h1 m)) (h4.trans h5) _
      _ = _ := by rw [← pow_mul]; congr 1; ring
  refine ⟨fun m => (m + 1) * E m ^ 2, fun m hm => ⟨?_, ?_, fun _ => ?_⟩⟩
  · have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [one_le_pow₀ (n := 2) (h1 m)]
  · have h4 : (m : ℝ) + 1 ≤ 2 ^ (A * S.p i) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_right (by norm_num) hm.le)
    calc (m + 1) * E m ^ 2 ≤ 2 ^ (A * S.p i) * 2 ^ (4 * B * S.p i) := mul_le_mul h4 (h3 m) (by positivity) (by positivity)
      _ = _ := by rw [← pow_add, ← add_mul]
  · have h4 := hB i x hx m hm
    have h5 : (x' / (m + 1)) ^ 2 * E m ^ 2 ≤ E (m + 1) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (mul_nonneg (by positivity) (zero_le_one.trans (h1 m))) (h2 m) _
    have h6 := one_le_pow₀ (n := 2) (h1 (m + 1))
    have h7 := mul_le_mul_of_nonneg_right h4 (sq_nonneg (E m))
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.add_sub_cancel]
    push_cast
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith

/-- **The series near the ends can be computed.** -/
lemma good_near (hα : -1 < α) {k : ∀ i, X i → ℕ} {y : ∀ i, X i → ℝ} {B : ℕ} (h2 : Good S D fun i x _ => (k i x : ℝ) ^ 2 * y i x)
    (h1 : Good S D fun i x _ => k i x * y i x) (h0 : Good S D fun i x _ => y i x) (hy : ∀ i, ∀ x ∈ D i, y i x ∈ Set.Icc 0 1)
    (hB : ∀ i, ∀ x ∈ D i, (k i x : ℝ) ^ 2 * y i x ≤ (B * S.p i) ^ 2) :
    Good S D fun i x _ => (P (k i x) α β).eval (1 - 2 * y i x) / (P (k i x) α β).eval 1 := by
  set c := min 1 (α + 1)
  have hc : 0 < c := lt_min one_pos (by linarith)
  obtain ⟨C, hC1, hC⟩ : ∃ C : ℕ, 1 ≤ C ∧ (2 + |2 * ρ α β|) / c ≤ C := ⟨_, le_max_left _ _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)⟩
  have hC1' : (1 : ℝ) ≤ C := by exact_mod_cast hC1
  have key (i) (x) (hx : x ∈ D i) (m : ℕ) (B' : ℕ) (hm : (m : ℝ) ^ 2 * y i x ≤ (B' * S.p i) ^ 2) :
      |nr α β (k i x) (y i x) m| ≤ ((C * (B + B') : ℕ) * S.p i / (m + 1)) ^ 2 := by
    have h3 := hB i x hx
    have hy0 := (hy i x hx).1
    generalize k i x = k' at *
    generalize y i x = y' at *
    have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have hd : c * (m + 1) ≤ α + 1 + m := by nlinarith [min_le_left 1 (α + 1), min_le_right 1 (α + 1)]
    have h4 : |((k' : ℝ) - m) * (k' + 2 * ρ α β + m)| ≤ (2 + |2 * ρ α β|) * ((k' : ℝ) ^ 2 + m ^ 2) := by
      rcases Nat.eq_zero_or_pos (max k' m) with h | h
      · obtain ⟨rfl, rfl⟩ : k' = 0 ∧ m = 0 := by omega
        simp
      · set M : ℝ := max (k' : ℝ) m
        have h5 : (1 : ℝ) ≤ M := by simp only [M]; exact_mod_cast h
        have h6 : (k' : ℝ) ≤ M := le_max_left _ _
        have h7 : (m : ℝ) ≤ M := le_max_right _ _
        have hk0 : (0 : ℝ) ≤ k' := k'.cast_nonneg
        have h8 : |(k' : ℝ) - m| ≤ M := abs_le.2 ⟨by linarith, by linarith⟩
        have h9 : |(k' : ℝ) + 2 * ρ α β + m| ≤ (2 + |2 * ρ α β|) * M := by
          have := abs_nonneg (2 * ρ α β)
          refine abs_le.2 ⟨by nlinarith [neg_abs_le (2 * ρ α β)], by nlinarith [le_abs_self (2 * ρ α β)]⟩
        have h10 : M ^ 2 ≤ (k' : ℝ) ^ 2 + m ^ 2 := by
          rcases max_choice (k' : ℝ) m with h | h <;> simp only [M, h] <;> nlinarith [sq_nonneg (k' : ℝ), sq_nonneg (m : ℝ)]
        rw [abs_mul]
        calc _ ≤ M * ((2 + |2 * ρ α β|) * M) := mul_le_mul h8 h9 (abs_nonneg _) (by linarith)
          _ = (2 + |2 * ρ α β|) * M ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left h10 (by positivity)
    have h5 : (0 : ℝ) < c * (m + 1) * (m + 1) := by positivity
    rw [nr, abs_neg, abs_div, abs_mul, abs_of_nonneg hy0, abs_of_pos (show 0 < (α + 1 + m) * ((m : ℝ) + 1) from mul_pos (by nlinarith) (by positivity))]
    calc _ ≤ (2 + |2 * ρ α β|) * ((k' : ℝ) ^ 2 + m ^ 2) * y' / (c * (m + 1) * (m + 1)) := by gcongr
      _ = (2 + |2 * ρ α β|) / c * ((k' : ℝ) ^ 2 * y' + m ^ 2 * y') / (m + 1) ^ 2 := by field_simp
      _ ≤ C * ((B * S.p i) ^ 2 + (B' * S.p i) ^ 2) / (m + 1) ^ 2 := by gcongr
      _ ≤ (C * (B + B') * S.p i) ^ 2 / (m + 1) ^ 2 := by
        gcongr
        have h6 : (0 : ℝ) ≤ (B * S.p i) ^ 2 + (B' * S.p i) ^ 2 := by positivity
        have h7 : (0 : ℝ) ≤ (B * S.p i) * (B' * S.p i) := by positivity
        have h8 : (C : ℝ) ≤ C ^ 2 := by nlinarith
        nlinarith [mul_nonneg (sub_nonneg.2 h8) h6, mul_nonneg (sq_nonneg (C : ℝ)) h7]
      _ = _ := by push_cast; rw [div_pow]
  have h3 : Good S D fun i x m => nr α β (k i x) (y i x) m := by
    have hq (c : ℕ → ℝ) (K : ℕ) (hc : ∀ m, |c m| ≤ K * (m + 1) ^ 2) : Good S D fun _ _ m => c m := .const _ fun A => ⟨K + 2 * A, fun i m hm => (hc m).trans (by
      have h4 : (m : ℝ) + 1 ≤ 2 ^ (A * S.p i) := by exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_right (by norm_num) hm.le)
      calc (K : ℝ) * (m + 1) ^ 2 ≤ 2 ^ (K * S.p i) * (2 ^ (A * S.p i)) ^ 2 := mul_le_mul (Good.le_two_pow_mul K i) (pow_le_pow_left₀ (by positivity) h4 2) (by positivity) (by positivity)
        _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; ring)⟩
    have h4 := hq (fun m => m * (2 * ρ α β + m)) (⌈|2 * ρ α β|⌉₊ + 1) fun m => by
      have h5 := Nat.le_ceil |2 * ρ α β|
      have h6 : (0 : ℝ) ≤ m := m.cast_nonneg
      rw [abs_mul, abs_of_nonneg h6]
      have h7 : |2 * ρ α β + m| ≤ (⌈|2 * ρ α β|⌉₊ + 1 : ℕ) * (m + 1) := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg h6]; push_cast; nlinarith [abs_nonneg (2 * ρ α β)]
      calc _ ≤ ((m : ℝ) + 1) * ((⌈|2 * ρ α β|⌉₊ + 1 : ℕ) * (m + 1)) := mul_le_mul (by linarith) h7 (abs_nonneg _) (by positivity)
        _ = _ := by ring
    have h5 := hq (fun m => 1 / ((α + 1 + m) * (m + 1))) ⌈1 / c⌉₊ fun m => by
      have h6 : (0 : ℝ) ≤ m := m.cast_nonneg
      have h7 : c ≤ α + 1 + m := (min_le_right _ _).trans (by linarith)
      rw [abs_of_nonneg (one_div_nonneg.2 (mul_nonneg (hc.le.trans h7) (by positivity)))]
      calc 1 / ((α + 1 + m) * ((m : ℝ) + 1)) ≤ 1 / (c * 1) := one_div_le_one_div_of_le (by positivity) (mul_le_mul h7 (by linarith) zero_le_one (by linarith))
        _ ≤ ⌈1 / c⌉₊ * 1 := by rw [mul_one, mul_one]; exact Nat.le_ceil _
        _ ≤ _ := by gcongr; nlinarith
    exact (((h2.add (h1.const_mul (2 * ρ α β))).sub (h4.mul h0)).mul h5).neg.congr fun i x _ m => by rw [nr, ← mul_div_assoc, mul_one]; congr 2; ring
  have h4 : Good S D fun i x m => nt α β (k i x) (y i x) m := h3.recur_fact (fun _ _ _ => rfl) (fun _ _ _ m => nt_succ _ _ m) fun A => ⟨C * (B + A), fun i x hx m hm => key i x hx m A (by
    have h5 : (m : ℝ) ≤ A * S.p i := by exact_mod_cast hm.le
    calc (m : ℝ) ^ 2 * y i x ≤ m ^ 2 * 1 := mul_le_mul_of_nonneg_left (hy i x hx).2 (by positivity)
      _ ≤ _ := by rw [mul_one]; exact pow_le_pow_left₀ (by positivity) h5 2)⟩
  set K := C * (B + B)
  have h5 (i) (x) (m : ℕ) (hm : k i x < m) : nt α β (k i x) (y i x) m = 0 := prod_eq_zero (mem_range.2 hm) (by simp [nr])
  have h6 (i) (x) (hx : x ∈ D i) (m : ℕ) : |nt α β (k i x) (y i x) m| ≤ 2 ^ (8 * K * S.p i) * (1 / 4) ^ m := by
    have h7 : |nt α β (k i x) (y i x) m| ≤ (((K * S.p i : ℕ) : ℝ) ^ m / m.factorial) ^ 2 := by
      induction m with
      | zero => simp [nt]
      | succ m ih =>
        rcases lt_or_ge (k i x) (m + 1) with hm | hm
        · rw [h5 i x _ hm, abs_zero]; positivity
        · have hm' : (m : ℝ) ≤ k i x := by exact_mod_cast (Nat.le_succ m).trans hm
          have h8 : |nr α β (k i x) (y i x) m| ≤ ((K : ℝ) * S.p i / (m + 1)) ^ 2 :=
            key i x hx m B ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm' 2) (hy i x hx).1).trans (hB i x hx))
          rw [nt_succ, abs_mul, Nat.factorial_succ]
          refine (mul_le_mul h8 ih (abs_nonneg _) (by positivity)).trans_eq ?_
          push_cast; field_simp; ring
    have h8 := Real.pow_div_factorial_le_exp (2 * (K * S.p i : ℕ) : ℝ) (by positivity) m
    have h9 := exp_nat_le (2 * (K * S.p i))
    push_cast at h7 h8 h9
    calc _ ≤ ((K * S.p i : ℝ) ^ m / m.factorial) ^ 2 := h7
      _ = ((2 * (K * S.p i : ℝ)) ^ m / m.factorial) ^ 2 * (1 / 4) ^ m := by
        have h10 : ((2 : ℝ) ^ m) ^ 2 * (1 / 4) ^ m = 1 := by rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]; norm_num
        rw [mul_pow 2, mul_div_assoc, mul_pow (2 ^ m)]; linear_combination (-((K * S.p i : ℝ) ^ m / m.factorial) ^ 2) * h10
      _ ≤ (2 ^ (2 * (2 * (K * S.p i)))) ^ 2 * (1 / 4) ^ m := by gcongr; exact h8.trans h9
      _ = _ := by rw [← pow_mul]; congr 2; ring
  refine .of_approx fun A => ⟨_, h4.sum_range (fun i => (A + 8 * K + 1) * S.p i) (A + 8 * K + 1) fun _ => le_rfl, fun i _ _ x hx => ?_⟩
  set M := (A + 8 * K + 1) * S.p i
  have h7 := (eval_one_P_pos (k i x) hα β).ne'
  rw [eval_P_eq _ hα, mul_div_cancel_left₀ _ h7, sum_subset (range_subset_range.2 (le_max_left (k i x + 1) M)) (fun m _ hm => h5 i x m (by simpa using hm)),
    ← sum_Ico_eq_sub _ (le_max_right _ _)]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun m _ => h6 i x hx m).trans ?_)
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one (by norm_num) (by norm_num)) (by positivity)).trans ?_
  have hp := S.one_le i
  calc (2 : ℝ) ^ (8 * K * S.p i) * ((1 / 4) ^ M / (1 - 1 / 4)) ≤ 2 ^ (8 * K * S.p i) * ((1 / 4) ^ M * 2) := by
        gcongr; rw [div_le_iff₀ (by norm_num)]; nlinarith [pow_pos (show (0 : ℝ) < 1 / 4 by norm_num) M]
    _ = 2 ^ (8 * K * S.p i + 1) / 2 ^ (2 * M) := by rw [one_div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, pow_succ]; ring
    _ ≤ 1 / 2 ^ (A * S.p i) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        refine pow_le_pow_right₀ one_le_two ?_
        simp only [M]; nlinarith

end Jacobi
