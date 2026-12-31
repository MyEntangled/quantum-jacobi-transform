import Jacobi.Labels
import Jacobi.Rest

open Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### Reflection of the nodes -/

lemma eval_p_neg (hα : -1 < α) (hβ : -1 < β) (k : ℕ) (y : ℝ) : (p α β k).eval (-y) = (-1) ^ k * (p β α k).eval y := by
  have h := congrArg (eval y) (P_comp_neg k α β)
  rw [eval_comp, eval_neg, eval_X, eval_C_mul] at h
  rw [p_eq hα hβ, p_eq hβ hα, eval_C_mul, eval_C_mul, h, h_comm]; ring

lemma θ_rev (hα : -1 < α) (hβ : -1 < β) (j : Fin N) : θ α β N j.rev = Real.pi - θ β α N j := by
  obtain ⟨h1, h2⟩ := isNodes_θ hβ hα N
  have h3 : IsNodes α β N fun j => Real.pi - θ β α N j.rev := by
    refine ⟨fun i j hij => sub_lt_sub_left (h1 (Fin.rev_lt_rev.2 hij)) _, fun j => ⟨⟨by linarith [(h2 j.rev).1.2], by linarith [(h2 j.rev).1.1]⟩, ?_⟩⟩
    rw [Real.cos_pi_sub, eval_p_neg hα hβ, (h2 j.rev).2, mul_zero]
  rw [← h3.eq hα hβ]; simp only [Fin.rev_rev]

lemma V_rev (hα : -1 < α) (hβ : -1 < β) (k j : Fin N) : V α β N k j.rev = (-1) ^ (k : ℕ) * V β α N k j := by
  have h1 (l : ℕ) : (p α β l).eval (Real.cos (θ α β N j.rev)) = (-1) ^ l * (p β α l).eval (Real.cos (θ β α N j)) := by
    rw [θ_rev hα hβ, Real.cos_pi_sub, eval_p_neg hα hβ]
  have h2 : lam α β N j.rev = lam β α N j := by
    have h3 := lam_mul_sum hα hβ j.rev
    have h4 := lam_mul_sum hβ hα j
    simp only [x, h1, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul (-1 : ℝ) 2, neg_one_sq, one_pow, one_mul] at h3 h4
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h4) (h3.trans h4.symm)
  simp only [V, Matrix.of_apply, h1, h2]; ring

lemma Ln_rev (k : ℕ) (j : Fin N) : Ln α β N k j.rev = (-1) ^ k * Ln β α N k j := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  have h1 : ((j.rev : ℕ) : ℝ) = N - 1 - j := by rw [Fin.val_rev, Nat.cast_sub j.2]; push_cast; ring
  have h2 : ν β α N = ν α β N := by simp [ν, ρ, add_comm]
  have h3 : Real.pi * k * ((j.rev : ℕ) + 1 / 2) / N + a α β N k * b α β N j.rev =
      k * Real.pi - (Real.pi * k * (j + 1 / 2) / N + a β α N k * b β α N j) := by
    rw [h1, a, a, b, b, h2, h1, χ, χ, ρ, ρ]; field_simp; ring
  rw [Ln, Ln, h3, Real.cos_nat_mul_pi_sub]; ring

/-- The remainder on natural numbers, with the same formula for all rows -/
def Rn (α β : ℝ) (N k j : ℕ) : ℝ := Vn α β N k j - Ln α β N k j

lemma Rn_rev (hα : -1 < α) (hβ : -1 < β) (k j : Fin N) : V α β N k j.rev - Ln α β N k j.rev = (-1) ^ (k : ℕ) * Rn β α N k j := by
  rw [V_rev hα hβ, Ln_rev, V_eq_Vn hβ hα, Rn]; ring

/-- **The bound on the remainder in terms of the sizes of the labels** -/
lemma exists_Rn_bound (hα : -1 < α) (hβ : -1 < β) : ∃ γ > 0, ∃ C > 0, ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, k < 2 ^ (m + 1) → ∀ i : ℕ, i < 2 ^ m → ∀ q : ℝ, q = k.size + i.size - (m + 1) →
    √(2 ^ (m + 1)) * |Rn α β (2 ^ (m + 1)) k i| ≤ C * ((2 : ℝ) ^ (-(q / 2)) * (2 : ℝ) ^ (-(γ * |q|))) := by
  obtain ⟨C, hC⟩ := remainder_bound hα hβ
  set γ := min (1 / 2) (min (1 + α) (1 + β))
  have hγ0 : 0 < γ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hγ1 : γ ≤ 1 / 2 := min_le_left _ _
  refine ⟨γ, hγ0, 4 * |C| + 1, by positivity, fun m hm k hk i hi q hq => ?_⟩
  have h2 : (0 : ℝ) < 2 := two_pos
  have hi' : i < 2 ^ (m + 1) := hi.trans (Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self m))
  have hN4 : 4 ≤ 2 ^ (m + 1) := by calc 4 = 2 ^ (1 + 1) := rfl
                                    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hN : (0 : ℝ) < 2 ^ (m + 1) := by positivity
  set k' : Fin (2 ^ (m + 1)) := ⟨k, hk⟩
  set j : Fin (2 ^ (m + 1)) := ⟨i, hi'⟩
  have hℓ : ℓ j = i + 1 := by
    have h3 : ((2 * i + 1 : ℕ) : ℝ) ≤ (2 ^ (m + 1) : ℕ) := by exact_mod_cast (by rw [pow_succ]; omega : 2 * i + 1 ≤ 2 ^ (m + 1))
    rw [Jacobi.ℓ, min_eq_left]; push_cast at h3 ⊢; linarith
  have h1 := hC _ hN4 k' j _ rfl
  rw [hℓ] at h1
  push_cast at h1
  set E := (2 : ℝ) ^ (-(q / 2)) * (2 : ℝ) ^ (-(γ * |q|))
  have hE : 0 < E := by positivity
  have h3 : √(2 ^ (m + 1)) * |R α β (2 ^ (m + 1)) k' j| ≤ 4 * |C| * E := by
    obtain ⟨hk1, hk2⟩ := size_bounds k
    obtain ⟨hi1, hi2⟩ := size_bounds i
    have h4 : (2 : ℝ) ^ k.size * 2 ^ i.size = 2 ^ (m + 1) * (2 : ℝ) ^ q := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add h2, ← Real.rpow_add h2]; push_cast; ring_nf
    set Q := (2 : ℝ) ^ q
    have hQ : 0 < Q := by positivity
    set A : ℝ := (k + 1) * (i + 1)
    have hA : 0 < A := by positivity
    have h5 : 2 ^ (m + 1) * Q ≤ 4 * A := by rw [← h4]; nlinarith [mul_le_mul hk1 hi1 (by positivity) (by positivity)]
    have h6 : A ≤ 2 ^ (m + 1) * Q := by rw [← h4]; exact mul_le_mul hk2 hi2 (by positivity) (by positivity)
    have h7 : √(2 ^ (m + 1)) / √A ≤ 2 * (2 : ℝ) ^ (-(q / 2)) := by
      rw [← Real.sqrt_div hN.le, show 2 * (2 : ℝ) ^ (-(q / 2)) = √(4 / Q) by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq h2.le, Real.sqrt_eq_rpow, ← Real.rpow_mul h2.le, Real.rpow_neg h2.le,
          show q * (1 / 2) = q / 2 by ring]; rfl]
      refine Real.sqrt_le_sqrt ?_
      rw [div_le_div_iff₀ hA hQ]; linarith
    have h8 : min (A / 2 ^ (m + 1)) (1 / (A / 2 ^ (m + 1))) ≤ 4 * (2 : ℝ) ^ (-|q|) := by
      rcases le_total 0 q with h | h
      · refine (min_le_right _ _).trans ?_
        rw [abs_of_nonneg h, Real.rpow_neg h2.le, one_div_div, ← div_eq_mul_inv, div_le_div_iff₀ hA hQ]; linarith
      · refine (min_le_left _ _).trans ?_
        rw [abs_of_nonpos h, neg_neg, div_le_iff₀ hN]
        change A ≤ 4 * Q * _
        nlinarith
    have h9 : min (A / 2 ^ (m + 1)) (1 / (A / 2 ^ (m + 1))) ^ γ ≤ 2 * (2 : ℝ) ^ (-(γ * |q|)) := by
      calc _ ≤ (4 * (2 : ℝ) ^ (-|q|)) ^ γ := Real.rpow_le_rpow (by positivity) h8 hγ0.le
        _ = 4 ^ γ * (2 : ℝ) ^ (-(γ * |q|)) := by rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul h2.le]; ring_nf
        _ ≤ 4 ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (-(γ * |q|)) := by gcongr; norm_num
        _ = _ := by rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul h2.le]; norm_num
    calc _ ≤ √(2 ^ (m + 1)) * (|C| / √A * min (A / 2 ^ (m + 1)) (1 / (A / 2 ^ (m + 1))) ^ γ) := by
          gcongr; exact h1.trans (by gcongr; exact le_abs_self C)
      _ = |C| * (√(2 ^ (m + 1)) / √A) * min (A / 2 ^ (m + 1)) (1 / (A / 2 ^ (m + 1))) ^ γ := by ring
      _ ≤ |C| * (2 * (2 : ℝ) ^ (-(q / 2))) * (2 * (2 : ℝ) ^ (-(γ * |q|))) := by gcongr
      _ = _ := by ring
  have h4 : √(2 ^ (m + 1)) * |Rn α β (2 ^ (m + 1)) k i - R α β (2 ^ (m + 1)) k' j| ≤ E := by
    have h5 : Rn α β (2 ^ (m + 1)) k i - R α β (2 ^ (m + 1)) k' j = L α β (2 ^ (m + 1)) k' j - Ln α β (2 ^ (m + 1)) k i := by
      rw [R, Matrix.sub_apply, V_eq_Vn hα hβ, Rn]; ring
    rw [h5]
    rcases eq_or_ne k 0 with hk0 | hk0
    · have h6 : (i.size : ℝ) ≤ m := by exact_mod_cast Nat.size_le.2 hi
      have h7 : q ≤ 0 := by rw [hq, hk0]; simp; linarith
      have h8 : 1 ≤ E := by
        refine le_of_le_of_eq ?_ (Real.rpow_add h2 _ _)
        refine Real.one_le_rpow one_le_two ?_
        rw [abs_of_nonpos h7]; nlinarith
      have h9 : √(2 ^ (m + 1)) * √(2 / (2 ^ (m + 1) : ℕ)) = √2 := by
        rw [← Real.sqrt_mul hN.le]; push_cast; congr 1; field_simp
      have h10 : √(2 ^ (m + 1)) * (1 / √(2 ^ (m + 1) : ℕ)) = 1 := by push_cast; field_simp
      have h11 := Real.sqrt_two_lt_three_halves
      have h12 := Real.one_lt_sqrt_two
      rw [L, Matrix.of_apply, ite_eq_left hk0, Ln, hk0, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add, ← sub_mul, abs_mul, ← mul_assoc,
        ← abs_of_pos (Real.sqrt_pos.2 hN), ← abs_mul, mul_sub, h9, h10]
      refine le_trans ((mul_le_mul ?_ (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)) h8
      rw [abs_le]; constructor <;> linarith
    · rw [show L α β (2 ^ (m + 1)) k' j = Ln α β (2 ^ (m + 1)) k i by rw [L, Matrix.of_apply, ite_eq_right hk0, Ln], sub_self, abs_zero, mul_zero]
      exact hE.le
  calc _ = √(2 ^ (m + 1)) * |R α β (2 ^ (m + 1)) k' j + (Rn α β (2 ^ (m + 1)) k i - R α β (2 ^ (m + 1)) k' j)| := by rw [add_sub_cancel]
    _ ≤ √(2 ^ (m + 1)) * (|R α β (2 ^ (m + 1)) k' j| + |Rn α β (2 ^ (m + 1)) k i - R α β (2 ^ (m + 1)) k' j|) := by gcongr; exact abs_add_le _ _
    _ ≤ _ := by rw [mul_add]; linarith

/-- The probability that the coins connect two positions with the distance `q` -/
def wq (γ : ℝ) (q : ℤ) : ℝ := (if q = 0 then 1 else 1 / 2) * (1 - 2 ^ (-γ)) ^ 2 * 2 ^ (-(γ * |(q : ℝ)|))

lemma wq_pos {γ : ℝ} (hγ : 0 < γ) (q : ℤ) : 0 < wq γ q := by
  have h1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2 : (0 : ℝ) < if q = 0 then 1 else 1 / 2 := by split_ifs <;> norm_num
  have h3 : (0 : ℝ) < 1 - 2 ^ (-γ) := by linarith
  rw [wq]; positivity

lemma le_wq (γ : ℝ) (q : ℤ) : (1 - 2 ^ (-γ)) ^ 2 / 2 * 2 ^ (-(γ * |(q : ℝ)|)) ≤ wq γ q := by
  have h2 : (1 / 2 : ℝ) ≤ if q = 0 then 1 else 1 / 2 := by split_ifs <;> norm_num
  rw [wq, show (1 - (2 : ℝ) ^ (-γ)) ^ 2 / 2 = 1 / 2 * (1 - 2 ^ (-γ)) ^ 2 by ring]
  gcongr

namespace Idx

variable {C₀ : ℕ}

/-- The entry of the remainder in the row `k x` and in the column that belongs to `i x` and `e x` -/
def entry (α β : ℝ) (ι : Idx) (x : ι.X) : ℝ :=
  if ι.e x = 1 then (-1) ^ ι.k x * Rn β α (2 ^ (ι.m + 1)) (ι.k x) (ι.i x) else Rn α β (2 ^ (ι.m + 1)) (ι.k x) (ι.i x)

lemma good_entry (hα : -1 < α) (hβ : -1 < β) : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => √(2 ^ (ι.m + 1)) * entry α β ι x := by
  have h1 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => √(2 ^ (ι.m + 1)) * Rn α β (2 ^ (ι.m + 1)) (ι.k x) (ι.i x) :=
    ((pair.entry_V hα hβ).sub (pair.entry_L hα hβ)).congr fun ι x _ _ => by rw [Rn]; ring
  have h2 : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => if ι.e x = 1 then 1 else 0 :=
    (Good.bits (v := fun ι _ => ι.e) fun A => ⟨A, fun ι _ _ => by simp [setting, list]⟩).congr fun ι x _ _ => by
      generalize ι.e x = b; fin_cases b <;> simp
  have h3 : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => (-1) ^ ι.k x :=
    ((Good.real 1).sub ((Good.bits (v := fun ι _ => bit ι.k 0) fun A => ⟨A, fun ι _ _ => by simp [setting, list]⟩).const_mul 2)).congr fun ι x _ _ => by
      rw [bit, pow_zero, Nat.div_one, Fin.val_ofNat]
      rcases Nat.mod_two_eq_zero_or_one (ι.k x) with h | h
      · rw [h, (Nat.even_iff.2 h).neg_one_pow]; norm_num
      · rw [h, (Nat.odd_iff.2 h).neg_one_pow]; norm_num
  refine (h2.ite (((h3.mul (h1 hβ hα))).mono fun ι x hx => hx.1) ((h1 hα hβ).mono fun ι x hx => hx.1)).congr fun ι x _ _ => ?_
  rw [entry]; split_ifs <;> ring

/-- The difference of the sizes of the labels -/
def gap (ι : Idx) (x : ι.X) : ℤ := (ι.k x).size + (ι.i x).size - (ι.m + 1)

/-- The number that the digits have to give -/
def value (α β γ : ℝ) (c : Idx → ℝ) (ι : Idx) (x : ι.X) : ℝ :=
  c ι * (√(2 ^ (ι.m + 1)) * entry α β ι x) * (√2 * 2 ^ ((ι.gap x : ℝ) / 2) / wq γ (ι.gap x))

lemma good_value (hα : -1 < α) (hβ : -1 < β) {γ : ℝ} (hγ : 0 < γ) (c : Idx → ℝ) (hc : ∀ ι, |c ι| ≤ 1) :
    Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => value α β γ c ι x := by
  have h1 : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι _ _ => c ι := .const (fun ι _ => c ι) fun _ => ⟨0, fun ι _ _ => by simpa using hc ι⟩
  refine (h1.mul (good_entry hα hβ)).mul (.int_table good_size size_bound (fun _ q _ => √2 * 2 ^ ((q : ℝ) / 2) / wq γ q) fun A => ?_)
  have h0 : (0 : ℝ) < (1 - 2 ^ (-γ)) ^ 2 / 2 := by
    have : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : (0 : ℝ) < 1 - 2 ^ (-γ) := by linarith
    positivity
  set c₁ := √2 / ((1 - (2 : ℝ) ^ (-γ)) ^ 2 / 2)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨⌈c₁⌉₊ + ⌈(1 / 2 + γ) * (C₀ + 2 : ℕ)⌉₊, fun ι q hq m _ => ?_⟩
  have h2 : |(q : ℝ)| ≤ (C₀ + 2 : ℕ) * ι.p := by exact_mod_cast hq
  have h3 := wq_pos hγ q
  have h4 : (2 : ℝ) ^ ((q : ℝ) / 2) ≤ 2 ^ (|(q : ℝ)| / 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_abs_self (q : ℝ)])
  have h5 : (1 : ℝ) ≤ ι.p := by exact_mod_cast ι.one_le
  rw [abs_of_nonneg (by positivity)]
  calc √2 * 2 ^ ((q : ℝ) / 2) / wq γ q ≤ √2 * 2 ^ (|(q : ℝ)| / 2) / ((1 - 2 ^ (-γ)) ^ 2 / 2 * 2 ^ (-(γ * |(q : ℝ)|))) := by gcongr; exact le_wq γ q
    _ = c₁ * (2 : ℝ) ^ ((1 / 2 + γ) * |(q : ℝ)|) := by
      rw [Real.rpow_neg two_pos.le (γ * _), add_mul, Real.rpow_add two_pos, show 1 / 2 * |(q : ℝ)| = |(q : ℝ)| / 2 by ring]
      simp only [c₁]; field_simp
    _ ≤ (2 : ℝ) ^ (⌈c₁⌉₊ * ι.p) * (2 : ℝ) ^ ((⌈(1 / 2 + γ) * (C₀ + 2 : ℕ)⌉₊ * ι.p : ℕ) : ℝ) := by
      gcongr
      · exact (Nat.le_ceil _).trans (Good.le_two_pow_mul (S := setting C₀) _ ι)
      · exact one_le_two
      · push_cast
        calc (1 / 2 + γ) * |(q : ℝ)| ≤ (1 / 2 + γ) * ((C₀ + 2 : ℕ) * ι.p) := by gcongr
          _ = (1 / 2 + γ) * (C₀ + 2 : ℕ) * ι.p := by ring
          _ ≤ _ := by gcongr; exact_mod_cast Nat.le_ceil _
    _ = _ := by rw [Real.rpow_natCast, ← pow_add, ← add_mul]; rfl

lemma exists_entry_bound (hα : -1 < α) (hβ : -1 < β) : ∃ γ > 0, ∃ C > 0, ∀ ι : Idx, 1 ≤ ι.m → ∀ x,
    √(2 ^ (ι.m + 1)) * |entry α β ι x| ≤ C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))) := by
  obtain ⟨γ₁, hγ₁, C₁, hC₁, h₁⟩ := exists_Rn_bound hα hβ
  obtain ⟨γ₂, hγ₂, C₂, hC₂, h₂⟩ := exists_Rn_bound hβ hα
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, C₁ + C₂, by positivity, fun ι hm x => ?_⟩
  have h3 {γ C : ℝ} (hγ : min γ₁ γ₂ ≤ γ) (hC : C ≤ C₁ + C₂) : C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))) ≤
      (C₁ + C₂) * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(min γ₁ γ₂ * |(ι.gap x : ℝ)|))) := by
    gcongr; exact one_le_two
  have hq : (ι.gap x : ℝ) = (ι.k x).size + (ι.i x).size - (ι.m + 1) := by rw [gap]; push_cast; ring
  rw [entry]
  split_ifs
  · rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact (h₂ _ hm _ (ι.k_lt x) _ (ι.i_lt x) _ hq).trans (h3 (min_le_right _ _) (by linarith))
  · exact (h₁ _ hm _ (ι.k_lt x) _ (ι.i_lt x) _ hq).trans (h3 (min_le_left _ _) (by linarith))

/-- The number `value` is chosen such that the ends of the circuit give the entry. -/
lemma value_eq {γ : ℝ} (hγ : 0 < γ) (c : Idx → ℝ) (ι : Idx) (x : ι.X) :
    wq γ (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size) * value α β γ c ι x = c ι * entry α β ι x := by
  have h1 := (wq_pos hγ (ι.gap x)).ne'
  have h2 : (2 : ℝ) ^ ((ι.gap x : ℝ) / 2) = √2 ^ (ι.k x).size * √2 ^ (ι.i x).size / √2 ^ (ι.m + 1) := by
    rw [Real.rpow_div_two_eq_sqrt _ two_pos.le, gap]
    push_cast
    rw [Real.rpow_sub (by positivity), Real.rpow_add (by positivity)]
    norm_cast
  have h3 : √(2 ^ (ι.m + 1)) = √2 ^ (ι.m + 1) :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt two_pos.le])
  rw [value, h2, h3, one_div_pow, one_div_pow]
  field_simp

end Idx

end Jacobi
