import Jacobi.Positions

open Set MeasureTheory Filter Topology Complex Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### Small products of degree and label -/

lemma rpow_le_of_mem {a b x y e : ℝ} (ha : 0 < a) (hx : 0 < x) (h1 : a * x ≤ y) (h2 : y ≤ b * x) :
    y ^ e ≤ (a ^ e + b ^ e) * x ^ e := by
  have hy : 0 < y := (mul_pos ha hx).trans_le h1
  have hb : 0 < b := pos_of_mul_pos_left (hy.trans_le h2) hx.le
  rw [add_mul, ← Real.mul_rpow ha.le hx.le, ← Real.mul_rpow hb.le hx.le]
  rcases le_total 0 e with he | he
  · exact (Real.rpow_le_rpow hy.le h2 he).trans (le_add_of_nonneg_left (by positivity))
  · exact (Real.rpow_le_rpow_of_nonpos (by positivity) h1 he).trans (le_add_of_nonneg_right (by positivity))

/-- A bound for large `k` gives a bound for all `k`. -/
lemma exists_bound_all {f g : ℕ → ℝ} (hg : ∀ k, 0 < g k) {C : ℝ} {K : ℕ} (h : ∀ k ≥ K, f k ≤ C * g k) :
    ∃ C' > 0, ∀ k, f k ≤ C' * g k := by
  have h0 : 0 ≤ ∑ k ∈ Finset.range K, |f k| / g k := Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (hg k).le
  refine ⟨|C| + 1 + ∑ k ∈ Finset.range K, |f k| / g k, by linarith [abs_nonneg C], fun k => ?_⟩
  rcases le_or_gt K k with hk | hk
  · refine (h k hk).trans (mul_le_mul_of_nonneg_right ?_ (hg k).le)
    linarith [le_abs_self C]
  · have h1 := Finset.single_le_sum (f := fun k => |f k| / g k) (fun k _ => div_nonneg (abs_nonneg _) (hg k).le)
      (Finset.mem_range.2 hk)
    calc f k ≤ |f k| := le_abs_self _
      _ = |f k| / g k * g k := (div_mul_cancel₀ _ (hg k).ne').symm
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (hg k).le
        linarith [abs_nonneg C]

/-- the amplitude `√(π/2 · w(cos θ) sin θ)` near `θ = 0` -/
lemma exists_amplitude (α β : ℝ) : ∃ m₁ > 0, ∃ m₂ > 0, ∀ θ ∈ Ioc 0 (Real.pi / 2),
    m₁ * (1 - Real.cos θ) ^ ((2 * α + 1) / 4) ≤ √(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) ∧
    √(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) ≤ m₂ * (1 - Real.cos θ) ^ ((2 * α + 1) / 4) := by
  have hπ := Real.pi_pos
  set e := (2 * β + 1) / 4 with he
  refine ⟨√(Real.pi / 2) * (1 ^ (-e) + 2 ^ (-e))⁻¹, by positivity, √(Real.pi / 2) * (1 ^ e + 2 ^ e), by positivity, fun θ hθ => ?_⟩
  have hθ' : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, by linarith [hθ.2]⟩
  have hs := Real.sin_pos_of_mem_Ioo hθ'
  have h0 := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [hθ.1], hθ.2⟩
  have h1 : Real.cos θ < 1 := (cos_mem hθ').2
  have h2 : √(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) =
      √(Real.pi / 2) * (1 + Real.cos θ) ^ e * (1 - Real.cos θ) ^ ((2 * α + 1) / 4) := by
    have h3 : 0 < 1 - Real.cos θ := by linarith
    have h4 : 0 < 1 + Real.cos θ := by linarith
    have h5 : Real.sin θ = (1 - Real.cos θ) ^ (1 / 2 : ℝ) * (1 + Real.cos θ) ^ (1 / 2 : ℝ) := by
      rw [← Real.mul_rpow h3.le h4.le, ← Real.sqrt_eq_rpow, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) hs.le]
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [mul_assoc, Real.sqrt_mul (by positivity), mul_assoc]; congr 1
    rw [Real.sqrt_eq_iff_mul_self_eq (mul_nonneg (w_pos (cos_mem hθ')).le hs.le) (by positivity)]
    symm
    calc _ = ((1 + Real.cos θ) ^ e * (1 + Real.cos θ) ^ e) *
          ((1 - Real.cos θ) ^ ((2 * α + 1) / 4) * (1 - Real.cos θ) ^ ((2 * α + 1) / 4)) := by ring
      _ = (1 + Real.cos θ) ^ (β + 1 / 2) * (1 - Real.cos θ) ^ (α + 1 / 2) := by
        rw [← Real.rpow_add h3, ← Real.rpow_add h4, he]; congr 2 <;> ring
      _ = _ := by rw [h5, w, Real.rpow_add h3, Real.rpow_add h4]; ring
  have h3 : (1 + Real.cos θ) ^ e ≤ 1 ^ e + 2 ^ e := by
    simpa using rpow_le_of_mem (e := e) (a := 1) (b := 2) (x := 1) (y := 1 + Real.cos θ) one_pos one_pos (by linarith) (by linarith)
  have h4 : (1 + Real.cos θ) ^ (-e) ≤ 1 ^ (-e) + 2 ^ (-e) := by
    simpa using rpow_le_of_mem (e := -e) (a := 1) (b := 2) (x := 1) (y := 1 + Real.cos θ) one_pos one_pos (by linarith) (by linarith)
  have h5 : (1 ^ (-e) + 2 ^ (-e))⁻¹ ≤ (1 + Real.cos θ) ^ e := by
    rw [Real.rpow_neg (by linarith)] at h4
    exact inv_le_of_inv_le₀ (by positivity) h4
  have h6 : 0 ≤ (1 - Real.cos θ) ^ ((2 * α + 1) / 4) := Real.rpow_nonneg (by linarith) _
  rw [h2]
  constructor <;> gcongr

/-- `p_k(1)` is at most of the order `(k + 1)^(α + 1/2)` -/
lemma exists_eval_one_bound (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ k : ℕ, (p α β k).eval 1 ≤ C * (((k : ℝ) + 1) ^ 2) ^ ((2 * α + 1) / 4) := by
  have hπ := Real.pi_pos
  have hα0 : 0 < α + 1 := by linarith
  obtain ⟨m₁, hm₁, m₂, -, hm⟩ := exists_amplitude α β
  set e := (2 * α + 1) / 4
  set m := (1 + |α + β + 1|) / (2 * (α + 1)) with hmdef
  have hm0 : 0 < m := by positivity
  set η := min 1 (1 / (3 * m)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  obtain ⟨C, hC, K, hF⟩ := exists_F_sub_one hα hβ (δ := √η / 2) (by positivity)
  refine exists_bound_all (fun k => by positivity) (K := K) (C := 2 * ((1 + C / (√η / 2)) / m₁) * (η ^ e)⁻¹) fun k hk => ?_
  obtain ⟨hk1, hF⟩ := hF k hk
  have hk0 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  -- the angle with `1 - cos θ = η / (k + 1)²`
  set u := η / ((k : ℝ) + 1) ^ 2 with hu
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := div_le_one_of_le₀ ((min_le_left _ _).trans (by nlinarith)) (by positivity)
  set θ := Real.arccos (1 - u)
  have hcos : Real.cos θ = 1 - u := Real.cos_arccos (by linarith) (by linarith)
  have hθ : θ ∈ Ioc 0 (Real.pi / 2) := ⟨Real.arccos_pos.2 (by linarith), Real.arccos_le_pi_div_two.2 (by linarith)⟩
  have hθ' : θ ∈ Ioo 0 Real.pi := ⟨hθ.1, by linarith [hθ.2]⟩
  have hs := Real.sin_pos_of_mem_Ioo hθ'
  have hsu : √u ≤ Real.sin θ := Real.sqrt_le_iff.2 ⟨hs.le, by nlinarith [Real.sin_sq_add_cos_sq θ]⟩
  have hsk : √η / 2 ≤ k * Real.sin θ := by
    rw [hu, Real.sqrt_div hη0.le, Real.sqrt_sq (by positivity)] at hsu
    calc √η / 2 ≤ k * (√η / (k + 1)) := by
          rw [mul_div_assoc', div_le_div_iff₀ two_pos (by positivity)]; nlinarith [Real.sqrt_nonneg η]
      _ ≤ _ := by gcongr
  have h1 : ‖F α β k θ‖ ≤ 1 + C / (√η / 2) := by
    have h2 := (hF θ hθ' hsk).trans (by gcongr : C / (k * Real.sin θ) ≤ C / (√η / 2))
    have := norm_sub_norm_le (F α β k θ) 1
    rw [norm_one] at this; linarith
  have h2 : S α β k θ ≤ 1 + C / (√η / 2) := by
    refine le_trans ?_ h1
    rw [S_eq hα hβ hθ']
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I, one_mul]
  -- the polynomial at this angle
  have h3 : μ α β k ≤ m * (k + 1) ^ 2 := by
    rw [μ, hmdef, div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc k * (k + α + β + 1) ≤ k * (k + |α + β + 1| * k) :=
          mul_le_mul_of_nonneg_left (by nlinarith [le_abs_self (α + β + 1), abs_nonneg (α + β + 1)]) (by positivity)
      _ = (1 + |α + β + 1|) * k ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  have h4 : μ α β k * u ≤ 1 / 3 := calc
    μ α β k * u ≤ m * (k + 1) ^ 2 * (1 / (3 * m) / (k + 1) ^ 2) := by
      rw [hu]; gcongr; exact min_le_right _ _
    _ = _ := by field_simp
  have h5 : Real.exp (μ α β k * u) ≤ 3 / 2 := by
    refine (Real.exp_le_exp.2 h4).trans ?_
    have h6 := Real.add_one_le_exp (-(1 / 3 : ℝ))
    rw [Real.exp_neg, ← one_div, le_div_iff₀ (Real.exp_pos _)] at h6
    linarith
  have hh := Real.sqrt_pos.2 (h_pos k hα hβ)
  have hP := eval_one_P_pos k hα β
  have h6 := (abs_le.1 (abs_eval_P_sub_le k hα hβ hu0.le)).1
  have h7 : (p α β k).eval 1 / 2 ≤ (p α β k).eval (Real.cos θ) := by
    rw [eval_p hα hβ, eval_p hα hβ, hcos, div_right_comm]; gcongr; nlinarith
  have hp : 0 < (p α β k).eval 1 := by rw [eval_p hα hβ]; positivity
  have h8 := (hm θ hθ).1
  rw [hcos, sub_sub_cancel] at h8
  have h9 : m₁ * u ^ e * ((p α β k).eval 1 / 2) ≤ 1 + C / (√η / 2) := by
    refine le_trans ?_ h2
    rw [S, hcos]; gcongr
    rwa [hcos] at h7
  have h10 : u ^ e = η ^ e * (((k + 1 : ℝ) ^ 2) ^ e)⁻¹ := by rw [hu, Real.div_rpow hη0.le (by positivity), div_eq_mul_inv]
  rw [h10] at h9
  have h11 : 0 < η ^ e := by positivity
  have h12 : 0 < ((k + 1 : ℝ) ^ 2) ^ e := by positivity
  generalize ((k + 1 : ℝ) ^ 2) ^ e = y at h9 h12 ⊢
  generalize η ^ e = y' at h9 h11 ⊢
  generalize 1 + C / (√η / 2) = D at h9 ⊢
  field_simp at h9 ⊢
  linarith

lemma S_pi_sub (hα : -1 < α) (hβ : -1 < β) (k : ℕ) (θ : ℝ) : |S α β k (Real.pi - θ)| = |S β α k θ| := by
  have h := congrArg (eval (Real.cos θ)) (P_comp_neg k α β)
  rw [eval_comp, eval_neg, eval_X, eval_C_mul] at h
  rw [S, S, Real.cos_pi_sub, Real.sin_pi_sub, w_neg, eval_p hα hβ, eval_p hβ hα, h, h_comm, abs_mul, abs_mul,
    abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

/-- The signal near the end `θ = 0` for `(k + 1)² (1 - cos θ) ≤ T` -/
lemma exists_S_bound_left (hα : -1 < α) (hβ : -1 < β) (T : ℝ) : ∃ C > 0, ∀ k : ℕ, ∀ θ ∈ Ioc 0 (Real.pi / 2),
    ((k : ℝ) + 1) ^ 2 * (1 - Real.cos θ) ≤ T →
      |S α β k θ| ≤ C * (((k : ℝ) + 1) ^ 2 * (1 - Real.cos θ)) ^ ((2 * α + 1) / 4) := by
  have hα0 : 0 < α + 1 := by linarith
  obtain ⟨C, hC, h1⟩ := exists_eval_one_bound hα hβ
  obtain ⟨m₁, -, m₂, hm₂, hm⟩ := exists_amplitude α β
  set e := (2 * α + 1) / 4
  refine ⟨m₂ * (C * Real.exp ((1 + |α + β + 1|) / (2 * (α + 1)) * T)), by positivity, fun k θ hθ hT => ?_⟩
  have hπ := Real.pi_pos
  have hu : 0 < 1 - Real.cos θ := by linarith [(cos_mem (t := θ) ⟨hθ.1, by linarith [hθ.2]⟩).2]
  have hP := eval_one_P_pos k hα β
  have hh := Real.sqrt_pos.2 (h_pos k hα hβ)
  have h2 : |(p α β k).eval (Real.cos θ)| ≤ (p α β k).eval 1 * Real.exp (μ α β k * (1 - Real.cos θ)) := by
    have h3 := abs_eval_P_sub_le k hα hβ hu.le
    have h4 := abs_sub_abs_le_abs_sub ((P k α β).eval (1 - (1 - Real.cos θ))) ((P k α β).eval 1)
    rw [abs_of_pos hP] at h4
    rw [sub_sub_cancel] at h3 h4
    rw [eval_p hα hβ, eval_p hα hβ, abs_div, abs_of_pos hh, div_mul_eq_mul_div]
    gcongr; linarith
  have h3 : μ α β k * (1 - Real.cos θ) ≤ (1 + |α + β + 1|) / (2 * (α + 1)) * T := by
    have h4 : μ α β k ≤ (1 + |α + β + 1|) / (2 * (α + 1)) * (k + 1) ^ 2 := by
      rw [μ, div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      have := k.cast_nonneg (α := ℝ)
      nlinarith [le_abs_self (α + β + 1), abs_nonneg (α + β + 1),
        mul_le_mul_of_nonneg_left (le_abs_self (α + β + 1)) this, mul_nonneg this (abs_nonneg (α + β + 1)),
        mul_nonneg this (mul_nonneg this (abs_nonneg (α + β + 1)))]
    calc _ ≤ (1 + |α + β + 1|) / (2 * (α + 1)) * (k + 1) ^ 2 * (1 - Real.cos θ) := by gcongr
      _ = (1 + |α + β + 1|) / (2 * (α + 1)) * ((k + 1) ^ 2 * (1 - Real.cos θ)) := by ring
      _ ≤ _ := by gcongr
  rw [S, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Real.mul_rpow (by positivity) hu.le]
  calc _ ≤ m₂ * (1 - Real.cos θ) ^ e * (C * (((k : ℝ) + 1) ^ 2) ^ e * Real.exp ((1 + |α + β + 1|) / (2 * (α + 1)) * T)) := by
        refine mul_le_mul (hm θ hθ).2 (h2.trans ?_) (abs_nonneg _) (by positivity)
        have := h1 k
        have : 0 < (p α β k).eval 1 := by rw [eval_p hα hβ]; positivity
        gcongr
    _ = _ := by ring

/-- **The signal near the ends**, for bounded `(k + 1) sin θ` -/
lemma exists_S_bound (hα : -1 < α) (hβ : -1 < β) (T : ℝ) : ∃ C > 0, ∀ k : ℕ, ∀ θ ∈ Ioo 0 Real.pi,
    (k + 1) * Real.sin θ ≤ T →
      |S α β k θ| ≤ C * (((k + 1) * Real.sin θ) ^ (α + 1 / 2) + ((k + 1) * Real.sin θ) ^ (β + 1 / 2)) := by
  have key {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : ∃ C > 0, ∀ k : ℕ, ∀ θ ∈ Ioc 0 (Real.pi / 2),
      (k + 1) * Real.sin θ ≤ T → |S α β k θ| ≤ C * ((k + 1) * Real.sin θ) ^ (α + 1 / 2) := by
    obtain ⟨C, hC, h⟩ := exists_S_bound_left hα hβ (T ^ 2)
    refine ⟨C * ((1 / 2) ^ ((2 * α + 1) / 4) + 1 ^ ((2 * α + 1) / 4)), by positivity, fun k θ hθ hT => ?_⟩
    have hs := Real.sin_pos_of_mem_Ioo (x := θ) ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
    have h0 := Real.cos_nonneg_of_mem_Icc (x := θ) ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
    have h1 := Real.sin_sq_add_cos_sq θ
    have h2 := Real.cos_le_one θ
    have h3 : 1 - Real.cos θ ≤ Real.sin θ ^ 2 := by nlinarith
    have h4 : 1 / 2 * Real.sin θ ^ 2 ≤ 1 - Real.cos θ := by nlinarith
    have h5 : ((k : ℝ) + 1) ^ 2 * (1 - Real.cos θ) ≤ 1 * ((k + 1) * Real.sin θ) ^ 2 := by rw [mul_pow, one_mul]; gcongr
    have h6 : 1 / 2 * ((k + 1) * Real.sin θ) ^ 2 ≤ ((k : ℝ) + 1) ^ 2 * (1 - Real.cos θ) := by
      rw [mul_pow, mul_left_comm]; gcongr
    refine (h k θ hθ (h5.trans (by rw [one_mul]; gcongr))).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((rpow_le_of_mem (by norm_num) (by positivity) h6 h5).trans_eq ?_) hC.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 2; push_cast; ring
  obtain ⟨C₁, hC₁, h₁⟩ := key hα hβ
  obtain ⟨C₂, hC₂, h₂⟩ := key hβ hα
  refine ⟨C₁ + C₂, by positivity, fun k θ hθ hT => ?_⟩
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have e₁ : 0 < ((k + 1) * Real.sin θ) ^ (α + 1 / 2) := by positivity
  have e₂ : 0 < ((k + 1) * Real.sin θ) ^ (β + 1 / 2) := by positivity
  rcases le_total θ (Real.pi / 2) with h | h
  · refine (h₁ k θ ⟨hθ.1, h⟩ hT).trans ?_; gcongr <;> linarith
  · have h3 := S_pi_sub hα hβ k (Real.pi - θ)
    have h4 := h₂ k (Real.pi - θ) ⟨by linarith [hθ.2], by linarith⟩ (by rwa [Real.sin_pi_sub])
    rw [sub_sub_cancel] at h3
    rw [Real.sin_pi_sub] at h4
    rw [h3]; refine h4.trans ?_; gcongr <;> linarith

end Jacobi
