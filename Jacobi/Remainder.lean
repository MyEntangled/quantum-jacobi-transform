import Jacobi.Small

open Set MeasureTheory Filter Topology Complex Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The main part and the remainder -/

/-- `a_k = (N - k) / ν` -/
def a (α β : ℝ) (N k : ℕ) : ℝ := (N - k) / ν α β N

/-- `b_j = πρ(j + 1/2) / N - χ` -/
def b (α β : ℝ) (N j : ℕ) : ℝ := Real.pi * ρ α β * (j + 1 / 2) / N - χ α

/-- The main part `L`: `L_{kj} = √(2/N) cos(πk(j + 1/2)/N + a_k b_j)` for `k ≥ 1`, and
`L_{0j} = cos(a_0 b_j) / √N`. -/
def L (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  .of fun k j => if (k : ℕ) = 0 then 1 / √N * Real.cos (a α β N 0 * b α β N j)
    else √(2 / N) * Real.cos (Real.pi * k * (j + 1 / 2) / N + a α β N k * b α β N j)

/-- The remainder `R = V - L` -/
def R (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := V α β N - L α β N

/-- The phase of the signal at the nodes -/
lemma phase_node (hα : -1 < α) (hβ : -1 < β) (k : ℕ) (j : Fin N) :
    ν α β k * θ α β N j - χ α = Real.pi * k * (j + 1 / 2) / N + a α β N k * b α β N j -
      ν α β k / ν α β N * argF N (α, β, θ α β N j) := by
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast j.pos.ne'
  have hν := (ν_pos hα hβ j.pos).ne'
  have hρ : ρ α β = ν α β N - N := by rw [ν]; ring
  rw [argF_node hα hβ, a, b, hρ, show ν α β k = k + (ν α β N - N) by rw [ν, hρ]]
  field_simp
  ring

lemma abs_L_le (k j : Fin N) : |L α β N k j| ≤ 2 / √N := by
  have h (x : ℝ) := Real.abs_cos_le_one x
  have h2 : √(2 / N) ≤ 2 / √N := by
    rw [Real.sqrt_div two_pos.le]; gcongr
    exact Real.sqrt_le_iff.2 ⟨two_pos.le, by norm_num⟩
  simp only [L, Matrix.of_apply]
  split_ifs
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 1 / √N * 1 := by gcongr; exact h _
      _ ≤ 2 / √N := by rw [mul_one]; gcongr; norm_num
  · rw [abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 / √N * 1 := by gcongr; exact h _
      _ = _ := mul_one _

lemma abs_V_le_one (hα : -1 < α) (hβ : -1 < β) (k j : Fin N) : |V α β N k j| ≤ 1 := by
  have h := congrFun (congrFun (V_mul_transpose (N := N) hα hβ) k) k
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h1 := Finset.single_le_sum (f := fun i => V α β N k i * (V α β N).transpose i k)
    (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)
  rw [h, Matrix.transpose_apply] at h1
  exact abs_le_one_iff_mul_self_le_one.2 h1

lemma ν_ge (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) : (N : ℝ) / 2 ≤ ν α β N := by
  have : (1 : ℝ) ≤ N := by exact_mod_cast hN
  rw [ν, ρ]; linarith

lemma sqrt_two_div_ν_le (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) : √(2 / ν α β N) ≤ 2 / √N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 := ν_ge hα hβ hN
  rw [show (2 : ℝ) / √N = √(4 / N) by rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq two_pos.le]]
  refine Real.sqrt_le_sqrt ?_
  rw [div_le_div_iff₀ (by linarith) h0]; linarith

/-- For large products of degree and label, the entries of `V` and of `L` are close. -/
lemma exists_large_bound (hα : -1 < α) (hβ : -1 < β) : ∃ T ≥ 1, ∃ C > 0, ∀ N : ℕ, ∀ k j : Fin N,
    T ≤ (k + 1) * ℓ j / N → |V α β N k j - L α β N k j| ≤ C / (√N * ((k + 1) * ℓ j / N)) := by
  obtain ⟨c, hc, _, -, hpos⟩ := exists_sin_node hα hβ
  obtain ⟨C₁, hC₁, K, h₁⟩ := exists_F_sub_one hα hβ (δ := c / 2) (by positivity)
  obtain ⟨C₂, hC₂, h₂⟩ := exists_argF_bound hα hβ
  refine ⟨2 + K + C₂ / c, by have : 0 ≤ C₂ / c := by positivity
                             linarith [K.cast_nonneg (α := ℝ)],
    2 * (C₂ / c * (1 + 2 * C₁ / c) + 2 * C₁ / c + C₂ / c) + 4 * |ρ α β|, by positivity, fun N k j hT => ?_⟩
  have hK := K.cast_nonneg (α := ℝ)
  have hC₂c : 0 < C₂ / c := by positivity
  have hN1 : 1 ≤ N := j.pos
  have hN : (0 : ℝ) < N := by exact_mod_cast hN1
  have hk : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hk0 := (k : ℕ).cast_nonneg (α := ℝ)
  have hℓ := one_le_ℓ j
  have hℓN : ℓ j ≤ N := (min_le_right _ _).trans (by linarith [(j : ℕ).cast_nonneg (α := ℝ)])
  set t := (k + 1) * ℓ j / N with ht
  have ht0 : 0 < t := by linarith
  have htk : t ≤ k + 1 := by rw [ht, div_le_iff₀ hN]; gcongr
  have htℓ : t ≤ ℓ j := by rw [ht, div_le_iff₀ hN]; nlinarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hθ := θ_mem hα hβ j
  obtain ⟨hs, -⟩ := hpos N j
  have hs' : c * ℓ j / N ≤ Real.sin (θ α β N j) := by rw [div_le_iff₀ hN]; linarith
  -- the three small quantities
  have e₁ : ‖F α β k (θ α β N j) - 1‖ ≤ 2 * C₁ / c / t := by
    have h3 : c / 2 * t ≤ k * Real.sin (θ α β N j) := calc
      c / 2 * t = (k + 1) / 2 * (c * ℓ j / N) := by rw [ht]; ring
      _ ≤ k * Real.sin (θ α β N j) := by gcongr; linarith
    refine ((h₁ k (by exact_mod_cast (by linarith : (K : ℝ) ≤ k))).2 _ hθ (le_trans (by nlinarith) h3)).trans ?_
    calc _ ≤ C₁ / (c / 2 * t) := by gcongr
      _ = _ := by field_simp
  have h4 : c * t ≤ N * Real.sin (θ α β N j) := (by gcongr : c * t ≤ c * ℓ j).trans hs
  obtain ⟨-, e₂, e₃⟩ := h₂ N _ hθ (le_trans (by rw [← div_le_iff₀' hc]; linarith) h4)
  have h5 : C₂ / (N * Real.sin (θ α β N j)) ≤ C₂ / c / t := by
    rw [div_div]; gcongr
  replace e₂ := e₂.trans h5
  replace e₃ := e₃.trans h5
  have h6 : 2 * C₁ / c / t ≤ 2 * C₁ / c := div_le_self (by positivity) (by linarith)
  -- the phase
  set ψ := ν α β k * θ α β N j - χ α with hψ
  set ψ₀ := Real.pi * k * (j + 1 / 2) / N + a α β N k * b α β N j with hψ₀
  have hν := ν_pos hα hβ hN1
  have h7 : |Real.cos ψ - Real.cos ψ₀| ≤ C₂ / c / t := by
    refine (Real.abs_cos_sub_cos_le _ _).trans (le_trans ?_ e₂)
    rw [hψ, phase_node hα hβ, ← hψ₀, sub_sub_cancel_left, abs_neg, abs_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have h8 : 0 ≤ ν α β k := (ν_pos hα hβ (by exact_mod_cast hk1 : 1 ≤ (k : ℕ))).le
    rw [abs_of_nonneg (by positivity), div_le_one hν, ν, ν]; linarith
  have h8 : |S α β k (θ α β N j) - Real.cos ψ| ≤ ‖F α β k (θ α β N j) - 1‖ := by
    rw [S_eq hα hβ hθ, ← hψ, ← exp_ofReal_mul_I_re, ← sub_re]
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    rw [← mul_sub_one, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  have h9 : |‖F α β N (θ α β N j)‖ - 1| ≤ C₂ / c / t := by
    refine le_trans ?_ e₃
    simpa using abs_norm_sub_norm_le (F α β N (θ α β N j)) 1
  -- the amplitude
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN
  have h10 := sqrt_two_div_ν_le hα hβ hN1
  have h11 : |√(2 / ν α β N) - √(2 / N)| ≤ 4 * |ρ α β| / (√N * t) := by
    have hνN := ν_ge hα hβ hN1
    have hb : 1 / √N ≤ √(2 / N) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div zero_le_one]; exact Real.sqrt_le_sqrt (by gcongr; norm_num)
    have h12 : |√(2 / ν α β N) - √(2 / N)| * (√(2 / ν α β N) + √(2 / N)) = 2 * |ρ α β| / (ν α β N * N) := by
      rw [← abs_of_nonneg (by positivity : 0 ≤ √(2 / ν α β N) + √(2 / N)), ← abs_mul, mul_comm, ← sq_sub_sq,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), div_sub_div _ _ hν.ne' hN.ne', abs_div, abs_of_pos (mul_pos hν hN),
        show 2 * (N : ℝ) - ν α β N * 2 = -(2 * ρ α β) by rw [ν]; ring, abs_neg, abs_mul, abs_two]
    have h13 : |√(2 / ν α β N) - √(2 / N)| * (1 / √N) ≤ 4 * |ρ α β| / (N * N) := by
      calc _ ≤ |√(2 / ν α β N) - √(2 / N)| * (√(2 / ν α β N) + √(2 / N)) := by
            gcongr; linarith [Real.sqrt_nonneg (2 / ν α β N)]
        _ = 2 * |ρ α β| / (ν α β N * N) := h12
        _ ≤ 2 * |ρ α β| / (N / 2 * N) := by gcongr
        _ = _ := by field_simp; ring
    rw [mul_one_div, div_le_iff₀ hsN] at h13
    refine h13.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 4 * |ρ α β| * √N * (√N * t) = 4 * |ρ α β| * t * (√N * √N) := by ring
      _ ≤ 4 * |ρ α β| * N * (√N * √N) := by gcongr; linarith
      _ = _ := by rw [Real.mul_self_sqrt hN.le]; ring
  -- the entry
  have h12 : |‖F α β N (θ α β N j)‖ * S α β k (θ α β N j) - Real.cos ψ₀| ≤
      (C₂ / c * (1 + 2 * C₁ / c) + 2 * C₁ / c + C₂ / c) / t := by
    have hc1 := Real.abs_cos_le_one ψ
    have h13 : |S α β k (θ α β N j)| ≤ 1 + 2 * C₁ / c := by
      have := abs_sub_abs_le_abs_sub (S α β k (θ α β N j)) (Real.cos ψ); linarith
    calc _ = |(‖F α β N (θ α β N j)‖ - 1) * S α β k (θ α β N j) + (S α β k (θ α β N j) - Real.cos ψ) +
          (Real.cos ψ - Real.cos ψ₀)| := by congr 1; ring
      _ ≤ C₂ / c / t * (1 + 2 * C₁ / c) + 2 * C₁ / c / t + C₂ / c / t := by
          refine (abs_add_three _ _ _).trans (add_le_add_three ?_ (h8.trans e₁) h7)
          rw [abs_mul]; gcongr
      _ = _ := by ring
  have h13 : V α β N k j - L α β N k j = √(2 / ν α β N) * (‖F α β N (θ α β N j)‖ * S α β k (θ α β N j) - Real.cos ψ₀) +
      (√(2 / ν α β N) - √(2 / N)) * Real.cos ψ₀ := by
    rw [V_eq_S hα hβ, L, Matrix.of_apply, ite_eq_right (by rintro h; rw [h] at hk1; norm_num at hk1)]; ring
  rw [h13]
  calc _ ≤ 2 / √N * ((C₂ / c * (1 + 2 * C₁ / c) + 2 * C₁ / c + C₂ / c) / t) + 4 * |ρ α β| / (√N * t) * 1 := by
        refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]; gcongr
        · rw [abs_mul]; gcongr; exact Real.abs_cos_le_one _
    _ = _ := by field_simp

/-- For bounded products of degree and label, the entries of `V` are small. -/
lemma exists_small_bound (hα : -1 < α) (hβ : -1 < β) (T : ℝ) : ∃ C > 0, ∃ K : ℕ, ∀ N ≥ K, ∀ k j : Fin N,
    (k + 1) * ℓ j / N ≤ T →
      |V α β N k j| ≤ C / √N * (((k + 1) * ℓ j / N) ^ (α + 1 / 2) + ((k + 1) * ℓ j / N) ^ (β + 1 / 2)) := by
  obtain ⟨c, hc, C, hC, hpos⟩ := exists_sin_node hα hβ
  obtain ⟨C₁, hC₁, K, h₁⟩ := exists_F_sub_one hα hβ hc
  obtain ⟨C₂, hC₂, h₂⟩ := exists_S_bound hα hβ (C * T)
  set m := c ^ (α + 1 / 2) + C ^ (α + 1 / 2) + (c ^ (β + 1 / 2) + C ^ (β + 1 / 2)) with hm
  refine ⟨2 * (1 + C₁ / c) * C₂ * m, by positivity, K, fun N hN k j hT => ?_⟩
  have hN1 : 1 ≤ N := j.pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hℓ := one_le_ℓ j
  have hθ := θ_mem hα hβ j
  obtain ⟨hs, hs'⟩ := hpos N j
  set t := (k + 1) * ℓ j / N with ht
  have ht0 : 0 < t := by positivity
  have hy : (k + 1) * Real.sin (θ α β N j) = (k + 1) / N * (N * Real.sin (θ α β N j)) := by field_simp
  have h1 : c * t ≤ (k + 1) * Real.sin (θ α β N j) := by
    rw [hy, ht, show c * ((k + 1) * ℓ j / N) = (k + 1) / N * (c * ℓ j) by ring]; gcongr
  have h2 : (k + 1) * Real.sin (θ α β N j) ≤ C * t := by
    rw [hy, ht, show C * ((k + 1) * ℓ j / N) = (k + 1) / N * (C * ℓ j) by ring]; gcongr
  have h3 : ‖F α β N (θ α β N j)‖ ≤ 1 + C₁ / c := by
    have h4 : c ≤ N * Real.sin (θ α β N j) := (by nlinarith : c ≤ c * ℓ j).trans hs
    have h5 := ((h₁ N hN).2 _ hθ h4).trans (by gcongr : _ ≤ C₁ / c)
    have := norm_sub_norm_le (F α β N (θ α β N j)) 1
    rw [norm_one] at this; linarith
  have h4 := h₂ k _ hθ (h2.trans (by gcongr))
  have h5 (e : ℝ) : 0 < t ^ e := by positivity
  have hc' (e : ℝ) : 0 < c ^ e := by positivity
  have hC' (e : ℝ) : 0 < C ^ e := by positivity
  have h6 : ((k + 1) * Real.sin (θ α β N j)) ^ (α + 1 / 2) + ((k + 1) * Real.sin (θ α β N j)) ^ (β + 1 / 2) ≤
      m * (t ^ (α + 1 / 2) + t ^ (β + 1 / 2)) := by
    have h7 := rpow_le_of_mem (e := α + 1 / 2) hc ht0 h1 h2
    have h8 := rpow_le_of_mem (e := β + 1 / 2) hc ht0 h1 h2
    rw [hm]
    nlinarith [mul_pos (add_pos (hc' (α + 1 / 2)) (hC' (α + 1 / 2))) (h5 (β + 1 / 2)),
      mul_pos (add_pos (hc' (β + 1 / 2)) (hC' (β + 1 / 2))) (h5 (α + 1 / 2))]
  rw [V_eq_S hα hβ, abs_mul, abs_mul, abs_norm, abs_of_nonneg (Real.sqrt_nonneg _)]
  calc _ ≤ 2 / √N * (1 + C₁ / c) * (C₂ * (m * (t ^ (α + 1 / 2) + t ^ (β + 1 / 2)))) := by
        gcongr
        · exact sqrt_two_div_ν_le hα hβ hN1
        · exact h4.trans (by gcongr)
    _ = _ := by ring

/-- On a bounded interval, a power is bounded by a smaller power of `min(t, 1/t)`. -/
lemma rpow_le_min {t T e γ : ℝ} (h0 : 0 < t) (hT : 1 ≤ T) (ht : t ≤ T) (hγ : 0 ≤ γ) (he : γ ≤ e) :
    t ^ e ≤ T ^ (e + γ) * min t (1 / t) ^ γ := by
  rcases le_total t 1 with h | h
  · rw [min_eq_left (h.trans ((one_le_div h0).2 h))]
    calc t ^ e ≤ 1 * t ^ γ := by rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_ge h0 h he
      _ ≤ _ := by gcongr; exact Real.one_le_rpow hT (by linarith)
  · rw [min_eq_right (((div_le_one h0).2 h).trans h), one_div, Real.inv_rpow h0.le, ← Real.rpow_neg h0.le]
    calc t ^ e = t ^ (e + γ) * t ^ (-γ) := by rw [← Real.rpow_add h0]; ring_nf
      _ ≤ _ := by gcongr; linarith

/-- **Theorem 5 (the remainder)** -/
theorem remainder_bound (hα : -1 < α) (hβ : -1 < β) : ∃ C, ∀ N ≥ 4, ∀ k j : Fin N, ∀ t : ℝ,
    t = (k + 1) * ℓ j / N →
      |R α β N k j| ≤ C / √((k + 1) * ℓ j) * min t (1 / t) ^ min (1 / 2) (min (1 + α) (1 + β)) := by
  obtain ⟨T, hT, C₁, hC₁, h₁⟩ := exists_large_bound hα hβ
  obtain ⟨C₂, hC₂, K, h₂⟩ := exists_small_bound hα hβ T
  set γ := min (1 / 2) (min (1 + α) (1 + β)) with hγ
  have hγ0 : 0 < γ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hγ1 : γ ≤ 1 / 2 := min_le_left _ _
  have hγα : γ ≤ 1 + α := (min_le_right _ _).trans (min_le_left _ _)
  have hγβ : γ ≤ 1 + β := (min_le_right _ _).trans (min_le_right _ _)
  set D := C₂ * (T ^ (1 + α + γ) + T ^ (1 + β + γ)) + 2 * T ^ (1 / 2 + γ)
  have hT0 : 0 < T := by linarith
  have hD : 0 < D := by positivity
  refine ⟨C₁ + D + 3 * K ^ 2, fun N _ k j t ht => ?_⟩
  have hN1 : 1 ≤ N := j.pos
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN := Real.sqrt_pos.2 hN0
  have hk : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have hℓ := one_le_ℓ j
  have hℓN : ℓ j ≤ N := (min_le_right _ _).trans (by linarith [(j : ℕ).cast_nonneg (α := ℝ)])
  have ht0 : 0 < t := by rw [ht]; positivity
  have hst := Real.sqrt_pos.2 ht0
  have hd : √((k + 1) * ℓ j) = √N * √t := by rw [← Real.sqrt_mul hN0.le, ht, mul_div_cancel₀ _ hN0.ne']
  have hm0 : 0 < min t (1 / t) := lt_min ht0 (by positivity)
  have hm : 0 < min t (1 / t) ^ γ := by positivity
  rw [hd]
  rw [R, Matrix.sub_apply]
  -- it is enough to have one of the three constants
  have hfin {x E : ℝ} (hE : E ≤ C₁ + D + 3 * K ^ 2) (hx : x ≤ E / (√N * √t) * min t (1 / t) ^ γ) :
      x ≤ (C₁ + D + 3 * K ^ 2) / (√N * √t) * min t (1 / t) ^ γ := hx.trans (by gcongr)
  rcases lt_or_ge N K with hNK | hNK
  · -- finitely many sizes
    refine hfin (E := 3 * K ^ 2) (by linarith) ?_
    have hNK' : (N : ℝ) ≤ K := by exact_mod_cast hNK.le
    have h3 : |V α β N k j - L α β N k j| ≤ 3 := by
      have h4 : 2 / √(N : ℝ) ≤ 2 := div_le_self two_pos.le (Real.one_le_sqrt.2 hN)
      linarith [abs_sub (V α β N k j) (L α β N k j), abs_V_le_one hα hβ k j, abs_L_le (α := α) (β := β) k j]
    have h4 : √N * √t ≤ N := by
      rw [← hd]; exact Real.sqrt_le_iff.2 ⟨hN0.le, by nlinarith⟩
    have h5 : t ≤ N := by rw [ht, div_le_iff₀ hN0]; gcongr
    have h6 : 1 / N ≤ min t (1 / t) := le_min
      (by rw [ht]; gcongr; nlinarith [(k : ℕ).cast_nonneg (α := ℝ)]) (by gcongr)
    have h7 : min t (1 / t) ≤ 1 := by
      rcases le_total t 1 with h | h
      · exact (min_le_left _ _).trans h
      · exact (min_le_right _ _).trans ((div_le_one ht0).2 h)
    have h8 : 1 / N ≤ min t (1 / t) ^ γ := by
      refine h6.trans ?_
      simpa using Real.rpow_le_rpow_of_exponent_ge hm0 h7 (by linarith : γ ≤ 1)
    calc |V α β N k j - L α β N k j| ≤ 3 * N ^ 2 / N * (1 / N) := by
          refine h3.trans (le_of_eq ?_); field_simp
      _ ≤ _ := by gcongr
  rcases le_total T t with htT | htT
  · refine hfin (E := C₁) (by linarith [sq_nonneg (K : ℝ)]) ((h₁ N k j (ht ▸ htT)).trans ?_)
    have h1t : 1 ≤ t := hT.trans htT
    rw [← ht, min_eq_right (((div_le_one ht0).2 h1t).trans h1t)]
    have h3 : (1 / t) ^ (1 / 2 : ℝ) ≤ (1 / t) ^ γ :=
      Real.rpow_le_rpow_of_exponent_ge (by positivity) ((div_le_one ht0).2 h1t) hγ1
    rw [← Real.sqrt_eq_rpow, Real.sqrt_div zero_le_one, Real.sqrt_one] at h3
    calc C₁ / (√N * t) = C₁ / (√N * √t) * (1 / √t) := by
          rw [div_mul_div_comm, mul_one, mul_assoc, Real.mul_self_sqrt ht0.le]
      _ ≤ _ := by gcongr
  · refine hfin (E := D) (by linarith [sq_nonneg (K : ℝ)]) ?_
    have h3 := h₂ N hNK k j (ht ▸ htT)
    rw [← ht] at h3
    have h4 (e : ℝ) : t ^ e = t ^ (1 / 2 + e) / √t := by
      rw [Real.rpow_add ht0, ← Real.sqrt_eq_rpow]; field_simp
    have h5 := rpow_le_min ht0 hT htT hγ0.le hγα
    have h6 := rpow_le_min ht0 hT htT hγ0.le hγβ
    have h7 := rpow_le_min ht0 hT htT hγ0.le hγ1
    rw [← Real.sqrt_eq_rpow] at h7
    calc |V α β N k j - L α β N k j| ≤ C₂ / √N * (t ^ (α + 1 / 2) + t ^ (β + 1 / 2)) + 2 / √N :=
          (abs_sub _ _).trans (add_le_add h3 (abs_L_le k j))
      _ = 1 / (√N * √t) * (C₂ * (t ^ (1 + α) + t ^ (1 + β)) + 2 * √t) := by
          rw [h4 (α + 1 / 2), h4 (β + 1 / 2), show 1 / 2 + (α + 1 / 2) = 1 + α by ring, show 1 / 2 + (β + 1 / 2) = 1 + β by ring]
          field_simp
      _ ≤ 1 / (√N * √t) * (C₂ * (T ^ (1 + α + γ) * min t (1 / t) ^ γ + T ^ (1 + β + γ) * min t (1 / t) ^ γ) +
          2 * (T ^ (1 / 2 + γ) * min t (1 / t) ^ γ)) := by gcongr
      _ = _ := by ring

end Jacobi
