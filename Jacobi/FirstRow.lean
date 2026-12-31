import Jacobi.Small

open Set Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ}

/-! ### The first row of `V` -/

lemma V_zero_pos (hα : -1 < α) (hβ : -1 < β) {N : ℕ} [NeZero N] (j : Fin N) : 0 < V α β N 0 j := by
  have h : (P 0 α β).eval (Real.cos (θ α β N j)) = 1 := by simp [P]
  have h1 := h_pos 0 hα hβ
  have h2 := lam_pos hα hβ j
  simp only [V, Matrix.of_apply, Fin.val_zero, eval_p hα hβ, h]
  positivity

/-- Away from the ends, the squares of the entries in the first row are at least a constant times `1/N`. -/
lemma exists_first_row_ge (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ [NeZero N] (j : Fin N), (N : ℝ) / 4 ≤ ℓ j → c / N ≤ V α β N 0 j ^ 2 := by
  obtain ⟨c, hc, _, _, hnode⟩ := exists_sin_node hα hβ
  obtain ⟨K, hK, h'⟩ := exists_argF_bound hα hβ
  have hπ := Real.pi_pos
  have hh := h_pos 0 hα hβ
  -- lower bounds for the powers
  set s := c / 4 with hs
  have hs0 : 0 < s := by positivity
  have hpow (e : ℝ) : ∃ m > 0, ∀ y : ℝ, s ^ 2 / 2 ≤ y → y ≤ 2 → m ≤ y ^ e := by
    refine ⟨((s ^ 2 / 2) ^ (-e) + 2 ^ (-e))⁻¹, by positivity, fun y h1 h2 => ?_⟩
    have hy : 0 < y := lt_of_lt_of_le (by positivity) h1
    have h3 := rpow_le_of_mem (e := -e) (a := s ^ 2 / 2) (b := 2) (x := 1) (y := y) (by positivity) one_pos (by linarith) (by linarith)
    rw [Real.one_rpow, mul_one, Real.rpow_neg hy.le] at h3
    exact inv_le_of_inv_le₀ (by positivity) h3
  obtain ⟨m₁, hm₁, h₁⟩ := hpow α
  obtain ⟨m₂, hm₂, h₂⟩ := hpow β
  refine ⟨2 / (1 + |ρ α β|) * (1 / 4) * (Real.pi / 2 * (m₁ * m₂) * s / h α β 0), by positivity, ⌈2 * K / s⌉₊,
    fun N hN _ j hj => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast j.pos
  have hj' := θ_mem hα hβ j
  have hsin : s ≤ Real.sin (θ α β N j) := by
    have h3 := (hnode N j).1
    rw [hs]; nlinarith
  have hF : 1 / 2 ≤ ‖F α β N (θ α β N j)‖ := by
    have h3 : 2 * K ≤ N * Real.sin (θ α β N j) := by
      calc 2 * K = 2 * K / s * s := by field_simp
        _ ≤ N * Real.sin (θ α β N j) := by gcongr; exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
    have h4 := (h' N _ hj' (by linarith)).2.2
    have h5 : K / (N * Real.sin (θ α β N j)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) two_pos]; linarith
    have h6 := norm_sub_norm_le 1 (F α β N (θ α β N j))
    rw [norm_one, norm_sub_rev] at h6; linarith
  have hw : m₁ * m₂ ≤ w α β (Real.cos (θ α β N j)) := by
    have h3 := cos_mem hj'
    have h4 : s ^ 2 ≤ (1 - Real.cos (θ α β N j)) * (1 + Real.cos (θ α β N j)) := by
      calc s ^ 2 ≤ Real.sin (θ α β N j) ^ 2 := by gcongr
        _ = _ := by rw [Real.sin_sq]; ring
    have h5 : 0 < 1 - Real.cos (θ α β N j) := by linarith [h3.2]
    have h6 : 0 < 1 + Real.cos (θ α β N j) := by linarith [h3.1]
    exact mul_le_mul (h₁ _ (by nlinarith) (by linarith)) (h₂ _ (by nlinarith) (by linarith)) hm₂.le
      (Real.rpow_nonneg h5.le _)
  have hν : ν α β N ≤ N * (1 + |ρ α β|) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast j.pos
    rw [ν]; nlinarith [le_abs_self (ρ α β), abs_nonneg (ρ α β)]
  have hν0 := ν_pos hα hβ (k := N) j.pos
  have hP : (P 0 α β).eval (Real.cos (θ α β N j)) = 1 := by simp [P]
  have hw0 : 0 < w α β (Real.cos (θ α β N j)) := w_cos_pos hj'
  rw [V_eq_S hα hβ, S, Fin.val_zero, eval_p hα hβ, hP, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by have := hs0.le.trans hsin; positivity), div_pow, Real.sq_sqrt hh.le, one_pow]
  calc _ = 2 / (N * (1 + |ρ α β|)) * (1 / 2) ^ 2 * (Real.pi / 2 * (m₁ * m₂) * s * (1 / h α β 0)) := by field_simp; ring
    _ ≤ _ := by gcongr

end Jacobi
