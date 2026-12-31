import Jacobi.Tame
import Jacobi.Amplitude

open Finset

noncomputable section

namespace Jacobi

variable {α β : ℝ} {I : Type*}

/-! ### The constants as functions of the degree -/

lemma eval_one_P_ratio (k : ℕ) : ∀ α β : ℝ, (k + 1) * (P (k + 1) α β).eval 1 = (k + α + 1) * (P k α β).eval 1 := by
  induction k with
  | zero => intro α β; rw [eval_one_P_succ]; simp [P]
  | succ k ih =>
    intro α β
    have h1 := ih (α + 1) (β + 1)
    have h2 : (k : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (k : ℝ) + 2 ≠ 0 := by positivity
    rw [eval_one_P_succ (k + 1) α β, eval_one_P_succ k α β]
    push_cast
    field_simp
    linear_combination (α + 1) * h1

lemma h_ratio (hα : -1 < α) (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) :
    h α β (k + 1) * ((k + 1) * (k + 2 * ρ α β) * ν α β (k + 1)) = h α β k * ((k + α + 1) * (k + β + 1) * ν α β k) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < k + 2 * ρ α β := by rw [ρ]; linarith
  have h2 := ν_pos hα hβ hk
  have h3 := ν_pos hα hβ (show 1 ≤ k + 1 by omega)
  have h4 := Real.Gamma_pos_of_pos h1
  have h5 : ((k.factorial : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [h, ite_eq_right (show k + 1 ≠ 0 by omega), ite_eq_right (show k ≠ 0 by omega)]
  rw [show ((k + 1 : ℕ) : ℝ) + α + 1 = (k + α + 1) + 1 by push_cast; ring, show ((k + 1 : ℕ) : ℝ) + β + 1 = (k + β + 1) + 1 by push_cast; ring,
    show ((k + 1 : ℕ) : ℝ) + 2 * ρ α β = (k + 2 * ρ α β) + 1 by push_cast; ring, Real.Gamma_add_one (s := k + α + 1) (by linarith),
    Real.Gamma_add_one (s := k + β + 1) (by linarith), Real.Gamma_add_one h1.ne', Nat.factorial_succ]
  push_cast
  field_simp

/-- the common factors of the ratios -/
lemma sqrt_h_ratio (hα : -1 < α) (hβ : -1 < β) {k : ℕ} (hk : 1 ≤ k) :
    √(h α β (k + 1)) = √(h α β k) * ((1 + (α + 1) / k) ^ (1 / 2 : ℝ) * (1 + (β + 1) / k) ^ (1 / 2 : ℝ) * (1 + 1 / k) ^ (-(1 / 2) : ℝ) *
      (1 + 2 * ρ α β / k) ^ (-(1 / 2) : ℝ) * (1 + ρ α β / k) ^ (1 / 2 : ℝ) * (1 + (ρ α β + 1) / k) ^ (-(1 / 2) : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have h1 (a : ℝ) (ha : 0 < k + a) : 0 < 1 + a / k ∧ k * (1 + a / k) = k + a := by
    have : k * (1 + a / k) = k + a := by field_simp
    exact ⟨pos_of_mul_pos_right (this ▸ ha) hk0.le, this⟩
  obtain ⟨p1, e1⟩ := h1 (α + 1) (by linarith)
  obtain ⟨p2, e2⟩ := h1 (β + 1) (by linarith)
  obtain ⟨p3, e3⟩ := h1 1 (by linarith)
  obtain ⟨p4, e4⟩ := h1 (2 * ρ α β) (by rw [ρ]; linarith)
  obtain ⟨p5, e5⟩ := h1 (ρ α β) (by rw [ρ]; linarith)
  obtain ⟨p6, e6⟩ := h1 (ρ α β + 1) (by rw [ρ]; linarith)
  have hh := h_pos k hα hβ
  have hr := h_ratio hα hβ hk
  rw [ν, ν, show ((k + 1 : ℕ) : ℝ) + ρ α β = k + (ρ α β + 1) by push_cast; ring, ← e3, ← e4, ← e5, ← e6, add_assoc (k : ℝ) α, ← e1, add_assoc (k : ℝ) β, ← e2] at hr
  generalize 1 + (α + 1) / k = x₁ at *
  generalize 1 + (β + 1) / k = x₂ at *
  generalize (1 + 1 / k : ℝ) = x₃ at *
  generalize 1 + 2 * ρ α β / k = x₄ at *
  generalize 1 + ρ α β / k = x₅ at *
  generalize 1 + (ρ α β + 1) / k = x₆ at *
  simp only [Real.rpow_neg p3.le, Real.rpow_neg p4.le, Real.rpow_neg p6.le, ← Real.sqrt_eq_rpow]
  rw [Real.sqrt_eq_iff_mul_self_eq (h_pos _ hα hβ).le (by positivity)]
  have q3 := Real.sqrt_pos.2 p3
  have q4 := Real.sqrt_pos.2 p4
  have q6 := Real.sqrt_pos.2 p6
  have h7 : h α β (k + 1) = h α β k * (x₁ * x₂ * x₅) / (x₃ * x₄ * x₆) := by
    rw [eq_div_iff (by positivity)]
    refine mul_left_cancel₀ (pow_ne_zero 3 hk0.ne') ?_
    linear_combination hr
  rw [h7]
  field_simp
  rw [Real.sq_sqrt hh.le, Real.sq_sqrt p1.le, Real.sq_sqrt p2.le, Real.sq_sqrt p3.le, Real.sq_sqrt p4.le, Real.sq_sqrt p5.le, Real.sq_sqrt p6.le]
  ring

lemma one_add_pos {a : ℝ} (ha : -1 < a) {k : ℕ} (hk : 1 ≤ k) : 0 < 1 + a / k := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  rw [show (1 : ℝ) + a / k = (k + a) / k by field_simp]
  exact div_pos (by linarith) (by linarith)

/-- The constants `g_k` -/
lemma tame_g (hα : -1 < α) (hβ : -1 < β) {p : I → ℕ} (hp : ∀ i, 1 ≤ p i) (cap : I → ℕ) : Tame p cap fun _ k => g α β k := by
  refine tame_of_ratio (a := ![α + 1, β + 1, 1, 2 * ρ α β, ρ α β, ρ α β + 1, ρ α β + 1 / 2]) (e := ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2), -(1 / 2), -(1 / 2), 1])
    (by simp [Fin.sum_univ_succ, ρ]; ring) (k₀ := 1) (fun k hk => ?_) hp cap
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ : -1 / 2 < ρ α β := by rw [ρ]; linarith
  have hν := ν_pos hα hβ hk
  have h1 := J_succ (s := ν α β k + 1 / 2) (by linarith)
  have h2 := sqrt_h_ratio hα hβ hk
  have h3 := Real.sqrt_pos.2 (h_pos k hα hβ)
  have h4 := Real.sqrt_pos.2 (h_pos (k + 1) hα hβ)
  have h5 : ν α β (k + 1) + 1 / 2 = ν α β k + 1 / 2 + 1 := by simp only [ν]; push_cast; ring
  have p5 := one_add_pos (a := ρ α β) (by linarith) hk
  have h6 : (ν α β k : ℝ) = k * (1 + ρ α β / k) := by rw [ν]; field_simp
  have h7 : J (ν α β k + 1 / 2) = J (ν α β k + 1 / 2 + 1) * ((1 + (ρ α β + 1 / 2) / k) / (1 + ρ α β / k)) := by
    have h8 : 2 * (ν α β k + 1 / 2) = 2 * k * (1 + (ρ α β + 1 / 2) / k) := by rw [ν]; field_simp; ring
    rw [h8, show 2 * k * (1 + (ρ α β + 1 / 2) / k) - 1 = 2 * k * (1 + ρ α β / k) by field_simp; ring] at h1
    rw [← mul_div_assoc, eq_div_iff p5.ne']
    refine mul_left_cancel₀ (show (2 * k : ℝ) ≠ 0 by positivity) ?_
    linear_combination -h1
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Real.rpow_one, mul_one]
  have hc (x : ℝ) : √(2 * Real.pi * x) = √(2 * Real.pi) * √x := Real.sqrt_mul (by positivity) _
  rw [g, g, h5, h7, c, c, hc, hc, h2]
  have h9 : (1 + ρ α β / k) ^ (-(1 / 2) : ℝ) = (1 + ρ α β / k) ^ (1 / 2 : ℝ) / (1 + ρ α β / k) := by
    rw [eq_div_iff p5.ne', ← Real.rpow_add_one p5.ne']; norm_num
  rw [h9]
  have p1 := Real.rpow_pos_of_pos (one_add_pos (a := α + 1) (by linarith) hk) (1 / 2)
  have p2 := Real.rpow_pos_of_pos (one_add_pos (a := β + 1) (by linarith) hk) (1 / 2)
  have p3 := Real.rpow_pos_of_pos (one_add_pos (a := 1) (by linarith) hk) (-(1 / 2))
  have p4 := Real.rpow_pos_of_pos (one_add_pos (a := 2 * ρ α β) (by linarith) hk) (-(1 / 2))
  have p5' := Real.rpow_pos_of_pos p5 (1 / 2)
  have p6 := Real.rpow_pos_of_pos (one_add_pos (a := ρ α β + 1) (by linarith) hk) (-(1 / 2))
  clear h2 h7 h9
  generalize (1 + (α + 1) / k : ℝ) ^ (1 / 2 : ℝ) = y₁ at *
  generalize (1 + (β + 1) / k : ℝ) ^ (1 / 2 : ℝ) = y₂ at *
  generalize (1 + 1 / k : ℝ) ^ (-(1 / 2) : ℝ) = y₃ at *
  generalize (1 + 2 * ρ α β / k : ℝ) ^ (-(1 / 2) : ℝ) = y₄ at *
  generalize (1 + ρ α β / k : ℝ) ^ (1 / 2 : ℝ) = y₅ at *
  generalize (1 + (ρ α β + 1) / k : ℝ) ^ (-(1 / 2) : ℝ) = y₆ at *
  generalize (1 + ρ α β / k : ℝ) = x₅ at *
  generalize (1 + (ρ α β + 1 / 2) / k : ℝ) = x₇ at *
  field_simp

/-- The value of the orthonormal polynomial at the end `x = 1`, without the power of `k` -/
lemma tame_H (hα : -1 < α) (hβ : -1 < β) {p : I → ℕ} (hp : ∀ i, 1 ≤ p i) (cap : I → ℕ) :
    Tame p cap fun _ k => (P k α β).eval 1 / √(h α β k) / (max k 1 : ℕ) ^ (α + 1 / 2) := by
  refine tame_of_ratio (a := ![α + 1, β + 1, 1, 2 * ρ α β, ρ α β, ρ α β + 1]) (e := ![-(1 / 2), 1 / 2, α + 1, -(1 / 2), 1 / 2, -(1 / 2)])
    (by simp [Fin.sum_univ_succ, ρ]; ring) (k₀ := 1) (fun k hk => ?_) hp cap
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hρ : -1 / 2 < ρ α β := by rw [ρ]; linarith
  have h1 := eval_one_P_ratio k α β
  have h2 := sqrt_h_ratio hα hβ hk
  have h3 := Real.sqrt_pos.2 (h_pos k hα hβ)
  have p1 := one_add_pos (a := α + 1) (by linarith) hk
  have p3 := one_add_pos (a := 1) (by linarith) hk
  have h4 : (P k α β).eval 1 = (P (k + 1) α β).eval 1 * ((1 + 1 / k) / (1 + (α + 1) / k)) := by
    rw [← mul_div_assoc, eq_div_iff p1.ne']; field_simp; linear_combination -h1
  have h5 : ((max (k + 1) 1 : ℕ) : ℝ) ^ (α + 1 / 2) = ((max k 1 : ℕ) : ℝ) ^ (α + 1 / 2) * (1 + 1 / k) ^ (α + 1 / 2) := by
    rw [max_eq_left (by omega), max_eq_left hk, ← Real.mul_rpow (by positivity) p3.le]; congr 1; push_cast; field_simp
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, mul_one]
  rw [h2, h5, h4]
  have h6 : (1 + 1 / k : ℝ) ^ (α + 1) = (1 + 1 / k) ^ (-(1 / 2) : ℝ) * (1 + 1 / k) ^ (α + 1 / 2) * (1 + 1 / k) := by
    rw [← Real.rpow_add p3, ← Real.rpow_add_one p3.ne']; congr 1; ring
  have h7 : (1 + (α + 1) / k) ^ (-(1 / 2) : ℝ) = (1 + (α + 1) / k) ^ (1 / 2 : ℝ) / (1 + (α + 1) / k) := by
    rw [eq_div_iff p1.ne', ← Real.rpow_add_one p1.ne']; norm_num
  rw [h6, h7]
  have q1 := Real.rpow_pos_of_pos p1 (1 / 2)
  have q2 := Real.rpow_pos_of_pos (one_add_pos (a := β + 1) (by linarith) hk) (1 / 2)
  have q3 := Real.rpow_pos_of_pos p3 (-(1 / 2))
  have q3' := Real.rpow_pos_of_pos p3 (α + 1 / 2)
  have q4 := Real.rpow_pos_of_pos (one_add_pos (a := 2 * ρ α β) (by linarith) hk) (-(1 / 2))
  have q5 := Real.rpow_pos_of_pos (one_add_pos (a := ρ α β) (by linarith) hk) (1 / 2)
  have q6 := Real.rpow_pos_of_pos (one_add_pos (a := ρ α β + 1) (by linarith) hk) (-(1 / 2))
  have q7 : 0 < ((max k 1 : ℕ) : ℝ) ^ (α + 1 / 2) := Real.rpow_pos_of_pos (by positivity) _
  clear h2 h4 h5 h6 h7
  generalize (1 + (α + 1) / k : ℝ) ^ (1 / 2 : ℝ) = y₁ at *
  generalize (1 + (β + 1) / k : ℝ) ^ (1 / 2 : ℝ) = y₂ at *
  generalize (1 + 1 / k : ℝ) ^ (-(1 / 2) : ℝ) = y₃ at *
  generalize (1 + 1 / k : ℝ) ^ (α + 1 / 2) = y₇ at *
  generalize (1 + 2 * ρ α β / k : ℝ) ^ (-(1 / 2) : ℝ) = y₄ at *
  generalize (1 + ρ α β / k : ℝ) ^ (1 / 2 : ℝ) = y₅ at *
  generalize (1 + (ρ α β + 1) / k : ℝ) ^ (-(1 / 2) : ℝ) = y₆ at *
  generalize (1 + (α + 1) / k : ℝ) = x₁ at *
  generalize (1 + 1 / k : ℝ) = x₃ at *
  field_simp

end Jacobi
