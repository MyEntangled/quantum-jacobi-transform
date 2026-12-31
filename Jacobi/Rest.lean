import Jacobi.Entries
import Jacobi.Remainder

open Finset

noncomputable section

namespace Jacobi

variable {α β : ℝ} {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)}

namespace Pair

variable {n : I → ℕ} {k i : ∀ ι, X ι → ℕ} (H : Pair S D n k i)

include H

/-- **The signal can be computed.** -/
lemma signal (hα : -1 < α) (hβ : -1 < β) : Good S D fun ι x _ => Jacobi.S α β (k ι x) (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) := by
  classical
  refine .of_approx fun A => ?_
  obtain ⟨C₂, h⟩ := H.far_approx hα hβ A
  let e : ∀ ι, X ι → Prop := fun ι x => (C₂ * S.p ι : ℝ) ≤ 2 ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)
  obtain ⟨f, h1, h2⟩ := h (fun ι => {x ∈ D ι | e ι x}) (fun ι x hx => hx.1) fun ι x hx => hx.2
  have h3 := (H.mono (D' := fun ι => {x ∈ D ι | ¬e ι x}) fun ι x hx => hx.1).near hα hβ (C₂ := C₂) fun ι x hx => (not_le.1 hx.2).le
  obtain ⟨B, hB⟩ := H.bound
  have h4 : Good S D fun ι x _ => if e ι x then 1 else 0 := by
    refine (Good.int_table H.q hB (fun ι j _ => if (C₂ * S.p ι : ℝ) ≤ 2 ^ j then 1 else 0) fun _ => ⟨0, fun _ _ _ _ _ => by split_ifs <;> simp⟩).congr
      fun ι x hx _ => ?_
    simp only [e, zpow_sub₀ (two_ne_zero (α := ℝ)), zpow_add₀ (two_ne_zero (α := ℝ))]
    norm_cast
  refine ⟨_, h4.ite h1 h3, fun ι _ _ x hx => ?_⟩
  by_cases h5 : e ι x
  · simp only [h5, ite_true]; exact h2 ι x ⟨hx, h5⟩
  · simp only [h5, ite_false, sub_self, abs_zero]; positivity

end Pair

/-- The entries `V_{kj}` as a function of natural numbers -/
def Vn (α β : ℝ) (N k j : ℕ) : ℝ := √(2 / ν α β N) * ‖F α β N (node α β N j)‖ * Jacobi.S α β k (node α β N j)

lemma V_eq_Vn (hα : -1 < α) (hβ : -1 < β) {N : ℕ} (k j : Fin N) : V α β N k j = Vn α β N k j := by
  rw [V_eq_S hα hβ, Vn, node_eq]

/-- The entries `L_{kj}`, but with the same formula also for `k = 0` -/
def Ln (α β : ℝ) (N k j : ℕ) : ℝ := √(2 / N) * Real.cos (Real.pi * k * (j + 1 / 2) / N + a α β N k * b α β N j)

namespace Pair

variable {n : I → ℕ} {k i : ∀ ι, X ι → ℕ} (H : Pair S D n k i)

include H

lemma entry_V (hα : -1 < α) (hβ : -1 < β) : Good S D fun ι x _ => √(2 ^ (n ι + 1)) * Vn α β (2 ^ (n ι + 1)) (k ι x) (i ι x) := by
  have h1 := (tame_nodes hα hβ (p := S.p) (n := fun ι => n ι + 1) S.one_le (fun _ => Nat.le_add_left _ _)).2.good H.li fun ι x hx => H.size_i_le hx
  have h2 : Good S D fun ι _ _ => √(2 ^ (n ι + 1)) * √(2 / ν α β (2 ^ (n ι + 1))) := .const (fun ι _ => √(2 ^ (n ι + 1)) * √(2 / ν α β (2 ^ (n ι + 1)))) fun _ => ⟨1, fun ι _ _ => by
    have h3 := sqrt_two_div_ν_le hα hβ (Nat.one_le_two_pow (n := n ι + 1))
    have h4 : (0 : ℝ) < √(2 ^ (n ι + 1)) := by positivity
    push_cast at h3
    rw [abs_of_nonneg (by positivity), one_mul]
    have h5 : (2 : ℝ) ^ 1 ≤ 2 ^ S.p ι := pow_le_pow_right₀ one_le_two (S.one_le ι)
    calc _ ≤ √(2 ^ (n ι + 1)) * (2 / √(2 ^ (n ι + 1))) := mul_le_mul_of_nonneg_left h3 h4.le
      _ = 2 ^ 1 := by field_simp
      _ ≤ _ := h5⟩
  exact ((h2.mul h1).mul (H.signal hα hβ)).congr fun ι x _ _ => by rw [Vn]; ring

lemma entry_L (hα : -1 < α) (hβ : -1 < β) : Good S D fun ι x _ => √(2 ^ (n ι + 1)) * Ln α β (2 ^ (n ι + 1)) (k ι x) (i ι x) := by
  have hν (ι) : (2 : ℝ) ^ (n ι + 1) / 2 ≤ ν α β (2 ^ (n ι + 1)) := by
    have := ν_ge hα hβ (Nat.one_le_two_pow (n := n ι + 1)); push_cast at this; exact this
  have hT1 := (H.rpow 1).congr (g := fun ι x _ => (2 : ℝ) ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) fun ι x _ _ => Real.rpow_one _
  have h2 : Good S D fun ι _ _ => 2 ^ (n ι + 1) / ν α β (2 ^ (n ι + 1)) := .const (fun ι _ => 2 ^ (n ι + 1) / ν α β (2 ^ (n ι + 1))) fun _ => ⟨1, fun ι _ _ => by
    have h3 := hν ι
    have h4 : (0 : ℝ) < 2 ^ (n ι + 1) := by positivity
    rw [abs_of_nonneg (div_nonneg h4.le (by linarith)), one_mul, div_le_iff₀ (by linarith)]
    have h5 : (2 : ℝ) ^ 1 ≤ 2 ^ S.p ι := pow_le_pow_right₀ one_le_two (S.one_le ι)
    nlinarith⟩
  have h3 := H.li.man.add (H.li.two_pow_neg.const_mul (1 / 2))
  have h4 : Good S D fun ι x _ => Real.pi * k ι x * (i ι x + 1 / 2) / 2 ^ (n ι + 1) + a α β (2 ^ (n ι + 1)) (k ι x) * b α β (2 ^ (n ι + 1)) (i ι x) := by
    refine ((((H.lk.man.mul h3).mul hT1).const_mul Real.pi).add ((h2.mul ((Good.real 1).sub (H.lk.man.mul H.k_scale))).mul
      (((h3.mul H.i_scale).const_mul (Real.pi * ρ α β)).sub (.real (χ α))))).congr fun ι x _ _ => ?_
    have h5 : ν α β (2 ^ (n ι + 1)) ≠ 0 := by have := hν ι; have : (0 : ℝ) < 2 ^ (n ι + 1) := by positivity
                                              linarith
    rw [a, b]; push_cast; field_simp
  refine ((GoodC.exp h4).1.const_mul √2).congr fun ι x _ _ => ?_
  rw [Complex.exp_ofReal_mul_I_re, Ln, ← mul_assoc, ← Real.sqrt_mul (by positivity)]
  push_cast
  congr 2; field_simp

end Pair

end Jacobi
