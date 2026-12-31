import Jacobi.Digital

open Finset Matrix

noncomputable section

namespace Jacobi

/-! ### The number of gates for one step -/

variable {m p : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))}

/-- **The size of one step.** It contains one Fourier transform. The number of further gates is linear in the number of qubits and cubic in the number of digits. -/
lemma exact_step (C₀ C : ℕ) (hp : 1 ≤ p) {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {G : Set (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)} (hζ : Has G ζ)
    (hG : Reach (C * p ^ 2) {f | f ∈ (wireIdx m p hp).list C₀ C} (C * p ^ 3) (C * p ^ 2) G) (hS : S.card ≤ (p + 1) ^ 2) (A : unitaryGroup (Fin 2) ℂ)
    (φ : Fin (m + 2) → ℝ) (φ' : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) :
    Exact (m + 2) (blocks (oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ (digitCtrl (3 * p) ζ ((wireIdx m p hp).nearDigit C₀))))) 1
      ((200000 * (C₀ + C + 1) * (m + p ^ 3) : ℕ) : ℝ) (30000 * (C₀ + C + 1) * (m + p ^ 2)) := by
  have h5 := avail_l₅ (M := m + 2) C₀ C hp hζ hG φ' ψ Φ
  obtain ⟨c, hc⟩ : ∃ c, c = C₀ + C + 1 := ⟨_, rfl⟩
  rw [← hc] at h5 ⊢
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have hc1 (q : ℕ) : q ≤ c * q := Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hc1 m
  have h2 := hc1 S.card
  have h3 := Nat.mul_le_mul_left c hp2
  have h4 := Nat.mul_le_mul_left c hp3
  have h6 := Nat.mul_le_mul_left c hp
  have h7 : c * S.card ≤ 4 * (c * p ^ 2) := by nlinarith [Nat.mul_le_mul_left c hS]
  have h8 {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} {G : Set (Bits κ → Fin 2)} (h : Comp (wires κ) k G) (hk : k ≤ 20 * (m + 3) + S.card) :
      Avail (m + 2) G ((3000 * c * (m + p ^ 3 + S.card) : ℕ) : ℝ) (3000 * c * (m + p ^ 2 + S.card)) (3000 * c * (m + p ^ 2)) := by
    refine (Avail.of_comp h).mono subset_rfl ?_ ?_ (Nat.zero_le _)
    · norm_cast; simp only [mul_add, mul_assoc] at *; omega
    · simp only [mul_add, mul_assoc] at *; omega
  refine (exact_oneStep A (h8 comp_f₁ (by omega)) (h8 comp_f₂ (by omega)) (h8 (comp_l₃ φ) (by omega)) (h8 comp_f₄ (by omega)) h5 (h8 comp_f₆ (by omega))).mono ?_ ?_
  · rw [length_l₃, length_l₅, Fintype.card_fin]
    norm_cast; simp only [mul_add, mul_assoc] at *; omega
  · simp only [mul_add, mul_assoc] at *; omega

end Jacobi
