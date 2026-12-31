import Jacobi.Impl

open Matrix WithLp
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {μ ν : Type*} [Fintype μ] [DecidableEq μ] [Fintype ν] [DecidableEq ν]

/-! ### Exact amplitude amplification -/

/-- `r` rounds of amplitude amplification for the circuit `W` with the reflection `Z` -/
def amplify (W Z : Matrix μ μ ℂ) : ℕ → Matrix μ μ ℂ
  | 0 => W
  | r + 1 => W * (Z * (Wᴴ * (Z * amplify W Z r)))

/-- The blocks of `amplify W Z r` and of `Wᴴ * amplify W Z r`, as functions of the block `T` of `W` -/
def rounds (T : Matrix ν ν ℂ) : ℕ → Matrix ν ν ℂ × Matrix ν ν ℂ
  | 0 => (T, 1)
  | r + 1 =>
    let D := (2 : ℂ) • (Tᴴ * (rounds T r).1) - (rounds T r).2
    ((2 : ℂ) • (T * D) - (rounds T r).1, D)

variable {W : Matrix μ μ ℂ} {E : Matrix μ ν ℂ}

lemma amplify_unitary {Z : Matrix μ μ ℂ} (hW : Wᴴ * W = 1) (hZ : Zᴴ * Z = 1) :
    ∀ r, (amplify W Z r)ᴴ * amplify W Z r = 1 := by
  have key {A B : Matrix μ μ ℂ} (hA : Aᴴ * A = 1) (hB : Bᴴ * B = 1) : (A * B)ᴴ * (A * B) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ A, hA, Matrix.one_mul, hB]
  have hW' : Wᴴᴴ * Wᴴ = 1 := by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hW
  intro r
  induction r with
  | zero => exact hW
  | succ r ih => exact key hW (key hZ (key hW' (key hZ ih)))

lemma amplify_block (hW : Wᴴ * W = 1) (hE : Eᴴ * E = 1) (r : ℕ) :
    (Eᴴ * (amplify W (1 - (2 : ℂ) • (E * Eᴴ)) r * E), Eᴴ * (Wᴴ * (amplify W (1 - (2 : ℂ) • (E * Eᴴ)) r * E))) =
      rounds (Eᴴ * (W * E)) r := by
  have hZ (Y : Matrix μ ν ℂ) : (1 - (2 : ℂ) • (E * Eᴴ)) * Y = Y - (2 : ℂ) • (E * (Eᴴ * Y)) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_assoc]
  have hE' (Y : Matrix ν ν ℂ) : Eᴴ * (E * Y) = Y := by rw [← Matrix.mul_assoc, hE, Matrix.one_mul]
  have hW1 (Y : Matrix μ ν ℂ) : Wᴴ * (W * Y) = Y := by rw [← Matrix.mul_assoc, hW, Matrix.one_mul]
  have hW2 (Y : Matrix μ ν ℂ) : W * (Wᴴ * Y) = Y := by rw [← Matrix.mul_assoc, mul_eq_one_comm.1 hW, Matrix.one_mul]
  induction r with
  | zero => simp only [amplify, rounds, hW1, hE]
  | succ r ih =>
    rw [rounds, ← ih]
    set X := amplify W (1 - (2 : ℂ) • (E * Eᴴ)) r * E
    have h1 : amplify W (1 - (2 : ℂ) • (E * Eᴴ)) (r + 1) * E = W * ((1 - (2 : ℂ) • (E * Eᴴ)) * (Wᴴ *
        ((1 - (2 : ℂ) • (E * Eᴴ)) * X))) := by simp only [amplify, X, Matrix.mul_assoc]
    have h2 : (Eᴴ * (W * E))ᴴ = Eᴴ * (Wᴴ * E) := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [h1, h2]
    simp only [hZ, hW1, hW2, hE', Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_assoc]
    exact Prod.ext (by dsimp only; module) (by dsimp only; module)

lemma rounds_smul {V : Matrix ν ν ℂ} (hV : Vᴴ * V = 1) (φ : ℝ) (r : ℕ) :
    rounds ((Real.sin φ : ℂ) • V) r = (((-1) ^ r * Real.sin ((2 * r + 1) * φ) : ℂ) • V, ((-1) ^ r * Real.cos (2 * r * φ) : ℂ) • 1) := by
  induction r with
  | zero => simp [rounds]
  | succ r ih =>
    have h1 : Complex.cos (2 * (r + 1) * φ) = Complex.cos (2 * r * φ) - 2 * Complex.sin φ * Complex.sin ((2 * r + 1) * φ) := by
      have := Complex.cos_sub_cos (2 * (r + 1) * φ) (2 * r * φ)
      rw [show (2 * (r + 1) * φ + 2 * r * φ : ℂ) / 2 = (2 * r + 1) * φ by ring,
        show (2 * (r + 1) * φ - 2 * r * φ : ℂ) / 2 = φ by ring] at this
      linear_combination this
    have h2 : Complex.sin ((2 * (r + 1) + 1) * φ) = Complex.sin ((2 * r + 1) * φ) + 2 * Complex.sin φ * Complex.cos (2 * (r + 1) * φ) := by
      have := Complex.sin_sub_sin ((2 * (r + 1) + 1) * φ) ((2 * r + 1) * φ)
      rw [show ((2 * (r + 1) + 1) * φ - (2 * r + 1) * φ : ℂ) / 2 = φ by ring,
        show ((2 * (r + 1) + 1) * φ + (2 * r + 1) * φ : ℂ) / 2 = 2 * (r + 1) * φ by ring] at this
      linear_combination this
    have h3 : (2 : ℂ) • (((Real.sin φ : ℂ) • V)ᴴ * (((-1) ^ r * Real.sin ((2 * r + 1) * φ) : ℂ) • V)) -
        ((-1) ^ r * Real.cos (2 * r * φ) : ℂ) • (1 : Matrix ν ν ℂ) =
        ((-1) ^ (r + 1) * Real.cos (2 * (r + 1 : ℕ) * φ) : ℂ) • 1 := by
      rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul, smul_smul, ← sub_smul]
      congr 1
      push_cast
      rw [h1, Complex.star_def, ← Complex.ofReal_sin, Complex.conj_ofReal]
      ring
    rw [rounds, ih, h3]
    refine Prod.ext ?_ rfl
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul, ← sub_smul]
    congr 1
    push_cast
    rw [h2]
    ring

lemma norm_amp_sub_le {T T₀ : Matrix ν ν ℂ} {η : ℝ} (hT : ‖T‖ ≤ 1) (h : ‖T - T₀‖ ≤ η)
    (h₀ : ∀ r, ‖(rounds T₀ r).1‖ ≤ 1 ∧ ‖(rounds T₀ r).2‖ ≤ 1) (r : ℕ) :
    ‖(rounds T r).1 - (rounds T₀ r).1‖ ≤ 13 ^ r * η ∧ ‖(rounds T r).2 - (rounds T₀ r).2‖ ≤ 13 ^ r * η := by
  have hη : 0 ≤ η := (norm_nonneg _).trans h
  have key {A A₀ B B₀ : Matrix ν ν ℂ} {x : ℝ} (h1 : ‖A‖ ≤ 1) (h2 : ‖A - A₀‖ ≤ η) (h3 : ‖B - B₀‖ ≤ x) (h4 : ‖B₀‖ ≤ 1) :
      ‖A * B - A₀ * B₀‖ ≤ x + η := by
    rw [show A * B - A₀ * B₀ = A * (B - B₀) + (A - A₀) * B₀ by noncomm_ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) h1).trans h3)
    · exact (l2_opNorm_mul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) h4).trans h2)
  have two (A : Matrix ν ν ℂ) : ‖(2 : ℂ) • A‖ = 2 * ‖A‖ := by rw [norm_smul]; norm_num
  induction r with
  | zero => simpa [rounds] using ⟨h, hη⟩
  | succ r ih =>
    have h1 : (1 : ℝ) ≤ 13 ^ r := one_le_pow₀ (by norm_num)
    have h2 : ‖(rounds T (r + 1)).2 - (rounds T₀ (r + 1)).2‖ ≤ 3 * (13 ^ r * η) + 2 * η := by
      have h3 : (rounds T (r + 1)).2 - (rounds T₀ (r + 1)).2 =
          (2 : ℂ) • (Tᴴ * (rounds T r).1 - T₀ᴴ * (rounds T₀ r).1) - ((rounds T r).2 - (rounds T₀ r).2) := by
        simp only [rounds]; module
      have h4 := key (by rwa [l2_opNorm_conjTranspose]) (by rwa [← conjTranspose_sub, l2_opNorm_conjTranspose]) ih.1 (h₀ r).1
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [two]; linarith [ih.2]
    have h3 : ‖(rounds T (r + 1)).1 - (rounds T₀ (r + 1)).1‖ ≤ 7 * (13 ^ r * η) + 6 * η := by
      have h3 : (rounds T (r + 1)).1 - (rounds T₀ (r + 1)).1 =
          (2 : ℂ) • (T * (rounds T (r + 1)).2 - T₀ * (rounds T₀ (r + 1)).2) - ((rounds T r).1 - (rounds T₀ r).1) := by
        simp only [rounds]; module
      have h4 := key hT h h2 (h₀ (r + 1)).2
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [two]; linarith [ih.1]
    have h4 : 13 ^ (r + 1) * η = 13 * (13 ^ r * η) := by ring
    have h5 : η ≤ 13 ^ r * η := le_mul_of_one_le_left hη h1
    constructor <;> linarith

lemma norm_one_le : ‖(1 : Matrix ν ν ℂ)‖ ≤ 1 := norm_le_one_of_unitary (by simp)

/-- **Exact amplification.** If the block of `W` is close to `sin φ · V` for a unitary matrix `V` and an angle with
`(4r + 1) φ = π / 2`, then the block after `2r` rounds is close to `V`. -/
lemma norm_amplify_sub_le {V : Matrix ν ν ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) (hE : Eᴴ * E = 1) {φ η : ℝ} {r : ℕ}
    (hφ : (4 * r + 1) * φ = Real.pi / 2) (h : ‖Eᴴ * (W * E) - (Real.sin φ : ℂ) • V‖ ≤ η) :
    ‖Eᴴ * (amplify W (1 - (2 : ℂ) • (E * Eᴴ)) (2 * r) * E) - V‖ ≤ 13 ^ (2 * r) * η := by
  have hV1 := norm_le_one_of_unitary hV
  have hE1 := norm_le_one_of_unitary hE
  have h1 : ‖Eᴴ * (W * E)‖ ≤ 1 :=
    norm_mul_le_one (by rwa [l2_opNorm_conjTranspose]) (norm_mul_le_one (norm_le_one_of_unitary hW) hE1)
  have h2 (s : ℕ) : ‖(rounds ((Real.sin φ : ℂ) • V) s).1‖ ≤ 1 ∧ ‖(rounds ((Real.sin φ : ℂ) • V) s).2‖ ≤ 1 := by
    rw [rounds_smul hV]
    have h3 {x : ℝ} {A : Matrix ν ν ℂ} (hx : |x| ≤ 1) (hA : ‖A‖ ≤ 1) : ‖((-1) ^ s * x : ℂ) • A‖ ≤ 1 := by
      rw [norm_smul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Real.norm_eq_abs]
      nlinarith [abs_nonneg x, norm_nonneg A]
    exact ⟨h3 (Real.abs_sin_le_one _) hV1, h3 (Real.abs_cos_le_one _) norm_one_le⟩
  have h3 := (norm_amp_sub_le h1 h h2 (2 * r)).1
  rwa [← amplify_block hW hE, rounds_smul hV, show ((2 * (2 * r : ℕ) + 1) * φ : ℝ) = Real.pi / 2 by push_cast; linarith,
    Real.sin_pi_div_two, pow_mul, neg_one_sq, one_pow, Complex.ofReal_one, one_mul, one_smul] at h3

end Jacobi
