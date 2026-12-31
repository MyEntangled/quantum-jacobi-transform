import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### The operator norm -/

variable {l m n k : Type*} [Fintype l] [Fintype m] [Fintype n] [Fintype k] [DecidableEq n] [DecidableEq k]

lemma sum_norm_mulVec_le (A : Matrix m n ℂ) (ψ : n → ℂ) :
    ∑ x, ‖(A *ᵥ ψ) x‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ y, ‖ψ y‖ ^ 2 := by
  have h := pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_mulVec A ψ) 2
  rwa [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h

lemma norm_le_of_forall {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : n → ℂ, ‖WithLp.toLp 2 (A *ᵥ ψ)‖ ≤ c * ‖WithLp.toLp 2 ψ‖) : ‖A‖ ≤ c := by
  rw [l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ hc fun ψ => h ψ

lemma norm_le_of_sum {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ψ : n → ℂ, ∑ x, ‖(A *ᵥ ψ) x‖ ^ 2 ≤ c ^ 2 * ∑ y, ‖ψ y‖ ^ 2) : ‖A‖ ≤ c := by
  refine norm_le_of_forall hc fun ψ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact h ψ

lemma norm_le_one_of_unitary [DecidableEq m] {A : Matrix m n ℂ} (h : Aᴴ * A = 1) : ‖A‖ ≤ 1 := by
  have h1 := l2_opNorm_conjTranspose_mul_self A
  have h2 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]; simp
  rw [h] at h1
  nlinarith [norm_nonneg A]

lemma norm_mul_le_one {l : Type*} [Fintype l] [DecidableEq l] [DecidableEq m] {A : Matrix l m ℂ} {B : Matrix m n ℂ}
    (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 :=
  (l2_opNorm_mul _ _).trans (by nlinarith [norm_nonneg A, norm_nonneg B])

/-- A matrix that consists of equal blocks on the diagonal has at most the norm of the block. -/
lemma norm_le_of_split {r a b : Type*} [Fintype r] [DecidableEq r] [Fintype a] [Fintype b] [DecidableEq b]
    (s : m ≃ r × a) (t : n ≃ r × b) {A : Matrix m n ℂ} (X : Matrix a b ℂ)
    (h : ∀ x y, A (s.symm x) (t.symm y) = if x.1 = y.1 then X x.2 y.2 else 0) : ‖A‖ ≤ ‖X‖ := by
  refine norm_le_of_sum (norm_nonneg _) fun ψ => ?_
  have h1 (x : r × a) : (A *ᵥ ψ) (s.symm x) = (X *ᵥ fun y => ψ (t.symm (x.1, y))) x.2 := by
    rw [mulVec, dotProduct, ← t.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x.1]
    · simp [h, mulVec, dotProduct]
    · intro y _ hy; simp [h, hy.symm]
    · simp
  rw [← s.symm.sum_comp, ← t.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  simp only [h1]
  exact Finset.sum_le_sum fun x _ => sum_norm_mulVec_le X _

lemma norm_submatrix_le (A : Matrix m n ℂ) {f : l → m} {g : k → n} (hf : f.Injective) (hg : g.Injective) :
    ‖A.submatrix f g‖ ≤ ‖A‖ := by
  classical
  refine norm_le_of_sum (norm_nonneg _) fun ψ => ?_
  let φ : n → ℂ := Function.extend g ψ 0
  have h0 (y : n) (hy : y ∉ Set.range g) : φ y = 0 := Function.extend_apply' _ _ _ (by simpa using hy)
  have h1 (x : l) : (A.submatrix f g *ᵥ ψ) x = (A *ᵥ φ) (f x) := by
    rw [mulVec, dotProduct, mulVec, dotProduct]
    exact Fintype.sum_of_injective g hg _ _ (fun y hy => by rw [h0 y hy, mul_zero]) fun y => by simp [φ, hg.extend_apply]
  have h2 : ∑ y, ‖φ y‖ ^ 2 = ∑ y, ‖ψ y‖ ^ 2 :=
    (Fintype.sum_of_injective g hg _ _ (fun y hy => by rw [h0 y hy]; simp) fun y => by simp [φ, hg.extend_apply]).symm
  simp only [h1, ← h2]
  refine le_trans ?_ (sum_norm_mulVec_le A φ)
  rw [← Finset.sum_image (f := fun x => ‖(A *ᵥ φ) x‖ ^ 2) hf.injOn]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity

/-- **Schur test.** A matrix with a profile `|G k j| ≤ √(P k j Q k j)`, where all sums of `P` over `j` and
of `Q` over `k` are at most `c`, has at most the norm `c`. -/
lemma norm_le_of_profile {A : Matrix m n ℂ} {c : ℝ} (hc : 0 ≤ c) (P Q : m → n → ℝ) (hP : ∀ x y, 0 ≤ P x y)
    (hQ : ∀ x y, 0 ≤ Q x y) (h : ∀ x y, ‖A x y‖ ^ 2 ≤ P x y * Q x y) (h1 : ∀ x, ∑ y, P x y ≤ c)
    (h2 : ∀ y, ∑ x, Q x y ≤ c) : ‖A‖ ≤ c := by
  refine norm_le_of_sum hc fun ψ => ?_
  have h3 (x : m) : ‖(A *ᵥ ψ) x‖ ^ 2 ≤ c * ∑ y, Q x y * ‖ψ y‖ ^ 2 := by
    have h4 : ‖(A *ᵥ ψ) x‖ ≤ ∑ y, √(P x y) * (√(Q x y) * ‖ψ y‖) := by
      refine norm_sum_le_of_le _ fun y _ => ?_
      rw [norm_mul, ← mul_assoc, ← Real.sqrt_mul (hP x y)]
      gcongr
      exact Real.le_sqrt_of_sq_le (h x y)
    calc ‖(A *ᵥ ψ) x‖ ^ 2 ≤ (∑ y, √(P x y) * (√(Q x y) * ‖ψ y‖)) ^ 2 := by gcongr
      _ ≤ (∑ y, √(P x y) ^ 2) * ∑ y, (√(Q x y) * ‖ψ y‖) ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ y, P x y) * ∑ y, Q x y * ‖ψ y‖ ^ 2 := by simp only [mul_pow, Real.sq_sqrt (hP _ _), Real.sq_sqrt (hQ _ _)]
      _ ≤ _ := by
        gcongr
        · exact Finset.sum_nonneg fun y _ => mul_nonneg (hQ x y) (by positivity)
        · exact h1 x
  calc ∑ x, ‖(A *ᵥ ψ) x‖ ^ 2 ≤ ∑ x, c * ∑ y, Q x y * ‖ψ y‖ ^ 2 := Finset.sum_le_sum fun x _ => h3 x
    _ = c * ∑ y, (∑ x, Q x y) * ‖ψ y‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]; simp only [Finset.sum_mul]
    _ ≤ c * ∑ y, c * ‖ψ y‖ ^ 2 := by gcongr with y; exact h2 y
    _ = _ := by rw [← Finset.mul_sum]; ring

end Jacobi
