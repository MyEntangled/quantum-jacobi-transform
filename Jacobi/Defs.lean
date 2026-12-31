import Mathlib

open Polynomial Set MeasureTheory

noncomputable section

namespace Jacobi

/-! ### The transform -/

/-- The weight function `w(x) = (1 - x)^α (1 + x)^β`. -/
def w (α β x : ℝ) : ℝ := (1 - x) ^ α * (1 + x) ^ β

/-- `p` is the family of orthonormal polynomials of the weight `w`, where `p k` has degree `k`
and a positive leading coefficient. -/
structure IsOrthonormal (α β : ℝ) (p : ℕ → ℝ[X]) : Prop where
  natDegree (k : ℕ) : (p k).natDegree = k
  leadingCoeff_pos (k : ℕ) : 0 < (p k).leadingCoeff
  integral (k l : ℕ) :
    ∫ x in (-1)..1, (p k).eval x * (p l).eval x * w α β x = if k = l then 1 else 0

/-- The orthonormal polynomials `p₀, p₁, …` of the weight `w`. -/
def p (α β : ℝ) : ℕ → ℝ[X] := Classical.epsilon (IsOrthonormal α β)

/-- `θ` is the increasing list of the angles `0 < θ₀ < … < θ_{N-1} < π` for which
`x_j = cos θ_j` is a zero of `p_N`. -/
def IsNodes (α β : ℝ) (N : ℕ) (θ : Fin N → ℝ) : Prop :=
  StrictMono θ ∧ ∀ j, θ j ∈ Ioo 0 Real.pi ∧ (p α β N).eval (Real.cos (θ j)) = 0

/-- The angles of the Gauss nodes. -/
def θ (α β : ℝ) (N : ℕ) : Fin N → ℝ := Classical.epsilon (IsNodes α β N)

/-- `lam` are the Gauss weights: the quadrature is exact up to the degree `2N - 1`. -/
def IsWeights (α β : ℝ) (N : ℕ) (lam : Fin N → ℝ) : Prop :=
  ∀ f : ℝ[X], f.natDegree ≤ 2 * N - 1 →
    ∑ j, lam j * f.eval (Real.cos (θ α β N j)) = ∫ x in (-1)..1, f.eval x * w α β x

/-- The Gauss weights. -/
def lam (α β : ℝ) (N : ℕ) : Fin N → ℝ := Classical.epsilon (IsWeights α β N)

/-- The Jacobi transform `V_{kj} = √λ_j p_k(x_j)`. -/
def V (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  .of fun k j => √(lam α β N j) * (p α β k).eval (Real.cos (θ α β N j))

/-! ### The signal -/

/-- `ρ = (α + β + 1) / 2` -/
def ρ (α β : ℝ) : ℝ := (α + β + 1) / 2

/-- `ν_k = k + ρ` -/
def ν (α β : ℝ) (k : ℕ) : ℝ := k + ρ α β

/-- `χ = (2α + 1) π / 4` -/
def χ (α : ℝ) : ℝ := (2 * α + 1) * (Real.pi / 4)

/-- `S_k(θ) = √(π/2 · w(cos θ) sin θ) · p_k(cos θ)` -/
def S (α β : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  √(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) * (p α β k).eval (Real.cos θ)

/-- `z = e^{iθ}` -/
def z (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

/-- `r(v) = √(1 - z² + v²)` with the principal root -/
def r (θ v : ℝ) : ℂ := Complex.sqrt (1 - z θ ^ 2 + v ^ 2)

/-- `τ(v) = (z + v r(v)) / (1 + v²)` -/
def τ (θ v : ℝ) : ℂ := (z θ + v * r θ v) / (1 + v ^ 2)

/-- `B_s(v) = √(1 + v²) (1 - s τ(v)) / (1 - s z)` for the sign `s = ±1`. In the manuscript,
`B_-` is `B 1` and `B_+` is `B (-1)`. -/
def B (s θ v : ℝ) : ℂ := √(1 + v ^ 2) * ((1 - s * τ θ v) / (1 - s * z θ))

/-- `A(v, θ) = B_-(v)^α B_+(v)^β r(0) / r(v)`. The principal powers are continuous in `v`, because
`B_∓(v)` never lies on the negative real axis (`B_mem_slitPlane`). -/
def A (α β v θ : ℝ) : ℂ := B 1 θ v ^ (α : ℂ) * B (-1) θ v ^ (β : ℂ) * (r θ 0 / r θ v)

/-- The squared norm `h_k` of the classical Jacobi polynomial. For `k = 0`, the product
`2 ν_0 Γ(2ρ)` means `Γ(2ρ + 1)`. -/
def h (α β : ℝ) (k : ℕ) : ℝ :=
  2 ^ (2 * ρ α β) * (Real.Gamma (k + α + 1) * Real.Gamma (k + β + 1)) /
    (k.factorial * if k = 0 then Real.Gamma (2 * ρ α β + 1)
      else 2 * ν α β k * Real.Gamma (k + 2 * ρ α β))

/-- `c_k = 2^ρ / √(2π h_k)` -/
def c (α β : ℝ) (k : ℕ) : ℝ := 2 ^ ρ α β / √(2 * Real.pi * h α β k)

/-- The signal `F_k(θ) = c_k ∫ A(v, θ) / (1 + v²)^(ν_k + 1/2) dv`. -/
def F (α β : ℝ) (k : ℕ) (θ : ℝ) : ℂ :=
  c α β k * ∫ v : ℝ, A α β v θ / ((1 + v ^ 2) ^ (ν α β k + 1 / 2) : ℝ)

end Jacobi
