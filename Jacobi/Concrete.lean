import Jacobi.Step

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### The Hadamard gate -/

/-- The Hadamard gate is a reflection `A X A†`. -/
lemma exists_hadamard : ∃ A : unitaryGroup (Fin 2) ℂ, ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ) := by
  set φ := Real.pi / 4 * (3 / 2)
  have h1 : Real.sin (2 * φ) = 1 / √2 := by
    rw [show 2 * φ = Real.pi - Real.pi / 4 by simp only [φ]; ring, Real.sin_pi_sub, Real.sin_pi_div_four, Real.sqrt_div_self']
  have h2 : Real.cos (2 * φ) = -(1 / √2) := by
    rw [show 2 * φ = Real.pi - Real.pi / 4 by simp only [φ]; ring, Real.cos_pi_sub, Real.cos_pi_div_four, Real.sqrt_div_self']
  rw [Real.sin_two_mul] at h1
  rw [Real.cos_two_mul'] at h2
  have h3 := Real.sin_sq_add_cos_sq φ
  refine ⟨⟨!![(Real.cos φ : ℂ), Real.sin φ; Real.sin φ, -Real.cos φ], ?_⟩, fun a a' => ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal] <;>
      norm_cast <;> first | linear_combination h3 | ring
  · fin_cases a <;> fin_cases a' <;> simp [cond, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal, -one_div] <;>
      norm_cast <;>
      first | linear_combination h1 | linear_combination -h2 | linear_combination -h1

/-! ### The random coins of the circuit -/

variable {m n W : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))}

/-- The random coins. The first coin chooses the branch. The next coins belong to the wave part: one coin for the reflection of the label,
and one coin for each pair of qubits in `S`. The last coins belong to the ends: the coins that connect two positions and the coins that select a digit. -/
abbrev Coins (m W : ℕ) (S : Finset (Fin (m + 1) × Fin (m + 2))) : Type := Unit ⊕ (Unit ⊕ S) ⊕ (Fin (m + 3) ⊕ Unit) ⊕ Fin (W + 1)

namespace Coins

variable (c : Bits (Coins m W S))

def branch : Fin 2 := c (.inl ())
def refl : Fin 2 := c (.inr (.inl (.inl ())))
def pair (q : S) : Fin 2 := c (.inr (.inl (.inr q)))
def join : ℕ → Fin 2 := ext fun i => c (.inr (.inr (.inl (.inl i))))
def dir : Fin 2 := c (.inr (.inr (.inl (.inr ()))))
def sel : ℕ → Fin 2 := ext fun i => c (.inr (.inr (.inr i)))

end Coins

/-! ### Labels and positions -/

lemma snoc_castSucc (k : Bits (Fin n)) (t : Fin n) : snoc k t.castSucc = k t := Fin.snoc_castSucc (α := fun _ => Fin 2) _ _ _

lemma snoc_last (k : Bits (Fin n)) : snoc k (Fin.last n) = 0 := Fin.snoc_last (α := fun _ => Fin 2) _ _

/-- We add the last digit to all other digits. For the label `j`, this gives the digits of the distance from the nearer end. -/
def una (j : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) := fun t => j t + if t = Fin.last n then 0 else j (Fin.last n)

lemma una_una (j : Bits (Fin (n + 1))) : una (una j) = j := funext fun t => by
  by_cases h : t = Fin.last n <;> simp [una, h, add_add_self]

lemma una_castSucc (j : Bits (Fin (n + 1))) (t : Fin n) : una j t.castSucc = unf j t := by simp [una, unf, Fin.castSucc_ne_last]

lemma una_last (j : Bits (Fin (n + 1))) : una j (Fin.last n) = j (Fin.last n) := by simp [una]

/-- The number of digits of the label without the last qubit -/
def pos (x : Bits (Fin (n + 1))) : ℕ := (label fun t : Fin n => x t.castSucc).size

lemma pos_le (x : Bits (Fin (n + 1))) : pos x ≤ n := Nat.size_le.2 (label_lt _)

lemma pos_snoc (k : Bits (Fin n)) : pos (snoc k) = (label k).size := by simp [pos, snoc]

lemma pos_una (j : Bits (Fin (n + 1))) : pos (una j) = (label (unf j)).size := by simp only [pos, una_castSucc]

/-- The indicator that we obtain from the indicator `g` with the coins `c` and the direction `d` -/
def go (n : ℕ) (g c : ℕ → Fin 2) (d : Fin 2) (i : ℕ) : Fin 2 := (1 + d) * up g c i + d * dn n g c (n + 1 - i)

/-! ### The controlling functions of the layers -/

def f₁ (t : Fin (m + 1)) (z : Bits (Fin (m + 2) ⊕ Coins m W S)) : Fin 2 := Coins.branch (z ∘ .inr) * una (fun t => z (.inl t.castSucc)) t

def f₂ (t : Fin (m + 2)) (z : Bits (Fin (m + 1) ⊕ Coins m W S)) : Fin 2 :=
  Fin.snoc (α := fun _ => Fin 2) (fun t => Coins.branch (z ∘ .inr) * una (z ∘ .inl) t) 0 t + (1 + Coins.branch (z ∘ .inr)) * Coins.refl (z ∘ .inr)

def f₄ (t : Fin (m + 2)) (z : Bits (Fin (m + 1) ⊕ Coins m W S)) : Fin 2 := Coins.branch (z ∘ .inr) *
  Fin.snoc (α := fun _ => Fin 2) (fun t : Fin (m + 1) => 1 + go (m + 1) (th (m + 1 - pos (z ∘ .inl))) (Coins.join (z ∘ .inr)) (Coins.dir (z ∘ .inr)) (t + 1)) 1 t

def f₆ (t : Fin (m + 1)) (z : Bits (Fin (m + 2) ⊕ Coins m W S)) : Fin 2 := Coins.branch (z ∘ .inr) *
  Fin.snoc (α := fun _ => Fin 2) (fun t : Fin m => 1 + go (m + 1) (th (pos (z ∘ .inl))) (Coins.join (z ∘ .inr)) (1 + Coins.dir (z ∘ .inr)) (m + 1 - t)) 1 t

/-- The phases before the Fourier transform -/
def l₃ (φ : Fin (m + 2) → ℝ) : List ((Bits (Fin (m + 2) ⊕ Coins m W S) → Fin 2) × ℝ) :=
  (Finset.univ.toList.map fun t => (fun z => z (.inl t), φ t)) ++
    Finset.univ.toList.map fun q : S => (fun z => Coins.pair (z ∘ .inr) q * z (.inl q.1.2), Real.pi)

/-- The phases after the Fourier transform -/
def l₅ (φ : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) (σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2) :
    List ((Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2) × ℝ) :=
  (Finset.univ.toList.map fun t : Fin (m + 1) => (fun z => (1 + Coins.branch (z ∘ .inr)) * z (.inl (.inl t.castSucc)), φ t)) ++
    (Finset.univ.toList.map fun q : S => (fun z => (1 + Coins.branch (z ∘ .inr)) * (Coins.pair (z ∘ .inr) q * z (.inl (.inl q.1.1.castSucc))), Real.pi)) ++
    (Finset.univ.toList.map fun q : S => (fun z => (1 + Coins.branch (z ∘ .inr)) * (1 + Coins.pair (z ∘ .inr) q), ψ q 0)) ++
    (Finset.univ.toList.map fun q : S => (fun z => (1 + Coins.branch (z ∘ .inr)) * Coins.pair (z ∘ .inr) q, ψ q 1)) ++
    [(fun z => 1 + Coins.branch (z ∘ .inr), Φ), (fun z => Coins.branch (z ∘ .inr) * σ z, Real.pi)]

end Jacobi
