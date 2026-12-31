import Mathlib

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### Gates and circuits -/

/-- The basis states of a set `ι` of qubits -/
abbrev Bits (ι : Type*) := ι → Fin 2

/-- The gates that we count: single-qubit gates, CNOT gates and Toffoli gates -/
inductive Gate (ι : Type*)
  | single (U : unitaryGroup (Fin 2) ℂ) (t : ι)
  | cnot (c t : ι) (h : c ≠ t)
  | toffoli (c d t : ι) (hcd : c ≠ d) (hc : c ≠ t) (hd : d ≠ t)

variable {ι κ δ : Type*}

/-- The qubits on which a gate acts -/
def Gate.support [DecidableEq ι] : Gate ι → Finset ι
  | single _ t => {t}
  | cnot c t _ => {c, t}
  | toffoli c d t _ _ _ => {c, d, t}

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- The unitary matrix of a gate -/
def Gate.matrix : Gate ι → Matrix (Bits ι) (Bits ι) ℂ
  | single U t => .of fun x y => if ∀ q ≠ t, x q = y q then U.1 (x t) (y t) else 0
  | cnot c t _ => .of fun x y => if x = Function.update y t (y t + y c) then 1 else 0
  | toffoli c d t _ _ _ => .of fun x y => if x = Function.update y t (y t + y c * y d) then 1 else 0

/-- The matrix of a circuit, which is a list of gates. The first gate in the list acts first. -/
def run (l : List (Gate ι)) : Matrix (Bits ι) (Bits ι) ℂ := (l.map Gate.matrix).reverse.prod

/-- The basis state with the bits `x` in the register `e` and `0` in all other qubits -/
def load (e : κ ↪ ι) (x : Bits κ) : Bits ι := Function.extend e x 0

/-- The block of `U` in which all ancillas start and end in `|0⟩`. The data are in the register `i`
at the beginning and in the register `o` at the end. -/
def block (i o : κ ↪ ι) (U : Matrix (Bits ι) (Bits ι) ℂ) : Matrix (Bits κ) (Bits κ) ℂ :=
  U.submatrix (load o) (load i)

/-- A real matrix whose labels are binary numbers, as a matrix on `n` qubits -/
def onLabels {n : ℕ} (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ :=
  (G.submatrix finFunctionFinEquiv finFunctionFinEquiv).map (↑)

/-- A circuit with the matrix `U` implements `G` with error `ε` if the block in which all ancillas
start and end in `|0⟩` differs from `G` by at most `ε` in operator norm. -/
def Implements {n : ℕ} (i o : Fin n ↪ ι) (U : Matrix (Bits ι) (Bits ι) ℂ)
    (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) (ε : ℝ) : Prop :=
  ‖block i o U - onLabels G‖ ≤ ε

end Jacobi
