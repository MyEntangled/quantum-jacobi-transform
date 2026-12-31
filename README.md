# Lean proofs for "Quantum Jacobi transforms from a constant number of Fourier transforms"

This repository contains Lean 4 proofs of the main results of the manuscript. All files compile without errors and without `sorry`. Each main theorem depends only on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

For Corollary 2 (b), we need a Fourier transform of linear size, such as the one of Antonio Anna Mele, Jens Eisert and Lennart Bittel [MEB26, MEB26b]. In this repository, we prove Corollary 2 (b) from a stated property of such a Fourier transform (`LinearFourier`), which is a hypothesis of the Lean theorem. We also proved this property in Lean, from the Lean proof of Mele, Eisert and Bittel (https://github.com/AntMele/linear-qft), which we ported to Lean 4.37.1. That proof is not in this repository yet, because it includes files of Mele, Eisert and Bittel, whose publication needs their permission. We explain this in the section "The Fourier transform of linear size" below.

The folder `blueprint` contains a blueprint of our Lean proof, made with leanblueprint (https://github.com/PatrickMassot/leanblueprint). It has a PDF version (`blueprint/print/print.pdf`) and a web version (`blueprint/web/index.html`) with a dependency graph.

## How to compile

1. Install Lean with `elan` (https://lean-lang.org/install).
2. Run `lake exe cache get` in the folder of this repository. This command downloads the compiled Mathlib.
3. Run `lake build`. At the end, Lean prints the axioms of each main theorem (the file `Jacobi.lean`).

The versions are Lean 4.37.1 and Mathlib v4.37.1. The first build compiles the 94 files of this repository (93 files in `Jacobi/` and the file `Jacobi.lean`), and it took about 10 minutes on a computer with four cores, after the download of Mathlib. The files give no warnings.

## Contents of this repository

| Path | Contents |
|---|---|
| `Jacobi/` | our Lean proofs (93 files) |
| `Jacobi.lean` | imports all our files and prints the axioms of each main theorem |
| `blueprint/` | the blueprint of our Lean proof (see the section "The blueprint" below) |
| `lakefile.toml`, `lean-toolchain` | the Lake project: the library `Jacobi`, Lean 4.37.1 and Mathlib v4.37.1 |

## What is verified

| Manuscript | Lean theorem | File |
|---|---|---|
| Theorem 1, a constant number of Fourier transforms | `jacobi_transform` | `Jacobi/Circuits.lean` |
| Corollary 2 (a), the count with the truncated Fourier transform | `gate_count`, `gate_count_fixed` | `Jacobi/Truncated.lean` |
| Corollary 2 (b), the count with the Fourier transform of linear size, from the property `LinearFourier` | `LinearFourier.operation_count`, `LinearFourier.operation_count_fixed` | `Jacobi/Linear.lean` |
| Proposition 3, the lower bound n/3 | `lower_bound` | `Jacobi/Lower.lean` |
| Theorem 4 (a), the exact signal | `S_eq` | `Jacobi/Signal.lean` |
| Theorem 4 (b), the phase at the nodes | `phase` | `Jacobi/Branch.lean` |
| Theorem 4 (c), the entries of V | `V_eq_S` | `Jacobi/Phase.lean` |
| Theorem 5, the remainder | `remainder_bound` | `Jacobi/Remainder.lean` |
| Theorem 6, the constant factor | `constant_factor` | `Jacobi/ConstantFactor.lean` |
| Theorem 7, the product formula | `product_formula`, `transpose_Gdeg`, `transpose_Gnode` | `Jacobi/Flow.lean`, `Jacobi/Product.lean` |

## What is not verified

* **The property `LinearFourier`** of the Fourier transform of linear size is a hypothesis of Corollary 2 (b) in this repository. See the last section.
* **The numbers in Table 2 of Section 3.3** (the values of `Λ_N` and the numbers `M` for seven targets) come from a numerical calculation, which is not part of the Lean proofs. Theorem 6 itself is proved as stated, with its hypothesis on `Λ_N`.
* **The last sentence of Theorem 1**, "The classical computation in advance takes poly(n, log 1/ε) bit operations", is not formalized. The Lean theorem states only that the circuit exists, and not what it costs to compute its description. A formal statement would need a model of computation with the real parameters α and β.

## How the statements are formalized

The definitions of the Jacobi polynomials, the Gauss nodes and weights and the matrix `V α β N` are in `Jacobi/Defs.lean`. They follow Section 2 of the manuscript.

**Circuits** (`Jacobi/Circuit.lean`). A gate (`Gate ι`) is a single-qubit gate, a CNOT gate or a Toffoli gate on a finite set `ι` of qubits. A circuit is a list of gates, and `run l` is its matrix; the first gate in the list acts first. A register of `n` qubits holds the number in which the qubit `t` has the weight `2^t`. `Implements i o U G ε` says that the block of `U`, in which all ancillas start and end in `|0⟩`, differs from `G` by at most `ε` in operator norm. The data are in the register `i` at the beginning and in the register `o` at the end.

**Fourier transforms** (`Jacobi/Fourier.lean`). `fourier m` is the matrix with the entries `exp(2πi xy/2^m)/√(2^m)`, as in the definition of the Fourier transform in Section 2, with `2N = 2^m`. `IsFourier G ε'` says that `G` is a unitary matrix on the `m` qubits and on further ancillas, and that `G` takes every state `|φ⟩|0⟩` to a state within the distance `ε'‖φ‖` of `(F|φ⟩)|0⟩`. This is the approximate Fourier transform in the proof of Theorem 1. A circuit with Fourier transforms is a list of elements `Op m ι`: gates, Fourier transforms on a register of `m` qubits, and their inverses. `runWith G c` is the matrix of the circuit `c` when `G` implements every Fourier transform and `Gᴴ` every inverse. `fourierCount c` counts the Fourier transforms and their inverses, and `furtherGates c` counts all other gates.

**Theorem 1** in Lean:

```lean
theorem jacobi_transform (hα : -1 < α) (hβ : -1 < β) : ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧ furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧
      a ≤ C * (n + Real.logb 2 (1 / ε) ^ 2) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix (Bits (Fin (n + 1) ⊕ κ)) (Bits (Fin (n + 1) ⊕ κ)) ℂ),
        IsFourier G (ε / C) → Implements (dataReg (Fin n) (Fin a) κ) (dataReg (Fin n) (Fin a) κ) (runWith G c) (V α β (2 ^ n)) ε
```

The circuit acts on the `n` data qubits, on `a` ancillas and on the ancillas `κ` of the Fourier transform. The same approximate Fourier transform `G` is used at every place, and its exact inverse `Gᴴ` for every inverse. The proof in the manuscript uses the circuit in the same way, because the amplitude amplification needs a circuit and its exact inverse.

**Corollary 2 (a)** in Lean:

```lean
theorem gate_count (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι) (l : List (Gate ι)),
      l.length ≤ C * (n * Real.logb 2 (n / ε) + Real.logb 2 (1 / ε) ^ 3) ∧ Implements i i (run l) (V α β (2 ^ n)) ε
```

`gate_count_fixed` gives `C n log n` gates at a fixed error. The truncated Fourier transform (`truncFourier`) consists of Hadamard gates, controlled phases (each as five gates) and the reversal of the qubits (CNOT gates). The Lean proof bounds its error by `m² · 2π/2^r`, which is cruder than the bound `2πm · 2^(-r)` in the manuscript, but gives the same count.

**Corollary 2 (b)** in Lean (`Jacobi/Linear.lean`), from the property `LinearFourier` of the Fourier transform:

```lean
theorem LinearFourier.operation_count (hF : LinearFourier) (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι) (l : List (Step ι)),
      l.length ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧ ImplementsDiamond i i l (V α β (2 ^ n)) ε
```

`LinearFourier.operation_count_fixed` gives `C n` operations at a fixed error. The property `LinearFourier` is the following:

```lean
def LinearFourier : Prop :=
  ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (l : List (Step (Fin m ⊕ κ))),
      l.length ≤ K * (m + Real.logb 2 (m / ε) ^ 3) ∧
        DiamondLe (channel .inl .inl l) (fun ρ => fourier m * ρ * (fourier m)ᴴ) ε
```

*The property `LinearFourier`.* There is a constant `K` with the following property. For every number `m ≥ 1` of qubits and every error `0 < ε ≤ 1`, there is a circuit that has at most `K (m + log₂³(m/ε))` operations, and its channel differs from the exact Fourier transform `ρ ↦ F ρ F†`, where `F = fourier m`, by at most `ε` in diamond norm. This is the claim that the manuscript takes from Ref. [MEB26] in the proof of Corollary 2 (b). In detail:

* A circuit with measurements (`Step` in `Jacobi/Measure.lean`) is a list of operations. Each operation is either a measurement of one qubit in the computational basis or a gate from the set above (a single-qubit gate, a CNOT gate or a Toffoli gate). A gate may depend on the outcomes of all earlier measurements, but it acts on a fixed set of at most three qubits. The count `l.length` includes the gates and the measurements. A circuit without measurements is a special case.
* The circuit may use any finite number of ancillas (the type `κ`). They start in `|0⟩`, and at the end, we discard them, which means that we take the partial trace over them (`channel` in `Jacobi/Measure.lean`).
* The error is in diamond norm (`DiamondLe`). For every state of the qubits together with a reference system of any finite dimension, we apply both channels to the qubits and nothing to the reference system. The difference of the two outputs has a trace norm of at most `ε`.

`ImplementsDiamond i i l V ε` means the following for the circuit of the corollary. The data qubits `i` hold the input at the beginning and the output at the end, all other qubits start in `|0⟩` and are discarded at the end, and the channel differs from `ρ ↦ V ρ V†` by at most `ε` in diamond norm.

The proof follows the manuscript, with one change. The manuscript writes each inverse Fourier transform as a Fourier transform followed by the map `|κ⟩ ↦ |−κ mod 2N⟩`. The Lean proof uses three Fourier transforms instead, since `F³ = F†` (`fourier_cube`), and gives each of the at most `3M` Fourier transforms the error `ε/(6(M+1))`. This changes only the constant `C`. Each Fourier transform gets its own ancillas, and the proof exchanges one Fourier transform at a time for the exact one. The general facts on channels (the trace norm, maps with Kraus operators, the diamond norm, partial traces and resets of ancillas) are in `Jacobi/Channels.lean`.

**Proposition 3** (`lower_bound`) covers circuits of gates with the error in operator norm, and circuits with measurements (`Step`, `ImplementsDiamond` in `Jacobi/Measure.lean`) with the error in diamond norm.

**Theorem 6** in Lean (`Jacobi/ConstantFactor.lean`, with the definitions in `Jacobi/Factor.lean`):

```lean
def AdmissibleWith (ι : Type) (α β : ℝ) (N : ℕ) (Λ : ℝ) : Prop :=
  ∃ (X Y : Fin N → Fin 2 → ι → ℝ) (P : Fin N → Fin 2 → Fin (N / 2) → ℝ) (Q : Fin 2 → Fin (N / 2) → Fin N → ℝ),
    (∀ k s, Summable fun c => X k s c ^ 2) ∧ (∀ j s, Summable fun c => Y j s c ^ 2) ∧
    (∀ k j, ∑' c, X k 0 c * Y j 0 c = Real.cos (a α β N k * b α β N j) ∧ ∑' c, X k 1 c * Y j 1 c = -Real.sin (a α β N k * b α β N j)) ∧
    (∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp α β N k σ i| ≤ √(P k σ i * Q σ i k)) ∧
    (∀ k, ∑ s, ∑' c, X k s c ^ 2 + ∑ σ, ∑ i, P k σ i ≤ Λ) ∧
    (∀ σ e i, ∑ s, ∑' c, Y (lab N e i) s c ^ 2 + ∑ k, Q σ i k ≤ Λ)

def Admissible (α β : ℝ) (N : ℕ) (Λ : ℝ) : Prop := ∃ (ι : Type) (_ : Countable ι), AdmissibleWith ι α β N Λ

def LambdaN (α β : ℝ) (N : ℕ) : ℝ := sInf {Λ | Admissible α β N Λ}

theorem constant_factor (hα : -1 < α) (hβ : -1 < β) {M : ℕ} (_hM : 3 ≤ M) (hM' : Odd M) (𝒩 : Set ℕ)
    (h𝒩 : ∀ N ∈ 𝒩, ∃ n, 2 ≤ n ∧ N = 2 ^ n) (hΛ : ∃ Λ₀ < 1 / Real.sin (Real.pi / (2 * M)), ∀ N ∈ 𝒩, LambdaN α β N ≤ Λ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ^ n ∈ 𝒩 → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
      ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧ furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧
        ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix (Bits (Fin (n + 1) ⊕ κ)) (Bits (Fin (n + 1) ⊕ κ)) ℂ),
          IsFourier G (ε / C) → Implements (dataReg (Fin n) (Fin a) κ) (dataReg (Fin n) (Fin a) κ) (runWith G c) (V α β (2 ^ n)) ε
```

* `Admissible α β N Λ` is the condition in the definition of `Λ_N(α, β)` in Appendix F. The condition is that there are a phase encoding `X, Y` as in eq:phaseenc, whose index `c` runs through a finite or countable set `ι` and whose vectors have finite norms, and numbers `P, Q` that satisfy the conditions of the lemma on one use (eq:budget). Here `a` and `b` are the numbers `a_k` and `b_j` of eq:ab, `Rp` is `R'` of eq:Rprime, and `lab N e i` is the label `j = (e, i)`. The set of these numbers is not empty (`exists_admissible`), and its elements are at least `0` (`LambdaN_le`), so `LambdaN` is the infimum of the manuscript.
* In the proof, we work with finitely many indices (`AdmissibleFin`), and we prove that they give the same infimum (`AdmissibleWith.nat`, `AdmissibleWith.fin`). We keep the first terms of each sum, and we write the rest of the sum with `N` new indices. In the remark after eq:phaseenc of the manuscript, we make the same reduction with an orthogonal projection.
* The condition `sup_{N ∈ 𝒩} Λ_N < 1 / sin(π/2M)` of the manuscript is written as: there is a number `Λ₀ < 1 / sin(π/2M)` with `Λ_N ≤ Λ₀` for all `N ∈ 𝒩`. The two conditions are equivalent.
* The statement has no bound on the number of ancillas, as in the manuscript. The proof also gives `a ≤ C (n + log²(1/ε))`.
* The proof does not need `M ≥ 3`. The hypothesis is kept, so that the statement is the one of the manuscript.

The proof follows the plan of Appendix F. One use of a circuit with one Fourier transform gives a block that approximates `sin(π/2M) V` (`T6.exists_step6` in `Jacobi/Step6.lean`), and exact amplitude amplification with `M = 2r + 1` uses gives `V` (`exists_exact6`). For the step, the labels fall into classes, and the vectors and weights become simple functions of the classes, as in the steps of Appendix F. The Lean proof differs in some details that are not needed for the text. The groups of the phase come from the top digits of the labels. The rest of the phase is applied with rotations that are controlled by single digits of the labels, instead of a Taylor series. In the window, the remainder is read from a table of its values on the classes, and a second branch, the branch for the ends of Theorem 1, adds the difference to the true remainder. Instead of the bound on derivatives in the lemma on the slow variation of the remainder, the Lean proof uses that the digital computation of the remainder gives the same result for labels on which the functions that it reads agree (`Jacobi/Smooth.lean`).

**Theorem 7** (`product_formula`). The path (`IsPath`) is continuous and has one continuous derivative on each of finitely many closed pieces. The flows are the continuous solutions of the differential equations, with finitely many corners exempt. The theorem states that both flows exist, that they are orthogonal, and that the product formula holds for every such solution.

## The blueprint

The folder `blueprint` follows the layout of leanblueprint (https://github.com/PatrickMassot/leanblueprint).

* `blueprint/src/` contains the LaTeX sources: `content.tex` and the chapters in `chapter/`. For each definition and result, we give its Lean declarations with `\lean{...}`, and we put `\leanok` on everything that is formalized.
* `blueprint/print/print.pdf` is the PDF version (27 pages).
* `blueprint/web/index.html` is the web version. The page `dep_graph_document.html` contains the dependency graph. When you click on a node, you see its statement. The links to the Lean declarations lead to the lines of the declaration in the Lean source (pages in `blueprint/web/docs/`). To show the formulas, the browser loads MathJax from the internet. The dependency graph appears only when you open the web version through a web server. For this, run `python3 -m http.server` in `blueprint/web` (or `leanblueprint serve` in the folder of this repository), and open http://localhost:8000. The other pages and the links to the Lean source also work as local files.
* `blueprint/deps/` contains the Lean program and the scripts that compute the dependency graph from the Lean proofs. In its `README.md`, we explain how to compute the graph again.

With leanblueprint installed (`pip install leanblueprint`, which needs Graphviz), run `leanblueprint pdf` and `leanblueprint web` in the folder of this repository, and then `python3 blueprint/deps/make_docs.py` for the pages with the Lean source. Without the command `leanblueprint`, run `latexmk -output-directory=../print` and `plastex -c plastex.cfg web.tex` in `blueprint/src`.

## The Fourier transform of linear size

In the manuscript, Corollary 2 (b) uses the Fourier transform of linear size of Mele, Eisert and Bittel [MEB26, MEB26b]. In this repository, the Lean theorems `LinearFourier.operation_count` and `LinearFourier.operation_count_fixed` take the property `LinearFourier` of this Fourier transform as a hypothesis.

Mele, Eisert and Bittel proved their Fourier transform without measurements in Lean (https://github.com/AntMele/linear-qft, for Lean 4.24.0). We ported the 657 files of their proof that we need to Lean 4.37.1, and we proved the property `LinearFourier` from their theorem `UnitaryQFT.Preprocessing.Generate.uniform`. With these files, Corollary 2 (b) holds without any hypothesis, and its proof depends only on the three standard axioms. Their repository has no license for these files (only nine files from CSLib Frontier are under the Apache License 2.0). So these files are not in this repository yet: their publication needs the permission of Mele, Eisert and Bittel.

## References

* [MEB26] A. A. Mele, J. Eisert and L. Bittel, *Approximate quantum Fourier transform with linear gate complexity*, arXiv:2612.35432 (2026).
* [MEB26b] A. A. Mele, J. Eisert and L. Bittel, *Optimal approximate quantum Fourier transform*, Hexagon preprint hexagon:2612.05861 (2026), https://hexagonmath.org/2612.05861v2.
