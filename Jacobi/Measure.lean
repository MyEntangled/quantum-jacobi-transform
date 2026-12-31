import Jacobi.Circuit

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace Jacobi

variable {ι κ δ : Type*}

/-! ### Circuits with measurements and the diamond norm -/

/-- A step of a circuit with measurements: a gate that may depend on the list `r` of all earlier
outcomes, but always acts on qubits in a fixed set `s` of at most three qubits, or a measurement of
a qubit in the computational basis -/
inductive Step (ι : Type*) [DecidableEq ι]
  | gate (g : List (Fin 2) → Gate ι) (s : Finset ι) (hs : s.card ≤ 3) (h : ∀ r, (g r).support ⊆ s)
  | measure (q : ι)

/-- The number of gates -/
def gateCount [DecidableEq ι] : List (Step ι) → ℕ
  | [] => 0
  | .gate .. :: l => gateCount l + 1
  | .measure _ :: l => gateCount l

variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- The projection onto the states in which the qubit `q` has the value `b` -/
def proj (q : ι) (b : Fin 2) : Matrix (Bits ι) (Bits ι) ℂ := diagonal fun x => if x q = b then 1 else 0

/-- The Kraus operators of a circuit with measurements after the outcomes `r`, one for each list of
further outcomes -/
def kraus : List (Step ι) → List (Fin 2) → List (Matrix (Bits ι) (Bits ι) ℂ)
  | [], _ => [1]
  | .gate g _ _ _ :: l, r => (kraus l r).map (· * (g r).matrix)
  | .measure q :: l, r => (kraus l (0 :: r)).map (· * proj q 0) ++ (kraus l (1 :: r)).map (· * proj q 1)

/-- The channel of a circuit with measurements: the register `i` starts in the state `ρ` and all
other qubits start in `|0⟩`, and at the end, we keep only the register `o`. -/
def channel (i o : κ ↪ ι) (l : List (Step ι)) (ρ : Matrix (Bits κ) (Bits κ) ℂ) : Matrix (Bits κ) (Bits κ) ℂ :=
  let E : Matrix (Bits ι) (Bits κ) ℂ := .of fun u x => if u = load i x then 1 else 0
  let σ := ((kraus l []).map fun K => K * (E * ρ * Eᴴ) * Kᴴ).sum
  .of fun x y => ∑ u, ∑ v, if u ∘ o = x ∧ v ∘ o = y ∧ ∀ q ∉ Set.range o, u q = v q then σ u v else 0

/-- The trace norm, which is the sum of the singular values -/
def traceNorm (A : Matrix δ δ ℂ) : ℝ := ∑ i, √((isHermitian_conjTranspose_mul_self A).eigenvalues i)

/-- `Φ ⊗ id` for a map `Φ` on matrices and a reference system with the labels `γ` -/
def tensorId {δ' γ : Type*} (Φ : Matrix δ δ ℂ → Matrix δ' δ' ℂ) (ρ : Matrix (δ × γ) (δ × γ) ℂ) :
    Matrix (δ' × γ) (δ' × γ) ℂ :=
  .of fun x y => Φ (.of fun x' y' => ρ (x', x.2) (y', y.2)) x.1 y.1

/-- The distance of the maps `Φ` and `Ψ` in diamond norm is at most `ε`. -/
def DiamondLe {δ' : Type*} [Fintype δ'] [DecidableEq δ'] (Φ Ψ : Matrix δ δ ℂ → Matrix δ' δ' ℂ) (ε : ℝ) : Prop :=
  ∀ (r : ℕ) (ρ : Matrix (δ × Fin r) (δ × Fin r) ℂ), ρ.PosSemidef → ρ.trace = 1 →
    traceNorm (tensorId Φ ρ - tensorId Ψ ρ) ≤ ε

/-- A circuit with measurements implements `G` with error `ε` in diamond norm. -/
def ImplementsDiamond {n : ℕ} (i o : Fin n ↪ ι) (l : List (Step ι))
    (G : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) (ε : ℝ) : Prop :=
  DiamondLe (channel i o l) (fun ρ => onLabels G * ρ * (onLabels G)ᴴ) ε

/-! ### Gates are unitary, and they fix all other qubits -/

lemma add_add_self (a b : Fin 2) : a + b + b = a := by revert a b; decide

/-- A sum over the basis states that agree with `x` outside of the qubit `t` -/
lemma sum_agree {M : Type*} [AddCommMonoid M] (t : ι) (x : Bits ι) (f : Bits ι → M) :
    ∑ z, (if ∀ q ≠ t, z q = x q then f z else 0) = ∑ b, f (Function.update x t b) := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun b _ => Function.update x t b) (fun b _ => ?_) (fun b _ b' _ h => ?_) (fun z hz => ?_)
    fun _ _ => rfl
  · simp +contextual [Function.update_of_ne]
  · simpa using congrFun h t
  · refine ⟨z t, Finset.mem_univ _, ?_⟩
    ext q; by_cases hq : q = t
    · subst hq; simp
    · simp [hq, (Finset.mem_filter.1 hz).2 q hq]

lemma conjTranspose_mul_of_injective {σ : Bits ι → Bits ι} (hσ : Function.Injective σ) :
    (Matrix.of fun x y => if x = σ y then (1 : ℂ) else 0)ᴴ * .of (fun x y => if x = σ y then 1 else 0) = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, hσ.eq_iff, eq_comm]

lemma Gate.unitary (g : Gate ι) : g.matrixᴴ * g.matrix = 1 := by
  cases g with
  | single U t =>
    ext x y
    simp only [matrix, Matrix.mul_apply, conjTranspose_apply, of_apply, apply_ite star, star_zero, ite_mul, zero_mul,
      sum_agree]
    have hU := congrFun (congrFun (mem_unitaryGroup_iff'.1 U.2) (x t)) (y t)
    simp only [Matrix.mul_apply, star_eq_conjTranspose, conjTranspose_apply] at hU
    have h' (b : Fin 2) : (∀ q ≠ t, Function.update x t b q = y q) ↔ ∀ q ≠ t, x q = y q := by
      simp +contextual [Function.update_of_ne]
    simp only [h', Function.update_self]
    by_cases h : ∀ q ≠ t, x q = y q
    · simp only [ite_eq_left h, hU]
      by_cases ht : x t = y t
      · rw [ht, one_apply_eq, show x = y by ext q; by_cases hq : q = t <;> simp_all, one_apply_eq]
      · rw [one_apply_ne ht, one_apply_ne fun h' => ht (congrFun h' t)]
    · rw [one_apply_ne fun h' => h fun q _ => congrFun h' q]
      simp [ite_eq_right h]
  | cnot c t h =>
    refine conjTranspose_mul_of_injective (σ := fun y => Function.update y t (y t + y c)) (Function.LeftInverse.injective
      (g := fun y => Function.update y t (y t + y c)) fun y => ?_)
    ext q; by_cases hq : q = t
    · subst hq; simp [Function.update_of_ne h, add_add_self]
    · simp [hq]
  | toffoli c d t _ hc hd =>
    refine conjTranspose_mul_of_injective (σ := fun y => Function.update y t (y t + y c * y d)) (Function.LeftInverse.injective
      (g := fun y => Function.update y t (y t + y c * y d)) fun y => ?_)
    ext q; by_cases hq : q = t
    · subst hq; simp [Function.update_of_ne hc, Function.update_of_ne hd, add_add_self]
    · simp [hq]

/-- `K` does not change the qubit `q`. -/
def Fixes (q : ι) (K : Matrix (Bits ι) (Bits ι) ℂ) : Prop := ∀ b, proj q b * K = K * proj q b

lemma fixes_iff {q : ι} {K : Matrix (Bits ι) (Bits ι) ℂ} : Fixes q K ↔ ∀ x y, x q ≠ y q → K x y = 0 := by
  simp only [Fixes, proj, ← Matrix.ext_iff, diagonal_mul, mul_diagonal]
  refine ⟨fun h x y hxy => by simpa [hxy.symm] using h (x q) x y, fun h b x y => ?_⟩
  by_cases hxy : x q = y q
  · simp [hxy]
  · simp [h x y hxy]

lemma Gate.fixes {q : ι} (g : Gate ι) (hq : q ∉ g.support) : Fixes q g.matrix := by
  rw [fixes_iff]
  intro x y hxy
  cases g with
  | single U t => exact ite_eq_right fun h => hxy (h q (by simpa [support] using hq))
  | cnot c t h =>
    refine ite_eq_right fun h => hxy ?_
    simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [h, Function.update_of_ne hq.2]
  | toffoli c d t _ _ _ =>
    refine ite_eq_right fun h => hxy ?_
    simp only [support, Finset.mem_insert, Finset.mem_singleton, not_or] at hq
    rw [h, Function.update_of_ne hq.2.2]

lemma Fixes.mul {q : ι} {K K' : Matrix (Bits ι) (Bits ι) ℂ} (h : Fixes q K) (h' : Fixes q K') : Fixes q (K * K') :=
  fun b => by rw [← mul_assoc, h b, mul_assoc, h' b, mul_assoc]

lemma fixes_one (q : ι) : Fixes q (1 : Matrix (Bits ι) (Bits ι) ℂ) := fun b => by simp

lemma fixes_proj (q q' : ι) (b : Fin 2) : Fixes q (proj q' b) := fun b' => by simp [proj, diagonal_mul_diagonal, mul_comm]

lemma proj_conjTranspose (q : ι) (b : Fin 2) : (proj q b)ᴴ = proj q b := by
  simp only [proj, diagonal_conjTranspose]
  congr 1; ext x; simp [Pi.star_apply, apply_ite star]

lemma proj_mul_self (q : ι) (b : Fin 2) : proj q b * proj q b = proj q b := by simp [proj, diagonal_mul_diagonal]

lemma proj_add (q : ι) : proj q 0 + proj q 1 = 1 := by
  rw [proj, proj, diagonal_add, ← diagonal_one]
  congr 1; ext x; have : x q = 0 ∨ x q = 1 := by omega
  rcases this with h | h <;> simp [h]

lemma kraus_sum : ∀ (l : List (Step ι)) (r : List (Fin 2)), ((kraus l r).map fun K => Kᴴ * K).sum = 1
  | [], _ => by simp [kraus]
  | .gate g _ _ _ :: l, r => by
    have h : ((fun K : Matrix (Bits ι) (Bits ι) ℂ => Kᴴ * K) ∘ (· * (g r).matrix)) =
        fun K => (g r).matrixᴴ * (Kᴴ * K) * (g r).matrix := by ext1 K; simp [mul_assoc]
    rw [kraus, List.map_map, h, List.sum_map_mul_right, List.sum_map_mul_left, kraus_sum l r, mul_one, (g r).unitary]
  | .measure q :: l, r => by
    have h (b) : ((fun K : Matrix (Bits ι) (Bits ι) ℂ => Kᴴ * K) ∘ (· * proj q b)) =
        fun K => proj q b * (Kᴴ * K) * proj q b := by ext1 K; simp [mul_assoc, proj_conjTranspose]
    simp only [kraus, List.map_append, List.sum_append, List.map_map, h, List.sum_map_mul_right, List.sum_map_mul_left,
      kraus_sum l, mul_one, proj_mul_self, proj_add]

/-- The qubits on which the gates of a circuit act -/
def touched : List (Step ι) → Finset ι
  | [] => ∅
  | .gate _ s _ _ :: l => s ∪ touched l
  | .measure _ :: l => touched l

lemma kraus_fixes {q : ι} : ∀ (l : List (Step ι)) (r : List (Fin 2)), q ∉ touched l → ∀ K ∈ kraus l r, Fixes q K
  | [], _, _, K, hK => by rw [List.mem_singleton.1 hK]; exact fixes_one q
  | .gate g s hs h :: l, r, hq, K, hK => by
    rw [touched, Finset.mem_union, not_or] at hq
    obtain ⟨K', hK', rfl⟩ := List.mem_map.1 hK
    exact (kraus_fixes l r hq.2 K' hK').mul ((g r).fixes fun h' => hq.1 (h r h'))
  | .measure q' :: l, r, hq, K, hK => by
    rw [kraus, List.mem_append, List.mem_map, List.mem_map] at hK
    rcases hK with ⟨K', hK', rfl⟩ | ⟨K', hK', rfl⟩
    all_goals exact (kraus_fixes l _ hq K' hK').mul (fixes_proj _ _ _)

lemma card_touched : ∀ l : List (Step ι), (touched l).card ≤ 3 * gateCount l
  | [] => by simp [touched, gateCount]
  | .gate _ s hs _ :: l => (Finset.card_union_le _ _).trans (by rw [gateCount]; linarith [card_touched l])
  | .measure _ :: l => card_touched l

end Jacobi
