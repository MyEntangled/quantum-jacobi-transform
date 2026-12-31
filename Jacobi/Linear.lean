import Jacobi.Channels
import Jacobi.Circuits
import Jacobi.Lower

/-!
# Corollary 2 (b): the circuit with the Fourier transform of linear size

Corollary 2 (b) rests on a circuit for the Fourier transform on `m` qubits with `O(m + log³(m/ε))` operations, such as
the circuit of Mele, Eisert and Bittel [MEB26]. We state this property as `LinearFourier`, and here we prove Corollary
2 (b) from it (`LinearFourier.operation_count`). We also proved `LinearFourier` in Lean, from the Lean proof of the
circuit without measurements of [MEB26b]. That proof is not in this repository, because it includes files of Mele,
Eisert and Bittel, whose publication needs their permission (see README.md).

The proof follows the manuscript (Appendix E), with one change: we replace each inverse Fourier transform by three
Fourier transforms, since `F³ = F†` (`fourier_cube`). The manuscript uses a Fourier transform followed by the map
`|κ⟩ ↦ |-κ mod 2N⟩` instead. Both give the same count up to a constant factor.

1. Each part of the circuit of Theorem 1 is a gate or a Fourier transform (`Op.parts`).
2. Each Fourier transform gets its own register of ancillas, and we exchange one part at a time (`diamondLe_seq`). The
   ancillas of each place are reset to `|0⟩` around it, which does not change the result (`diamondLe_measured`).
3. The circuit with exact Fourier transforms is close to `V` in diamond norm (`diamondLe_of_block`).
-/

open Matrix WithLp Kronecker
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace Jacobi

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ### Three Fourier transforms in place of the inverse -/

lemma sum_pow_label {m : ℕ} {w : ℂ} (hw : w ^ 2 ^ m = 1) :
    ∑ y : Bits (Fin m), w ^ label y = if w = 1 then (2 ^ m : ℂ) else 0 := by
  have h : ∑ y : Bits (Fin m), w ^ label y = ∑ i ∈ Finset.range (2 ^ m), w ^ i := by
    rw [Finset.sum_range, ← finFunctionFinEquiv.sum_comp]; rfl
  rw [h]
  split_ifs with h1
  · simp [h1]
  · rw [geom_sum_eq h1, hw, sub_self, zero_div]

lemma fourier_sq (m : ℕ) : fourier m * fourier m = (fourier m)ᴴ * (fourier m)ᴴ := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ m : ℕ))
  have hp : IsPrimitiveRoot ζ (2 ^ m) := Complex.isPrimitiveRoot_exp _ (by positivity)
  set c : ℂ := ((1 / √(2 ^ m) : ℝ) : ℂ)
  have h1 (x y : Bits (Fin m)) : fourier m x y = c * ζ ^ (label x * label y) := by
    rw [fourier, of_apply, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  have hc : star c = c := Complex.conj_ofReal _
  have hw (k : ℕ) : (ζ ^ k) ^ 2 ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  have hw' (k : ℕ) : (star (ζ ^ k)) ^ 2 ^ m = 1 := by rw [← star_pow, hw, star_one]
  have hs (w : ℂ) : star w = 1 ↔ w = 1 := ⟨fun h => by simpa using congrArg star h, fun h => by simp [h]⟩
  ext x z
  have e1 : (fourier m * fourier m) x z = c * c * ∑ y : Bits (Fin m), (ζ ^ (label x + label z)) ^ label y := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [h1, h1]; ring
  have e2 : ((fourier m)ᴴ * (fourier m)ᴴ) x z = c * c * ∑ y : Bits (Fin m), (star (ζ ^ (label x + label z))) ^ label y := by
    rw [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, conjTranspose_apply, h1, h1, star_mul', star_mul', hc]
    simp only [star_pow]
    ring
  rw [e1, e2, sum_pow_label (hw _), sum_pow_label (hw' _)]
  simp only [hs]

/-- Three Fourier transforms make the inverse. -/
lemma fourier_cube (m : ℕ) : fourier m * (fourier m * fourier m) = (fourier m)ᴴ := by
  have h1 : fourier m * (fourier m)ᴴ = 1 := mul_eq_one_comm.1 (fourier_unitary m)
  have h2 : fourier m * fourier m * (fourier m * fourier m) = 1 := by
    rw [congrArg (fourier m * fourier m * ·) (fourier_sq m), Matrix.mul_assoc, ← Matrix.mul_assoc (fourier m) (fourier m)ᴴ,
      h1, Matrix.one_mul, h1]
  calc fourier m * (fourier m * fourier m) = fourier m * (fourier m * fourier m) * (fourier m * (fourier m)ᴴ) := by
        rw [h1, Matrix.mul_one]
    _ = fourier m * fourier m * (fourier m * fourier m) * (fourier m)ᴴ := by simp only [Matrix.mul_assoc]
    _ = (fourier m)ᴴ := by rw [h2, Matrix.one_mul]

/-! ### The parts of the circuit -/

section Parts

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}

/-- The parts of a circuit with measurements: gates and Fourier transforms, with three Fourier transforms in place of an
inverse -/
def Op.parts : Op m ι → List (Gate ι ⊕ (Fin m ↪ ι))
  | .gate g => [.inl g]
  | .fourier e => [.inr e]
  | .fourierInv e => [.inr e, .inr e, .inr e]

/-- The exact matrix of a part -/
def partMatrix : Gate ι ⊕ (Fin m ↪ ι) → Matrix (Bits ι) (Bits ι) ℂ
  | .inl g => g.matrix
  | .inr e => onQubits e (fourier m)

lemma partMatrix_unitary : ∀ σ : Gate ι ⊕ (Fin m ↪ ι), (partMatrix σ)ᴴ * partMatrix σ = 1
  | .inl g => g.unitary
  | .inr e => onQubits_unitary e (fourier_unitary m)

lemma prod_parts : ∀ c : List (Op m ι), ((c.flatMap Op.parts).map partMatrix).reverse.prod = runExact c
  | [] => by simp [runExact]
  | o :: c => by
      rw [List.flatMap_cons, List.map_append, List.reverse_append, List.prod_append, prod_parts c, runExact_cons]
      congr 1
      cases o <;> simp [Op.parts, partMatrix, Op.exact, ← onQubits_mul, fourier_cube]

lemma countP_parts_left : ∀ c : List (Op m ι), (c.flatMap Op.parts).countP (·.isLeft) = furtherGates c
  | [] => rfl
  | o :: c => by
      rw [List.flatMap_cons, List.countP_append, countP_parts_left c, furtherGates, furtherGates, List.countP_cons]
      cases o <;> simp [Op.parts, Op.isFourier, add_comm]

lemma countP_parts_right : ∀ c : List (Op m ι), (c.flatMap Op.parts).countP (·.isRight) ≤ 3 * fourierCount c
  | [] => le_rfl
  | o :: c => by
      have h1 := countP_parts_right c
      have h2 : o.parts.countP (·.isRight) ≤ 3 * (if o.isFourier then 1 else 0) := by
        cases o <;> simp [Op.parts, Op.isFourier, List.countP_cons]
      rw [fourierCount] at h1 ⊢
      rw [List.flatMap_cons, List.countP_append, List.countP_cons]
      omega

end Parts


/-! ### From the error in operator norm to the error in diamond norm -/

lemma conj_eq_kmap (U : Matrix β α ℂ) : (fun ρ : Matrix α α ℂ => (U * ρ * Uᴴ : Matrix β β ℂ)) = kmap fun _ : Unit => U :=
  funext fun ρ => by simp [kmap]

lemma norm_kronecker_one_le (X : Matrix β α ℂ) (r : ℕ) : ‖X ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ ‖X‖ :=
  norm_le_of_split (Equiv.prodComm _ _) (Equiv.prodComm _ _) X fun x y => by simp [Matrix.one_apply]

/-- Two isometries give maps whose distance in diamond norm is at most twice their distance in operator norm. -/
lemma diamondLe_conj {P Q : Matrix β α ℂ} (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1) :
    DiamondLe (fun ρ : Matrix α α ℂ => (P * ρ * Pᴴ : Matrix β β ℂ)) (fun ρ => Q * ρ * Qᴴ) (2 * ‖P - Q‖) := by
  intro r ρ hρ htr
  rw [conj_eq_kmap, conj_eq_kmap, tensorId_kmap, tensorId_kmap]
  simp only [kmap, Finset.univ_unique, Finset.sum_singleton]
  have hk (X : Matrix β α ℂ) (hX : Xᴴ * X = 1) : ‖X ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)‖ ≤ 1 :=
    norm_le_one_of_unitary (by
      rw [conjTranspose_kronecker, ← mul_kronecker_mul, hX, conjTranspose_one, Matrix.one_mul, one_kronecker_one])
  have hd : P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ) - Q ⊗ₖ 1 = (P - Q) ⊗ₖ 1 := by
    ext; simp [sub_mul]
  have hPQ := norm_kronecker_one_le (P - Q) r
  rw [← hd] at hPQ
  set P' := P ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  set Q' := Q ⊗ₖ (1 : Matrix (Fin r) (Fin r) ℂ)
  have e : P' * ρ * P'ᴴ - Q' * ρ * Q'ᴴ = (P' - Q') * ρ * P'ᴴ + Q' * ρ * (P' - Q')ᴴ := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, conjTranspose_sub]; abel
  rw [e]
  calc traceNorm ((P' - Q') * ρ * P'ᴴ + Q' * ρ * (P' - Q')ᴴ) ≤ ‖P' - Q'‖ * ‖P'‖ + ‖Q'‖ * ‖P' - Q'‖ :=
        (traceNorm_add_le _ _).trans (add_le_add (traceNorm_mul_mul_le hρ htr _ _) (traceNorm_mul_mul_le hρ htr _ _))
    _ ≤ ‖P - Q‖ * 1 + 1 * ‖P - Q‖ := by gcongr <;> first | exact hk _ hP | exact hk _ hQ
    _ = 2 * ‖P - Q‖ := by ring

section Block

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

lemma block_inl (W : Matrix (Bits (κ ⊕ κ')) (Bits (κ ⊕ κ')) ℂ) : block .inl .inl W = (pad κ κ')ᴴ * W * pad κ κ' := by
  ext x y
  rw [block, submatrix_apply, load_inl, load_inl, mul_pad, padH_mul]

lemma loadMat_inl : loadMat (.inl : κ ↪ κ ⊕ κ') = pad κ κ' := by
  ext u x
  simp only [loadMat, pad, of_apply, load_inl]

/-- A unitary `W` whose block on the ancillas in `|0⟩` is close to a unitary `G` in operator norm: the error in diamond norm
of the map with ancillas -/
lemma diamondLe_of_block {W : Matrix (Bits (κ ⊕ κ')) (Bits (κ ⊕ κ')) ℂ} (hW : Wᴴ * W = 1) {G : Matrix (Bits κ) (Bits κ) ℂ}
    (hG : Gᴴ * G = 1) {δ : ℝ} (h : ‖block .inl .inl W - G‖ ≤ δ) :
    DiamondLe (trOut .inl ∘ fun ρ => W * loadMap .inl ρ * Wᴴ) (fun ρ => G * ρ * Gᴴ) (2 * √(2 * δ)) := by
  rw [block_inl] at h
  have hpad := pad_isometry (κ := κ) (κ' := κ')
  have hP : (W * pad κ κ')ᴴ * (W * pad κ κ') = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ, hW, Matrix.one_mul, hpad]
  have hQ : (pad κ κ' * G)ᴴ * (pad κ κ' * G) = 1 := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (pad κ κ')ᴴ, hpad, Matrix.one_mul, hG]
  have hG' : ‖Gᴴ‖ ≤ 1 := by rw [l2_opNorm_conjTranspose]; exact norm_le_one_of_unitary hG
  have hX : ‖1 - (pad κ κ' * G)ᴴ * (W * pad κ κ')‖ ≤ δ := by
    have e : 1 - (pad κ κ' * G)ᴴ * (W * pad κ κ') = Gᴴ * (G - (pad κ κ')ᴴ * W * pad κ κ') := by
      rw [Matrix.mul_sub, hG, conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [e]
    calc _ ≤ ‖Gᴴ‖ * ‖G - (pad κ κ')ᴴ * W * pad κ κ'‖ := l2_opNorm_mul _ _
      _ ≤ 1 * δ := by rw [norm_sub_rev]; gcongr
      _ = δ := one_mul δ
  have hδ : 0 ≤ δ := (norm_nonneg _).trans h
  have hPQ : ‖W * pad κ κ' - pad κ κ' * G‖ ≤ √(2 * δ) := by
    set P := W * pad κ κ'
    set Q := pad κ κ' * G
    have e : (P - Q)ᴴ * (P - Q) = (1 - Qᴴ * P) + (1 - Qᴴ * P)ᴴ := by
      simp only [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_sub, hP, hQ]
      abel
    have h1 : ‖P - Q‖ * ‖P - Q‖ ≤ 2 * δ := by
      rw [← l2_opNorm_conjTranspose_mul_self, e]
      calc _ ≤ ‖1 - Qᴴ * P‖ + ‖(1 - Qᴴ * P)ᴴ‖ := norm_add_le _ _
        _ ≤ δ + δ := by rw [l2_opNorm_conjTranspose]; exact add_le_add hX hX
        _ = 2 * δ := by ring
    exact (Real.le_sqrt (norm_nonneg _) (by linarith)).2 (by rw [sq]; exact h1)
  have e1 : (trOut .inl ∘ fun ρ => W * loadMap .inl ρ * Wᴴ) =
      trOut .inl ∘ fun ρ => W * pad κ κ' * ρ * (W * pad κ κ')ᴴ := by
    funext ρ; simp only [Function.comp_apply, loadMap, loadMat_inl, conjTranspose_mul, Matrix.mul_assoc]
  have e2 : (fun ρ => G * ρ * Gᴴ) = trOut .inl ∘ fun ρ => pad κ κ' * G * ρ * (pad κ κ' * G)ᴴ := by
    funext ρ
    rw [Function.comp_apply, ← trOut_inl_pad (κ' := κ') (G * ρ * Gᴴ)]
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [e1, e2]
  exact ((diamondLe_conj hP hQ).comp_left isChannel_trOut_inl).mono (by linarith)

end Block


/-! ### The circuit with measurements -/

section Measured

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma indep_nil : Indep ([] : List (Step ι)) := fun r => by rw [act_nil, act_nil]

lemma act_toStep (g : Gate ι) (r : List (Fin 2)) : act [g.toStep] r = fun ρ => g.matrix * ρ * g.matrixᴴ :=
  funext fun ρ => by rw [Gate.toStep, act_gate, act_nil]; rfl

lemma indep_flatMap {τ : Type*} {f : τ → List (Step ι)} (hf : ∀ t, Indep (f t)) : ∀ S : List τ, Indep (S.flatMap f)
  | [] => indep_nil
  | t :: S => (hf t).append (indep_flatMap hf S)

lemma act_flatMap {τ : Type*} {f : τ → List (Step ι)} (hf : ∀ t, Indep (f t)) :
    ∀ S : List τ, act (S.flatMap f) [] = seq (fun t => act (f t) []) S
  | [] => act_nil []
  | t :: S => funext fun ρ => by
      rw [List.flatMap_cons, act_append (indep_flatMap hf S), act_flatMap hf S]; rfl

lemma seq_conj {τ : Type*} (M : τ → Matrix (Bits ι) (Bits ι) ℂ) :
    ∀ S : List τ, seq (fun t ρ => M t * ρ * (M t)ᴴ) S = fun ρ => (S.map M).reverse.prod * ρ * ((S.map M).reverse.prod)ᴴ
  | [] => funext fun ρ => by simp [seq]
  | t :: S => funext fun ρ => by
      rw [seq_cons, Function.comp_apply, seq_conj M S]
      simp [conjTranspose_mul, Matrix.mul_assoc]

variable {D κF : Type} [Fintype D] [DecidableEq D] [Fintype κF] [DecidableEq κF] {m T : ℕ}

/-- The register of a Fourier transform on the qubits `e` at the place `t`: its data and its own ancillas -/
def ftReg (e : Fin m ↪ D) (t : Fin T) : Fin m ⊕ κF ↪ D ⊕ (Fin T × κF) := e.sumMap (.sectR t κF)

/-- The ancillas of the Fourier transform at the place `t` -/
def ancReg (D : Type) (t : Fin T) : κF ↪ D ⊕ (Fin T × κF) := (Function.Embedding.sectR t κF).trans .inr

variable (lF : List (Step (Fin m ⊕ κF)))

/-- The steps of a part at the place `t`. Each Fourier transform is the circuit `lF` on its own ancillas. -/
def stepsOf (t : Fin T) : Gate D ⊕ (Fin m ↪ D) → List (Step (D ⊕ (Fin T × κF)))
  | .inl g => [(g.map .inl).toStep]
  | .inr e => embedSteps (ftReg e t) 0 lF

variable (κF) in
/-- The reset of the ancillas of a part at the place `t` -/
def resetOf (t : Fin T) : Gate D ⊕ (Fin m ↪ D) →
    Matrix (Bits (D ⊕ (Fin T × κF))) (Bits (D ⊕ (Fin T × κF))) ℂ → Matrix (Bits (D ⊕ (Fin T × κF))) (Bits (D ⊕ (Fin T × κF))) ℂ
  | .inl _ => id
  | .inr _ => reset (ancReg D t)

variable (κF T) in
/-- The exact map of a part -/
def exactOf (σ : Gate D ⊕ (Fin m ↪ D)) :
    Matrix (Bits (D ⊕ (Fin T × κF))) (Bits (D ⊕ (Fin T × κF))) ℂ → Matrix (Bits (D ⊕ (Fin T × κF))) (Bits (D ⊕ (Fin T × κF))) ℂ :=
  fun ρ => onQubits .inl (partMatrix σ) * ρ * (onQubits .inl (partMatrix σ))ᴴ

/-- The error of a part -/
def errOf (ε : ℝ) : Gate D ⊕ (Fin m ↪ D) → ℝ
  | .inl _ => 0
  | .inr _ => ε

lemma indep_stepsOf (t : Fin T) : ∀ σ : Gate D ⊕ (Fin m ↪ D), Indep (stepsOf lF t σ)
  | .inl g => fun r => by rw [stepsOf, act_toStep, act_toStep]
  | .inr e => indep_embedSteps _ _

lemma act_stepsOf_inl (t : Fin T) (g : Gate D) :
    act (stepsOf lF t (.inl g)) [] = kmap fun _ : Unit => onQubits (.inl : D ↪ D ⊕ (Fin T × κF)) g.matrix := by
  rw [stepsOf, act_toStep, Gate.map_matrix, conj_eq_kmap]

lemma act_stepsOf_inr (t : Fin T) (e : Fin m ↪ D) : act (stepsOf lF t (.inr e)) [] =
    kmap fun a : Fin (kraus lF []).length => onQubits (ftReg e t) (kraus lF [])[a.1] := by
  rw [stepsOf, act_embedSteps, act_eq_kmap, embedMap_kmap]

lemma reset_ancReg (t : Fin T) (e : Fin m ↪ D) :
    reset (ancReg D t) = embedMap (ftReg (κF := κF) e t) (reset .inr) := by
  rw [reset, reset, embedMap_kmap]
  congr 1
  funext w
  rw [resetKraus, resetKraus, onQubits_trans]
  rfl

lemma exactOf_inr (t : Fin T) (e : Fin m ↪ D) :
    exactOf κF T (.inr e) = embedMap (ftReg (κF := κF) e t) fun ρ => onQubits .inl (fourier m) * ρ * (onQubits .inl (fourier m))ᴴ := by
  unfold exactOf; rw [conj_eq_kmap, conj_eq_kmap, embedMap_kmap, partMatrix, onQubits_trans, onQubits_trans]
  rfl

lemma isChannel_exactOf (σ : Gate D ⊕ (Fin m ↪ D)) : IsChannel (exactOf κF T σ) :=
  isChannel_conj (onQubits_unitary _ (partMatrix_unitary σ))

lemma disjoint_inl (t : Fin T) (j : D ↪ D) (a : κF) (b : D) : ancReg D t a ≠ (Function.Embedding.inl : D ↪ D ⊕ (Fin T × κF)) (j b) :=
  Sum.inr_ne_inl

/-- The reset of the ancillas at the place `t` commutes with the parts at other places. -/
lemma reset_comm_act {s t : Fin T} (hst : s ≠ t) (σ σ' : Gate D ⊕ (Fin m ↪ D)) :
    resetOf κF t σ' ∘ act (stepsOf lF s σ) [] = act (stepsOf lF s σ) [] ∘ resetOf κF t σ' := by
  rcases σ' with _ | _
  · rfl
  rcases σ with g | e
  · rw [act_stepsOf_inl]
    exact kmap_onQubits_comm (ancReg D t) .inl (fun _ _ => Sum.inr_ne_inl) _ _
  · rw [act_stepsOf_inr]
    refine kmap_onQubits_comm (ancReg D t) (ftReg e s) (fun a b h => ?_) _ _
    rcases b with b | b
    · exact Sum.inr_ne_inl h
    · exact hst (congrArg Prod.fst (Sum.inr_injective h)).symm

lemma reset_comm_exact (t : Fin T) (σ σ' : Gate D ⊕ (Fin m ↪ D)) :
    resetOf κF t σ' ∘ exactOf κF T σ = exactOf κF T σ ∘ resetOf κF t σ' := by
  rcases σ' with _ | _
  · rfl
  unfold exactOf; rw [conj_eq_kmap]
  exact kmap_onQubits_comm (ancReg D t) .inl (fun _ _ => Sum.inr_ne_inl) _ _

lemma length_stepsOf (t : Fin T) :
    ∀ σ : Gate D ⊕ (Fin m ↪ D), (stepsOf lF t σ).length = σ.elim (fun _ => 1) fun _ => lF.length
  | .inl _ => rfl
  | .inr _ => length_embedSteps _ _ _

variable {lF} in
/-- The error of each part, from the error of the Fourier transform -/
lemma diamondLe_part {ε : ℝ} (hF : DiamondLe (channel .inl .inl lF) (fun ρ => fourier m * ρ * (fourier m)ᴴ) ε)
    (t : Fin T) : ∀ σ : Gate D ⊕ (Fin m ↪ D), DiamondLe (resetOf κF t σ ∘ act (stepsOf lF t σ) [] ∘ resetOf κF t σ)
      (resetOf κF t σ ∘ exactOf κF T σ ∘ resetOf κF t σ) (errOf ε σ)
  | .inl g => by
      rw [errOf, resetOf, act_stepsOf_inl]; unfold exactOf; rw [partMatrix, conj_eq_kmap]
      exact DiamondLe.refl _
  | .inr e => by
      have hR : reset (.inr : κF ↪ Fin m ⊕ κF) = loadMap .inl ∘ trOut .inl := funext fun X => by
        rw [reset_inr, Function.comp_apply, loadMap, loadMat_inl]
      have h1 : reset .inr ∘ act lF [] ∘ reset .inr = (loadMap .inl ∘ channel .inl .inl lF) ∘ trOut (.inl : Fin m ↪ Fin m ⊕ κF) := by
        rw [hR, channel_eq]; rfl
      have h2 : reset .inr ∘ (fun ρ => onQubits .inl (fourier m) * ρ * (onQubits .inl (fourier m))ᴴ) ∘ reset .inr =
          (loadMap .inl ∘ fun ρ => fourier m * ρ * (fourier m)ᴴ) ∘ trOut (.inl : Fin m ↪ Fin m ⊕ κF) := by
        rw [hR]
        funext X
        simp only [Function.comp_apply, loadMap, loadMat_inl]
        rw [trOut_onQubits_pad]
      rw [resetOf, errOf, reset_ancReg t e, stepsOf, act_embedSteps, exactOf_inr t e, ← embedMap_comp, ← embedMap_comp,
        ← embedMap_comp, ← embedMap_comp, h1, h2]
      exact (((hF.comp_left (isChannel_loadMap _)).comp_right isChannel_trOut_inl)).embed _

end Measured


/-! ### The error of the whole circuit -/

section Whole

variable {κ κ' κF : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] [Fintype κF] [DecidableEq κF] {m : ℕ}

lemma prod_map_onQubits {ι ι' τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (e : ι ↪ ι')
    (f : τ → Matrix (Bits ι) (Bits ι) ℂ) : ∀ l : List τ, (l.map fun a => onQubits e (f a)).reverse.prod = onQubits e ((l.map f).reverse.prod)
  | [] => by simp [onQubits_one]
  | a :: l => by simp [prod_map_onQubits e f l, onQubits_mul]

lemma map_finRange_get {τ ω : Type*} (l : List τ) (f : τ → ω) :
    (List.finRange l.length).map (fun t => f (l.get t)) = l.map f := by
  rw [show (fun t => f (l.get t)) = f ∘ l.get from rfl, ← List.map_map, List.map_get_finRange]

lemma sum_elim_map {X Y : Type*} (a b : ℕ) : ∀ p : List (X ⊕ Y),
    (p.map (Sum.elim (fun _ => a) fun _ => b)).sum = a * p.countP (·.isLeft) + b * p.countP (·.isRight)
  | [] => by simp
  | σ :: p => by rcases σ with _ | _ <;> simp [sum_elim_map a b p, List.countP_cons] <;> ring

lemma sum_errOf (ε : ℝ) : ∀ p : List (Gate (κ ⊕ κ') ⊕ (Fin m ↪ κ ⊕ κ')), (p.map (errOf ε)).sum = ε * p.countP (·.isRight)
  | [] => by simp
  | .inl _ :: p => by simp [errOf, sum_errOf ε p]
  | .inr _ :: p => by simp [errOf, sum_errOf ε p, List.countP_cons]; ring

lemma isChannel_trOut_inl_inl : IsChannel (trOut ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans (Function.Embedding.inl : κ ⊕ κ' ↪ (κ ⊕ κ') ⊕ κF))) := by
  have h : trOut ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans (Function.Embedding.inl : κ ⊕ κ' ↪ (κ ⊕ κ') ⊕ κF)) =
      trOut .inl ∘ trOut .inl := funext fun X => trOut_trans _ _ X
  rw [h]; exact isChannel_trOut_inl.comp isChannel_trOut_inl

lemma trOut_conj_loadMap (W : Matrix (Bits (κ ⊕ κ')) (Bits (κ ⊕ κ')) ℂ) :
    trOut ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans (Function.Embedding.inl : κ ⊕ κ' ↪ (κ ⊕ κ') ⊕ κF)) ∘
      (fun ρ => onQubits .inl W * ρ * (onQubits .inl W)ᴴ) ∘ loadMap ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans .inl) =
    trOut .inl ∘ fun ρ => W * loadMap .inl ρ * Wᴴ := funext fun ρ => by
  simp only [Function.comp_apply, trOut_trans, loadMap, loadMat_trans, conjTranspose_mul, loadMat_inl]
  rw [← trOut_onQubits_pad (κ' := κF) W (pad κ κ' * ρ * (pad κ κ')ᴴ)]
  simp only [Matrix.mul_assoc]

variable {lF : List (Step (Fin m ⊕ κF))}

/-- The circuit with measurements is close to the circuit with exact Fourier transforms, with the error of the Fourier
transform at each of its places. -/
lemma diamondLe_measured {ε : ℝ} (hF : DiamondLe (channel .inl .inl lF) (fun ρ => fourier m * ρ * (fourier m)ᴴ) ε)
    (p : List (Gate (κ ⊕ κ') ⊕ (Fin m ↪ κ ⊕ κ'))) :
    DiamondLe (channel ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans .inl) ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans .inl)
        ((List.finRange p.length).flatMap fun t => stepsOf lF t (p.get t)))
      (trOut .inl ∘ fun ρ => (p.map partMatrix).reverse.prod * loadMap .inl ρ * ((p.map partMatrix).reverse.prod)ᴴ)
      (ε * p.countP (·.isRight)) := by
  have hU : seq (fun t => exactOf κF p.length (p.get t)) (List.finRange p.length) =
      fun ρ => onQubits .inl (p.map partMatrix).reverse.prod * ρ * (onQubits .inl (p.map partMatrix).reverse.prod)ᴴ := by
    rw [show (fun t => exactOf κF p.length (p.get t)) = fun t ρ => onQubits .inl (partMatrix (p.get t)) * ρ *
      (onQubits .inl (partMatrix (p.get t)))ᴴ from rfl, seq_conj, prod_map_onQubits, map_finRange_get]
  have herr : ((List.finRange p.length).map fun t => errOf ε (p.get t)).sum = ε * p.countP (·.isRight) := by
    rw [map_finRange_get, sum_errOf]
  rw [channel_eq, act_flatMap (fun t => indep_stepsOf lF t (p.get t)), ← trOut_conj_loadMap (κF := Fin p.length × κF), ← hU, ← herr]
  have hi (t : Fin p.length) (a : κF) (b : κ) : ancReg (κ ⊕ κ') t a ≠ ((Function.Embedding.inl : κ ↪ κ ⊕ κ').trans
      (Function.Embedding.inl : κ ⊕ κ' ↪ (κ ⊕ κ') ⊕ (Fin p.length × κF))) b := Sum.inr_ne_inl
  refine diamondLe_seq (Z := fun t => resetOf κF t (p.get t)) ?_ ?_ ?_ ?_ ?_ _ ?_ ?_ ?_
  · exact isChannel_trOut_inl_inl
  · exact fun t => isChannel_act _ _
  · exact fun t => isChannel_exactOf _
  · intro t
    show trOut _ ∘ resetOf κF t (p.get t) = trOut _
    rcases p.get t with g | e
    · rfl
    · exact funext fun X => trOut_reset _ (ancReg (κ ⊕ κ') t) (hi t) X
  · exact fun t => diamondLe_part hF t (p.get t)
  · exact (List.nodup_finRange p.length).imp fun {s t} hst =>
      ⟨reset_comm_act lF hst (p.get s) (p.get t), reset_comm_exact s (p.get t) (p.get s)⟩
  · exact isChannel_loadMap _
  · intro t _
    show resetOf κF t (p.get t) ∘ loadMap _ = loadMap _
    rcases p.get t with g | e
    · rfl
    · exact funext fun ρ => reset_loadMap (ancReg (κ ⊕ κ') t) _ (hi t) ρ

lemma length_measured (p : List (Gate (κ ⊕ κ') ⊕ (Fin m ↪ κ ⊕ κ'))) :
    ((List.finRange p.length).flatMap fun t => stepsOf lF t (p.get t)).length =
      p.countP (·.isLeft) + lF.length * p.countP (·.isRight) := by
  rw [List.length_flatMap]
  simp only [length_stepsOf]
  rw [map_finRange_get p (Sum.elim (fun _ => 1) fun _ => lF.length), sum_elim_map, one_mul]

end Whole

/-! ### Corollary 2 (b) -/

section Final

variable {α β : ℝ}

/-- **The Fourier transform of linear size**, as in Ref. [MEB26]: the Fourier transform on `m` qubits has a circuit with
`O(m + log³(m/ε))` operations and the error `ε` in diamond norm. The circuit may contain measurements, and later gates
may depend on their outcomes. The ancillas start in `|0⟩`, and they are discarded at the end. Our Lean proof of this
property is not in this repository (see the header of this file). -/
def LinearFourier : Prop :=
  ∃ K : ℝ, ∀ m : ℕ, 1 ≤ m → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (l : List (Step (Fin m ⊕ κ))),
      l.length ≤ K * (m + Real.logb 2 (m / ε) ^ 3) ∧
        DiamondLe (channel .inl .inl l) (fun ρ => fourier m * ρ * (fourier m)ᴴ) ε

lemma logb_cube_le {x : ℝ} (hx : 1 ≤ x) : Real.logb 2 x ^ 3 ≤ 216 * x := by
  have h1 : Real.log x ≤ x ^ (1 / 3 : ℝ) / (1 / 3) := Real.log_le_rpow_div (by linarith) (by norm_num)
  have h2 : (x ^ (1 / 3 : ℝ)) ^ 3 = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have h3 : Real.log x ^ 3 ≤ 27 * x := by
    calc Real.log x ^ 3 ≤ (x ^ (1 / 3 : ℝ) / (1 / 3)) ^ 3 := pow_le_pow_left₀ (Real.log_nonneg hx) h1 3
      _ = 27 * x := by rw [div_pow, h2]; ring
  have h4 : (1 / 2 : ℝ) ^ 3 ≤ Real.log 2 ^ 3 :=
    pow_le_pow_left₀ (by norm_num) (by linarith [Real.log_two_gt_d9]) 3
  rw [Real.logb, div_pow, div_le_iff₀ (pow_pos (Real.log_pos one_lt_two) 3)]
  nlinarith [mul_le_mul_of_nonneg_left h4 (by linarith : (0 : ℝ) ≤ x)]

lemma logb_mul_cube_le {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    Real.logb 2 (x * y) ^ 3 ≤ 4 * (216 * x + Real.logb 2 y ^ 3) := by
  have hu := Real.logb_nonneg one_lt_two hx
  have hv := Real.logb_nonneg one_lt_two hy
  rw [Real.logb_mul (by linarith : (0 : ℝ) < x).ne' (by linarith : (0 : ℝ) < y).ne']
  nlinarith [logb_cube_le hx, mul_nonneg (add_nonneg hu hv) (sq_nonneg (Real.logb 2 x - Real.logb 2 y))]

/-- **Corollary 2 (b)** from the property `LinearFourier`: with the Fourier transform of linear size, the circuit has
`O(n + log³(1/ε))` operations. In this case, the circuit may contain measurements, later gates may depend on their
outcomes, and `ε` is the error in diamond norm. -/
theorem LinearFourier.operation_count (hF : LinearFourier) (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι) (l : List (Step ι)),
      l.length ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧ ImplementsDiamond i i l (V α β (2 ^ n)) ε := by
  obtain ⟨M, C, hC, hc⟩ := exists_circuit hα hβ
  obtain ⟨K, hK⟩ := hF
  refine ⟨64 * C + 3 * M * |K| * (6 + 10368 * (M + 1)), fun n hn ε hε hε' => ?_⟩
  have hε4 : ε ^ 4 ≤ 1 / 4 := by nlinarith [pow_le_pow_left₀ hε.le hε' 4]
  obtain ⟨a, c, hM, hg, -, hb⟩ := hc n hn (ε ^ 4) (by positivity) hε4
  set ε' := ε / (6 * (M + 1)) with hε'_def
  have hε'0 : 0 < ε' := by positivity
  have hε'1 : ε' ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  obtain ⟨κF, _, _, lF, hl, hFl⟩ := hK (n + 1) (by omega) ε' hε'0 hε'1
  have hY : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  set L := Real.logb 2 (1 / ε) with hL_def
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two hY
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hcnt : ((c.flatMap Op.parts).countP (·.isRight) : ℝ) ≤ 3 * M := by
    rw [← hM]; exact_mod_cast countP_parts_right c
  refine ⟨_, inferInstance, inferInstance, (Function.Embedding.inl : Fin n ↪ Fin n ⊕ Fin a).trans .inl,
    (List.finRange (c.flatMap Op.parts).length).flatMap fun t => stepsOf lF t ((c.flatMap Op.parts).get t), ?_, ?_⟩
  · rw [length_measured, countP_parts_left]
    have hfg : (furtherGates c : ℝ) ≤ 64 * C * (n + L ^ 3) := by
      have h4 : Real.logb 2 (1 / ε ^ 4) = 4 * L := by rw [← _root_.one_div_pow, Real.logb_pow]; push_cast; ring
      rw [h4] at hg
      nlinarith [pow_nonneg hL 3]
    have h5 : ((n + 1 : ℕ) : ℝ) / ε' = ((n + 1) * (6 * (M + 1))) * (1 / ε) := by
      rw [hε'_def, div_div_eq_mul_div, mul_one_div]; push_cast; ring
    have hX : (1 : ℝ) ≤ (n + 1) * (6 * (M + 1)) := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
    have h6 := logb_mul_cube_le hX hY
    rw [← hL_def] at h6
    have hB0 : 0 ≤ Real.logb 2 (((n + 1 : ℕ) : ℝ) / ε') := by
      rw [h5]; exact Real.logb_nonneg one_lt_two (one_le_mul_of_one_le_of_one_le hX hY)
    have hB : ((n + 1 : ℕ) : ℝ) + Real.logb 2 (((n + 1 : ℕ) : ℝ) / ε') ^ 3 ≤ (6 + 10368 * (M + 1)) * (n + L ^ 3) := by
      rw [h5]; push_cast
      nlinarith [pow_nonneg hL 3, mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (pow_nonneg hL 3),
        mul_nonneg (by linarith : (0 : ℝ) ≤ n - 1) (Nat.cast_nonneg (α := ℝ) M)]
    have hlF : (lF.length : ℝ) ≤ |K| * ((6 + 10368 * (M + 1)) * (n + L ^ 3)) :=
      hl.trans ((mul_le_mul_of_nonneg_right (le_abs_self K) (add_nonneg (Nat.cast_nonneg _) (pow_nonneg hB0 3))).trans
        (mul_le_mul_of_nonneg_left hB (abs_nonneg K)))
    have h7 := mul_le_mul hlF hcnt (Nat.cast_nonneg _)
      (mul_nonneg (abs_nonneg K) (mul_nonneg (by positivity) (add_nonneg (Nat.cast_nonneg n) (pow_nonneg hL 3))))
    push_cast
    calc (furtherGates c : ℝ) + lF.length * ((c.flatMap Op.parts).countP (·.isRight) : ℕ)
        ≤ 64 * C * (n + L ^ 3) + |K| * ((6 + 10368 * (M + 1)) * (n + L ^ 3)) * (3 * M) := add_le_add hfg h7
      _ = _ := by ring
  · have h1 := diamondLe_measured hFl (c.flatMap Op.parts)
    rw [prod_parts] at h1
    refine (h1.trans (diamondLe_of_block (runExact_unitary c) (onLabels_unitary hα hβ n) hb)).mono ?_
    rw [show 2 * (ε ^ 4 / 2) = (ε ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ε)]
    have h8 : ε' * (3 * M) ≤ ε / 2 := by
      rw [hε'_def, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hcnt hε'0.le, mul_nonneg hε.le (sub_nonneg.mpr hε')]

/-- **Corollary 2 (b)** at a fixed error, from the property `LinearFourier`: `O(n)` operations. -/
theorem LinearFourier.operation_count_fixed (hF : LinearFourier) (hα : -1 < α) (hβ : -1 < β) {ε : ℝ} (hε : 0 < ε)
    (hε' : ε ≤ 1 / 4) :
    ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι) (l : List (Step ι)),
      l.length ≤ C * n ∧ ImplementsDiamond i i l (V α β (2 ^ n)) ε := by
  obtain ⟨C, h⟩ := hF.operation_count hα hβ
  set L := Real.logb 2 (1 / ε)
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε]; linarith)
  refine ⟨C * (1 + L ^ 3), fun n hn => ?_⟩
  obtain ⟨ι, _, _, i, l, hl, hi⟩ := h n hn ε hε hε'
  refine ⟨ι, _, _, i, l, hl.trans ?_, hi⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 0 < (n : ℝ) + L ^ 3 := by positivity
  have hC : 0 ≤ C := by
    by_contra hC; rw [not_le] at hC
    linarith [(Nat.cast_nonneg l.length : (0 : ℝ) ≤ l.length), mul_neg_of_neg_of_pos hC h1]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  nlinarith [mul_nonneg (pow_nonneg hL 3) (by linarith : (0 : ℝ) ≤ n - 1)]

end Final

end Jacobi
