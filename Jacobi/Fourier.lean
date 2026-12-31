import Jacobi.Measure
import Jacobi.OpNorm

open Matrix WithLp
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {m : ℕ}

/-! ### Circuits that contain Fourier transforms -/

/-- `U` on the qubits in the register `e`, and the identity on all other qubits -/
def onQubits (e : κ ↪ ι) (U : Matrix (Bits κ) (Bits κ) ℂ) : Matrix (Bits ι) (Bits ι) ℂ :=
  .of fun x y => if ∀ q, (∀ a, e a ≠ q) → x q = y q then U (x ∘ e) (y ∘ e) else 0

/-- The number with the binary digits `x`. The qubit `i` has the weight `2 ^ i`. -/
def label (x : Bits (Fin m)) : ℕ := finFunctionFinEquiv x

/-- The Fourier transform on `m` qubits, with the entries `e^(2πi xy / 2^m) / √(2^m)` -/
def fourier (m : ℕ) : Matrix (Bits (Fin m)) (Bits (Fin m)) ℂ :=
  .of fun x y => (1 / √(2 ^ m) : ℝ) * Complex.exp ((2 * Real.pi * (label x * label y) / 2 ^ m : ℝ) * Complex.I)

/-- The state `|φ⟩|0…0⟩`, where the qubits `κ` are in `|0⟩` -/
def addAncillas (κ : Type*) [Fintype κ] (φ : Bits ι → ℂ) : Bits (ι ⊕ κ) → ℂ :=
  fun x => if ∀ a, x (.inr a) = 0 then φ (x ∘ .inl) else 0

/-- An approximate Fourier transform with error `ε`: a unitary matrix on `m` qubits and on further
ancillas `κ`, which takes every state `|φ⟩|0⟩` to a state within the distance `ε` of `(𝓕|φ⟩)|0⟩` -/
def IsFourier (G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ) (ε : ℝ) : Prop :=
  Gᴴ * G = 1 ∧ ∀ φ : Bits (Fin m) → ℂ,
    ‖toLp 2 (G *ᵥ addAncillas κ φ - addAncillas κ (fourier m *ᵥ φ))‖ ≤ ε * ‖toLp 2 φ‖

/-- The elements of a circuit: gates, and Fourier transforms on `m` qubits or their inverses -/
inductive Op (m : ℕ) (ι : Type*)
  | gate (g : Gate ι)
  | fourier (e : Fin m ↪ ι)
  | fourierInv (e : Fin m ↪ ι)

/-- Is this element a Fourier transform or the inverse of a Fourier transform? -/
def Op.isFourier : Op m ι → Bool
  | gate _ => false
  | _ => true

/-- The matrix of an element if the matrix `G` implements the Fourier transform with the ancillas `κ` -/
def Op.matrix (G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ) : Op m ι → Matrix (Bits (ι ⊕ κ)) (Bits (ι ⊕ κ)) ℂ
  | gate g => onQubits .inl g.matrix
  | fourier e => onQubits (e.sumMap (.refl κ)) G
  | fourierInv e => onQubits (e.sumMap (.refl κ)) Gᴴ

/-- The matrix of a circuit in which `G` implements the Fourier transforms. The first element acts first. -/
def runWith (G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ) (c : List (Op m ι)) :
    Matrix (Bits (ι ⊕ κ)) (Bits (ι ⊕ κ)) ℂ := (c.map (Op.matrix G)).reverse.prod

/-- The number of Fourier transforms and of their inverses -/
def fourierCount (c : List (Op m ι)) : ℕ := c.countP Op.isFourier

/-- The number of further gates -/
def furtherGates (c : List (Op m ι)) : ℕ := c.countP (!Op.isFourier ·)

/-! ### Operations on some of the qubits -/

/-- The labels of the qubits outside and inside of a register -/
def split (e : κ ↪ ι) : Bits ι ≃ ({q // ∀ a, e a ≠ q} → Fin 2) × Bits κ where
  toFun x := (fun q => x q, x ∘ e)
  invFun p q := if h : ∃ a, e a = q then p.2 h.choose else p.1 ⟨q, not_exists.1 h⟩
  left_inv x := by
    ext q : 1
    by_cases h : ∃ a, e a = q
    · simp only [h, dite_true, Function.comp_apply, h.choose_spec]
    · simp [h]
  right_inv p := by
    refine Prod.ext (funext fun q => ?_) (funext fun a => ?_)
    · have h : ¬∃ a, e a = q := not_exists.2 q.2
      simp [h]
    · have h : ∃ b, e b = e a := ⟨a, rfl⟩
      simp only [Function.comp_apply, h, dite_true, e.injective h.choose_spec]

lemma split_symm_comp (e : κ ↪ ι) (p) : (split e).symm p ∘ e = p.2 := congrArg Prod.snd ((split e).apply_symm_apply p)

lemma split_symm_eq (e : κ ↪ ι) (p p') :
    (∀ q, (∀ a, e a ≠ q) → (split e).symm p q = (split e).symm p' q) ↔ p.1 = p'.1 := by
  have h (p) (q : {q // ∀ a, e a ≠ q}) : (split e).symm p q = p.1 q :=
    congrFun (congrArg Prod.fst ((split e).apply_symm_apply p)) q
  exact ⟨fun h1 => funext fun q => by rw [← h, ← h, h1 q q.2], fun h1 q hq => by rw [h p ⟨q, hq⟩, h p' ⟨q, hq⟩, h1]⟩

lemma onQubits_split (e : κ ↪ ι) (U : Matrix (Bits κ) (Bits κ) ℂ) (p p') :
    onQubits e U ((split e).symm p) ((split e).symm p') = if p.1 = p'.1 then U p.2 p'.2 else 0 := by
  simp only [onQubits, of_apply, split_symm_eq, split_symm_comp]

lemma onQubits_eq (e : κ ↪ ι) (U : Matrix (Bits κ) (Bits κ) ℂ) :
    onQubits e U = (kroneckerMap (· * ·) (1 : Matrix ({q // ∀ a, e a ≠ q} → Fin 2) _ ℂ) U).submatrix (split e) (split e) := by
  ext x y
  obtain ⟨p, rfl⟩ := (split e).symm.surjective x
  obtain ⟨p', rfl⟩ := (split e).symm.surjective y
  rw [onQubits_split]
  simp [Matrix.one_apply]

lemma onQubits_mul (e : κ ↪ ι) (U U' : Matrix (Bits κ) (Bits κ) ℂ) :
    onQubits e (U * U') = onQubits e U * onQubits e U' := by
  simp only [onQubits_eq, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

lemma onQubits_one (e : κ ↪ ι) : onQubits e (1 : Matrix (Bits κ) (Bits κ) ℂ) = 1 := by
  simp [onQubits_eq]

lemma onQubits_conjTranspose (e : κ ↪ ι) (U : Matrix (Bits κ) (Bits κ) ℂ) : onQubits e Uᴴ = (onQubits e U)ᴴ := by
  simp only [onQubits_eq, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

lemma norm_onQubits_le (e : κ ↪ ι) (U : Matrix (Bits κ) (Bits κ) ℂ) : ‖onQubits e U‖ ≤ ‖U‖ :=
  norm_le_of_split (split e) (split e) U (onQubits_split e U)

/-! ### Approximate Fourier transforms -/

/-- The isometry that takes `|φ⟩` to `|φ⟩|0…0⟩` -/
def pad (ι κ : Type*) [Fintype ι] [DecidableEq ι] [Fintype κ] : Matrix (Bits (ι ⊕ κ)) (Bits ι) ℂ :=
  .of fun x y => if x = Sum.elim y 0 then 1 else 0

lemma eq_elim_iff {x : Bits (ι ⊕ κ)} {y : Bits ι} : x = Sum.elim y 0 ↔ (∀ a, x (.inr a) = 0) ∧ x ∘ .inl = y := by
  constructor
  · rintro rfl; exact ⟨fun _ => rfl, rfl⟩
  · rintro ⟨h, rfl⟩; ext (q | a) <;> simp [h]

lemma mul_pad {δ : Type*} (A : Matrix δ (Bits (ι ⊕ κ)) ℂ) (x : δ) (y : Bits ι) :
    (A * pad ι κ) x y = A x (Sum.elim y 0) := by
  simp [Matrix.mul_apply, pad]

lemma pad_mul {δ : Type*} (K : Matrix (Bits ι) δ ℂ) (x : Bits (ι ⊕ κ)) (y : δ) :
    (pad ι κ * K) x y = if ∀ a, x (.inr a) = 0 then K (x ∘ .inl) y else 0 := by
  simp only [Matrix.mul_apply, pad, of_apply, eq_elim_iff, ite_and, ite_mul, one_mul, zero_mul]
  split_ifs <;> simp

lemma pad_mulVec (φ : Bits ι → ℂ) : pad ι κ *ᵥ φ = addAncillas κ φ := by
  ext x
  simp only [mulVec, dotProduct, pad, of_apply, eq_elim_iff, ite_and, ite_mul, one_mul, zero_mul, addAncillas]
  split_ifs <;> simp

lemma norm_fourier_sub_le {G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ} {ε : ℝ} (hG : IsFourier G ε) :
    ‖G * pad (Fin m) κ - pad (Fin m) κ * fourier m‖ ≤ ε := by
  have h (φ : Bits (Fin m) → ℂ) := hG.2 φ
  refine norm_le_of_forall ?_ fun φ => ?_
  · have h1 := (norm_nonneg _).trans (h (Pi.single 0 1))
    rwa [show ‖toLp 2 (Pi.single 0 1 : Bits (Fin m) → ℂ)‖ = 1 by simp, mul_one] at h1
  · rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, pad_mulVec, pad_mulVec]; exact h φ

/-- The matrix of an element with the exact Fourier transform -/
def Op.exact : Op m ι → Matrix (Bits ι) (Bits ι) ℂ
  | gate g => g.matrix
  | fourier e => onQubits e (Jacobi.fourier m)
  | fourierInv e => onQubits e (Jacobi.fourier m)ᴴ

/-- The matrix of a circuit with exact Fourier transforms -/
def runExact (c : List (Op m ι)) : Matrix (Bits ι) (Bits ι) ℂ := (c.map Op.exact).reverse.prod

lemma runExact_cons (o : Op m ι) (c : List (Op m ι)) : runExact (o :: c) = runExact c * o.exact := by simp [runExact]

lemma runExact_append (c c' : List (Op m ι)) : runExact (c ++ c') = runExact c' * runExact c := by simp [runExact]

lemma runWith_cons (G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ) (o : Op m ι) (c : List (Op m ι)) :
    runWith G (o :: c) = runWith G c * o.matrix G := by simp [runWith]

lemma label_injective : Function.Injective (label (m := m)) := fun _ _ h => finFunctionFinEquiv.injective (Fin.ext h)

lemma label_lt (x : Bits (Fin m)) : label x < 2 ^ m := (finFunctionFinEquiv x).2

lemma fourier_unitary (m : ℕ) : (fourier m)ᴴ * fourier m = 1 := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (2 ^ m : ℕ)) with hζ
  have h0 : ((2 : ℕ) ^ m) ≠ 0 := by positivity
  have hp : IsPrimitiveRoot ζ (2 ^ m) := Complex.isPrimitiveRoot_exp _ h0
  have h1 (x y : Bits (Fin m)) : fourier m x y = (1 / √(2 ^ m) : ℝ) * (ζ ^ label y) ^ label x := by
    rw [fourier, of_apply, ← pow_mul, ← Complex.exp_natCast_mul]
    congr 2; push_cast; ring
  have h2 : ((1 / √(2 ^ m) : ℝ) : ℂ) * (1 / √(2 ^ m) : ℝ) = 1 / 2 ^ m := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (by positivity)]; push_cast; ring
  ext y y'
  rw [Matrix.mul_apply]
  set w := (starRingEnd ℂ) (ζ ^ label y) * ζ ^ label y' with hw
  have hn : (starRingEnd ℂ) (ζ ^ label y) * ζ ^ label y = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hp.norm'_eq_one h0]; simp
  have h3 : ∑ x, (fourier m)ᴴ y x * fourier m x y' = 1 / 2 ^ m * ∑ i ∈ Finset.range (2 ^ m), w ^ i := by
    rw [Finset.sum_range, Finset.mul_sum, ← finFunctionFinEquiv.sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [conjTranspose_apply, h1, h1, RCLike.star_def, map_mul, Complex.conj_ofReal, map_pow, ← h2, hw, mul_pow]
    simp only [label]; ring
  rw [h3]
  by_cases h : y = y'
  · subst h
    rw [hw, hn]; simp
  · rw [Matrix.one_apply_ne h]
    have h4 : w ^ 2 ^ m = 1 := by
      rw [hw, mul_pow, ← map_pow, ← pow_mul, ← pow_mul, mul_comm (label y), mul_comm (label y'), pow_mul, pow_mul, hp.pow_eq_one]
      simp
    have h5 : w ≠ 1 := fun h6 => h (label_injective (hp.pow_inj (label_lt y) (label_lt y') (by
      have := congrArg (ζ ^ label y * ·) h6
      simp only [hw, ← mul_assoc, mul_one] at this
      rw [mul_comm (ζ ^ label y), hn, one_mul] at this
      exact this.symm)))
    rw [geom_sum_eq h5, h4]; simp

lemma onQubits_unitary (e : κ ↪ ι) {U : Matrix (Bits κ) (Bits κ) ℂ} (h : Uᴴ * U = 1) :
    (onQubits e U)ᴴ * onQubits e U = 1 := by
  rw [← onQubits_conjTranspose, ← onQubits_mul, h, onQubits_one]

lemma Op.unitary {G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ} (hG : Gᴴ * G = 1) (o : Op m ι) :
    (o.matrix G)ᴴ * o.matrix G = 1 := by
  cases o with
  | gate g => exact onQubits_unitary _ g.unitary
  | fourier e => exact onQubits_unitary _ hG
  | fourierInv e => exact onQubits_unitary _ (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 hG)

lemma Op.exact_unitary (o : Op m ι) : o.exactᴴ * o.exact = 1 := by
  cases o with
  | gate g => exact g.unitary
  | fourier e => exact onQubits_unitary _ (fourier_unitary m)
  | fourierInv e =>
    exact onQubits_unitary _ (by rw [conjTranspose_conjTranspose]; exact mul_eq_one_comm.1 (fourier_unitary m))

lemma runExact_unitary : ∀ c : List (Op m ι), (runExact c)ᴴ * runExact c = 1
  | [] => by simp [runExact]
  | o :: c => by
    rw [runExact_cons, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (runExact c), runExact_unitary c,
      Matrix.one_mul, o.exact_unitary]

lemma runWith_unitary {G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ} (hG : Gᴴ * G = 1) :
    ∀ c : List (Op m ι), (runWith G c)ᴴ * runWith G c = 1
  | [] => by simp [runWith]
  | o :: c => by
    rw [runWith_cons, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (runWith G c), runWith_unitary hG c,
      Matrix.one_mul, o.unitary hG]

/-- The state of the ancillas `κ` only matters inside of the register. -/
lemma norm_onQubits_sub_le (e : Fin m ↪ ι) (G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ)
    (K : Matrix (Bits (Fin m)) (Bits (Fin m)) ℂ) :
    ‖onQubits (e.sumMap (.refl κ)) G * pad ι κ - pad ι κ * onQubits e K‖ ≤ ‖G * pad (Fin m) κ - pad (Fin m) κ * K‖ := by
  let s : Bits (ι ⊕ κ) ≃ ({q // ∀ a, e a ≠ q} → Fin 2) × Bits (Fin m ⊕ κ) :=
    (Equiv.sumArrowEquivProdArrow ι κ (Fin 2)).trans <| ((split e).prodCongr (.refl _)).trans <|
      (Equiv.prodAssoc _ _ _).trans <| (Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow _ κ (Fin 2)).symm
  refine norm_le_of_split s (split e) _ fun p p' => ?_
  have h1 : s.symm p = Sum.elim ((split e).symm (p.1, p.2 ∘ .inl)) (p.2 ∘ .inr) := rfl
  have h2 : (Sum.elim ((split e).symm (p.1, p.2 ∘ .inl)) (p.2 ∘ .inr) : Bits (ι ⊕ κ)) ∘ e.sumMap (.refl κ) = p.2 := by
    ext (a | a)
    · exact congrArg _ (congrFun (split_symm_comp e (p.1, p.2 ∘ .inl)) a)
    · rfl
  have h3 : (Sum.elim ((split e).symm p') 0 : Bits (ι ⊕ κ)) ∘ e.sumMap (.refl κ) = Sum.elim p'.2 0 := by
    ext (a | a)
    · exact congrArg _ (congrFun (split_symm_comp e p') a)
    · rfl
  rw [Matrix.sub_apply, mul_pad, pad_mul, Matrix.sub_apply, mul_pad, pad_mul, h1]
  simp only [Sum.elim_inr, Sum.elim_comp_inl, onQubits_split]
  rw [onQubits, of_apply, h2, h3]
  have h4 : (∀ q, (∀ a, e.sumMap (.refl κ) a ≠ q) → (Sum.elim ((split e).symm (p.1, p.2 ∘ .inl)) (p.2 ∘ .inr) : Bits (ι ⊕ κ)) q =
      (Sum.elim ((split e).symm p') 0 : Bits (ι ⊕ κ)) q) ↔ p.1 = p'.1 := by
    rw [← split_symm_eq e (p.1, p.2 ∘ .inl) p']
    constructor
    · intro h q hq
      exact h (.inl q) (by rintro (a | a) h5 <;> simp_all)
    · rintro h (q | a) hq
      · exact h q fun a h5 => hq (.inl a) (by simp [h5])
      · exact absurd rfl (hq (.inr a))
  simp only [h4, Function.comp_apply]
  split_ifs <;> simp

/-- **Approximate Fourier transforms.** The error of a circuit is at most the number of Fourier transforms
times the error of each of them. -/
lemma norm_runWith_sub_le {G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ} {ε : ℝ} (hG : IsFourier G ε) :
    ∀ c : List (Op m ι), ‖runWith G c * pad ι κ - pad ι κ * runExact c‖ ≤ fourierCount c * ε
  | [] => by simp [runWith, runExact, fourierCount]
  | o :: c => by
    have h0 : ‖G * pad (Fin m) κ - pad (Fin m) κ * fourier m‖ ≤ ε := norm_fourier_sub_le hG
    have h1 : ‖o.matrix G * pad ι κ - pad ι κ * o.exact‖ ≤ (if o.isFourier then 1 else 0) * ε := by
      cases o with
      | gate g =>
        refine le_of_eq ?_
        simp only [Op.isFourier, Bool.false_eq_true, ite_false, zero_mul, norm_eq_zero, sub_eq_zero]
        ext x y
        rw [mul_pad, pad_mul, Op.matrix, Op.exact, onQubits, of_apply]
        have h2 : (∀ q : ι ⊕ κ, (∀ a, Function.Embedding.inl a ≠ q) → x q = (Sum.elim y 0 : Bits (ι ⊕ κ)) q) ↔
            ∀ a, x (.inr a) = 0 :=
          ⟨fun h a => h (.inr a) (by simp), by rintro h (q | a) hq; exacts [absurd rfl (hq q), h a]⟩
        simp only [h2]; rfl
      | fourier e =>
        simp only [Op.isFourier, ite_true, one_mul]
        exact (norm_onQubits_sub_le e G _).trans h0
      | fourierInv e =>
        simp only [Op.isFourier, ite_true, one_mul]
        refine (norm_onQubits_sub_le e Gᴴ _).trans (le_trans ?_ h0)
        have h2 : Gᴴ * pad (Fin m) κ - pad (Fin m) κ * (fourier m)ᴴ =
            Gᴴ * (-(G * pad (Fin m) κ - pad (Fin m) κ * fourier m)) * (fourier m)ᴴ := by
          rw [neg_sub, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hG.1, Matrix.one_mul, Matrix.sub_mul,
            Matrix.mul_assoc _ (fourier m), mul_eq_one_comm.1 (fourier_unitary m), Matrix.mul_one]
        rw [h2]
        refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans ?_)
        · rw [l2_opNorm_conjTranspose]; exact norm_le_one_of_unitary (fourier_unitary m)
        · refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans (norm_neg _).le)
          rw [l2_opNorm_conjTranspose]; exact norm_le_one_of_unitary hG.1
    have h2 : runWith G (o :: c) * pad ι κ - pad ι κ * runExact (o :: c) =
        runWith G c * (o.matrix G * pad ι κ - pad ι κ * o.exact) + (runWith G c * pad ι κ - pad ι κ * runExact c) * o.exact := by
      rw [runWith_cons, runExact_cons, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
        sub_add_sub_cancel]
    have h3 : (fourierCount (o :: c) : ℝ) = (if o.isFourier then 1 else 0) + fourierCount c := by
      rw [fourierCount, List.countP_cons, fourierCount]; push_cast; ring
    rw [h2, h3, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_ |>.trans h1)
      exact norm_le_one_of_unitary (runWith_unitary hG.1 c)
    · refine (l2_opNorm_mul _ _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_ |>.trans (norm_runWith_sub_le hG c))
      exact norm_le_one_of_unitary o.exact_unitary

end Jacobi
