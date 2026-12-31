import Jacobi.Fourier

open Matrix WithLp
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {σ ι ι' κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  [Fintype κ] [DecidableEq κ] {m : ℕ}

/-! ### Other names for the qubits -/

lemma onQubits_trans (e : κ ↪ ι) (e' : ι ↪ ι') (U : Matrix (Bits κ) (Bits κ) ℂ) :
    onQubits e' (onQubits e U) = onQubits (e.trans e') U := by
  ext x y
  simp only [onQubits, of_apply, Function.comp_assoc, ← ite_and, Function.Embedding.coe_trans]
  congr 1
  refine propext ⟨fun h q hq => ?_, fun h => ⟨fun q hq => h q fun a => hq _, fun q hq => h _ fun a ha => hq a (e'.injective ha)⟩⟩
  by_cases h1 : ∃ q', e' q' = q
  · obtain ⟨q', rfl⟩ := h1
    exact h.2 q' fun a ha => hq a (congrArg e' ha)
  · exact h.1 q (not_exists.1 h1)

/-- A gate on other qubits -/
def Gate.map (e : ι ↪ ι') : Gate ι → Gate ι'
  | single U t => single U (e t)
  | cnot c t h => cnot (e c) (e t) (e.injective.ne h)
  | toffoli c d t hcd hc hd => toffoli (e c) (e d) (e t) (e.injective.ne hcd) (e.injective.ne hc) (e.injective.ne hd)

lemma eq_update_iff (e : ι ↪ ι') (x y : Bits ι') (t : ι) (b : Fin 2) :
    x = Function.update y (e t) b ↔ (∀ q, (∀ a, e a ≠ q) → x q = y q) ∧ x ∘ e = Function.update (y ∘ e) t b := by
  constructor
  · rintro rfl
    exact ⟨fun q hq => Function.update_of_ne (hq t).symm _ _, Function.update_comp_eq_of_injective _ e.injective _ _⟩
  · rintro ⟨h1, h2⟩
    ext q : 1
    by_cases h : ∃ a, e a = q
    · obtain ⟨a, rfl⟩ := h
      rw [show x (e a) = (x ∘ e) a from rfl, h2, ← Function.update_comp_eq_of_injective _ e.injective]; rfl
    · rw [Function.update_of_ne fun h3 => h ⟨t, h3.symm⟩]; exact h1 q (not_exists.1 h)

lemma Gate.map_matrix (e : ι ↪ ι') (g : Gate ι) : (g.map e).matrix = onQubits e g.matrix := by
  ext x y
  cases g with
  | single U t =>
    simp only [map, matrix, onQubits, of_apply, ← ite_and, Function.comp_apply]
    congr 1
    refine propext ⟨fun h => ⟨fun q hq => h q (hq t).symm, fun q hq => h _ (e.injective.ne hq)⟩, fun h q hq => ?_⟩
    by_cases h1 : ∃ q', e q' = q
    · obtain ⟨q', rfl⟩ := h1
      exact h.2 q' fun h3 => hq (congrArg e h3)
    · exact h.1 q (not_exists.1 h1)
  | cnot c t h => simp only [map, matrix, onQubits, of_apply, eq_update_iff, ite_and, Function.comp_apply]
  | toffoli c d t => simp only [map, matrix, onQubits, of_apply, eq_update_iff, ite_and, Function.comp_apply]

/-- An element on other qubits -/
def Op.map (e : ι ↪ ι') : Op m ι → Op m ι'
  | gate g => gate (g.map e)
  | fourier e' => fourier (e'.trans e)
  | fourierInv e' => fourierInv (e'.trans e)

lemma Op.map_exact (e : ι ↪ ι') (o : Op m ι) : (o.map e).exact = onQubits e o.exact := by
  cases o with
  | gate g => exact g.map_matrix e
  | fourier e' => exact (onQubits_trans _ _ _).symm
  | fourierInv e' => exact (onQubits_trans _ _ _).symm

lemma runExact_map (e : ι ↪ ι') : ∀ c : List (Op m ι), runExact (c.map (Op.map e)) = onQubits e (runExact c)
  | [] => by simp [runExact, onQubits_one]
  | o :: c => by rw [List.map_cons, runExact_cons, runExact_cons, onQubits_mul, o.map_exact, runExact_map e c]

lemma fourierCount_map (e : ι ↪ ι') (c : List (Op m ι)) : fourierCount (c.map (Op.map e)) = fourierCount c := by
  rw [fourierCount, List.countP_map]; congr 1; ext o; cases o <;> rfl

lemma furtherGates_map (e : ι ↪ ι') (c : List (Op m ι)) : furtherGates (c.map (Op.map e)) = furtherGates c := by
  rw [furtherGates, List.countP_map]; congr 1; ext o; cases o <;> rfl

/-! ### The inverse of a circuit -/

/-- The inverse of a gate -/
def Gate.inv : Gate ι → Gate ι
  | single U t => single (star U) t
  | g => g

lemma eq_update_comm {x y : Bits ι} {t : ι} (f : Bits ι → Fin 2) (hf : ∀ x b, f (Function.update x t b) = f x) :
    x = Function.update y t (y t + f y) ↔ y = Function.update x t (x t + f x) := by
  have key {x y : Bits ι} (h : x = Function.update y t (y t + f y)) : y = Function.update x t (x t + f x) := by
    subst h
    rw [hf, Function.update_self, add_add_self, Function.update_idem, Function.update_eq_self]
  exact ⟨key, key⟩

lemma Gate.inv_matrix (g : Gate ι) : g.inv.matrix = g.matrixᴴ := by
  ext x y
  cases g with
  | single U t =>
    simp only [inv, matrix, of_apply, conjTranspose_apply, apply_ite star, star_zero]
    simp only [eq_comm (a := y _), Unitary.coe_star, star_apply]
  | cnot c t h =>
    simp only [inv, matrix, of_apply, conjTranspose_apply, apply_ite star, star_zero, star_one]
    exact if_congr (eq_update_comm (fun x => x c) fun x b => Function.update_of_ne h _ _) rfl rfl
  | toffoli c d t hcd hc hd =>
    simp only [inv, matrix, of_apply, conjTranspose_apply, apply_ite star, star_zero, star_one]
    exact if_congr (eq_update_comm (fun x => x c * x d) fun x b => by
      simp only [Function.update_of_ne hc, Function.update_of_ne hd]) rfl rfl

/-- The inverse of an element of a circuit -/
def Op.inv : Op m ι → Op m ι
  | gate g => gate g.inv
  | fourier e => fourierInv e
  | fourierInv e => fourier e

lemma Op.inv_exact (o : Op m ι) : o.inv.exact = o.exactᴴ := by
  cases o with
  | gate g => exact g.inv_matrix
  | fourier e => exact onQubits_conjTranspose _ _
  | fourierInv e => rw [inv, exact, exact, ← onQubits_conjTranspose, conjTranspose_conjTranspose]

lemma runExact_inv : ∀ c : List (Op m ι), runExact (c.map Op.inv).reverse = (runExact c)ᴴ
  | [] => by simp [runExact]
  | o :: c => by
    rw [List.map_cons, List.reverse_cons, runExact_append, runExact_inv c, runExact_cons o c, conjTranspose_mul, ← o.inv_exact]
    simp [runExact]

/-! ### Exact implementations -/

lemma onQubits_mul_pad {ι ι' κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ]
    [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] (e : ι ↪ ι') (d : κ ↪ κ') {U : Matrix (Bits (ι ⊕ κ)) (Bits (ι ⊕ κ)) ℂ}
    {K : Matrix (Bits ι) (Bits ι) ℂ} (h : U * pad ι κ = pad ι κ * K) :
    onQubits (e.sumMap d) U * pad ι' κ' = pad ι' κ' * onQubits e K := by
  ext x y
  have h1 : U (x ∘ e.sumMap d) (Sum.elim y 0 ∘ e.sumMap d) =
      if ∀ a, x (.inr (d a)) = 0 then K (x ∘ .inl ∘ e) (y ∘ e) else 0 := by
    have h2 : (Sum.elim y 0 ∘ e.sumMap d : Bits (ι ⊕ κ)) = Sum.elim (y ∘ e) 0 := by ext (a | a) <;> rfl
    rw [h2, ← mul_pad U, h, pad_mul]; rfl
  rw [mul_pad, pad_mul, onQubits, of_apply, h1, onQubits, of_apply, ← ite_and, ← ite_and]
  congr 1
  refine propext ⟨fun ⟨h2, h3⟩ => ⟨fun a => ?_, fun q hq => h2 (.inl q) ?_⟩, fun ⟨h2, h3⟩ => ⟨?_, fun a => h2 _⟩⟩
  · by_cases h4 : ∃ a', d a' = a
    · obtain ⟨a', rfl⟩ := h4; exact h3 a'
    · exact h2 (.inr a) (by rintro (b | b) h5; exacts [Sum.inl_ne_inr h5, h4 ⟨b, Sum.inr_injective h5⟩])
  · rintro (b | b) h5; exacts [hq b (Sum.inl_injective h5), Sum.inr_ne_inl h5]
  · rintro (q | a) hq; exacts [h3 q fun a h5 => hq (.inl a) (congrArg Sum.inl h5), h2 a]

variable (m) in
/-- A circuit with `f` Fourier transforms, at most `g` further gates and `w` further qubits takes every state
`|φ⟩|0…0⟩` to `(K|φ⟩)|0…0⟩`. -/
def Exact (K : Matrix (Bits ι) (Bits ι) ℂ) (f : ℕ) (g : ℝ) (w : ℕ) : Prop :=
  ∃ c : List (Op m (ι ⊕ Fin w)), fourierCount c = f ∧ furtherGates c ≤ g ∧ runExact c * pad ι (Fin w) = pad ι (Fin w) * K

namespace Exact

variable {K K' : Matrix (Bits ι) (Bits ι) ℂ} {f f' w w' : ℕ} {g g' : ℝ}

/-- A circuit on some of the qubits, with more gates and more ancillas than necessary -/
lemma embed (h : Exact m K f g w) (e : ι ↪ ι') (hg : g ≤ g') (hw : w ≤ w') : Exact m (onQubits e K) f g' w' := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨c.map (Op.map (e.sumMap (Fin.castLEEmb hw))), by rw [fourierCount_map, h1],
    by rw [furtherGates_map]; exact h2.trans hg, by rw [runExact_map]; exact onQubits_mul_pad e _ h3⟩

lemma onQubits_refl (K : Matrix (Bits ι) (Bits ι) ℂ) : onQubits (.refl ι) K = K := by
  ext x y; simp [onQubits, Function.comp_def]

lemma mono (h : Exact m K f g w) (hg : g ≤ g') (hw : w ≤ w') : Exact m K f g' w' :=
  onQubits_refl K ▸ h.embed (.refl ι) hg hw

lemma mul (h : Exact m K f g w) (h' : Exact m K' f' g' w) : Exact m (K' * K) (f + f') (g + g') w := by
  obtain ⟨c, h1, h2, h3⟩ := h
  obtain ⟨c', h1', h2', h3'⟩ := h'
  refine ⟨c ++ c', by rw [← h1, ← h1']; exact List.countP_append, ?_, ?_⟩
  · rw [furtherGates, List.countP_append]; push_cast; exact add_le_add h2 h2'
  · rw [runExact_append, Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h3', Matrix.mul_assoc]

lemma one : Exact m (1 : Matrix (Bits ι) (Bits ι) ℂ) 0 0 0 := ⟨[], rfl, by simp [furtherGates], by simp [runExact]⟩

lemma onQubits_inl_mul_pad (K : Matrix (Bits ι) (Bits ι) ℂ) :
    onQubits (.inl : ι ↪ ι ⊕ κ) K * pad ι κ = pad ι κ * K := by
  ext x y
  rw [mul_pad, pad_mul, onQubits, of_apply]
  have h2 : (∀ q : ι ⊕ κ, (∀ a, Function.Embedding.inl a ≠ q) → x q = (Sum.elim y 0 : Bits (ι ⊕ κ)) q) ↔
      ∀ a, x (.inr a) = 0 :=
    ⟨fun h a => h (.inr a) (by simp), by rintro h (q | a) hq; exacts [absurd rfl (hq q), h a]⟩
  simp only [h2]; rfl

lemma op (o : Op m ι) : Exact m o.exact (if o.isFourier then 1 else 0) (if o.isFourier then 0 else 1) 0 :=
  ⟨[o.map .inl], by cases o <;> rfl, by cases o <;> simp [furtherGates, Op.isFourier, Op.map], by
    rw [runExact, List.map_singleton, List.reverse_singleton, List.prod_singleton, Op.map_exact, onQubits_inl_mul_pad]⟩

lemma gate (g : Gate ι) : Exact m g.matrix 0 1 0 := op (.gate g)

lemma fourier (e : Fin m ↪ ι) : Exact m (onQubits e (Jacobi.fourier m)) 1 0 0 := op (.fourier e)

lemma unitary (h : Exact m K f g w) : Kᴴ * K = 1 := by
  obtain ⟨c, -, -, h3⟩ := h
  have h4 : (pad ι (Fin w))ᴴ * pad ι (Fin w) = 1 := by
    ext x y
    rw [mul_pad, conjTranspose_apply, pad, of_apply, Matrix.one_apply, apply_ite star, star_one, star_zero]
    exact if_congr ⟨fun h => funext fun q => (congrFun h (.inl q)).symm, fun h => by rw [h]⟩ rfl rfl
  calc Kᴴ * K = (pad ι (Fin w) * K)ᴴ * (pad ι (Fin w) * K) := by
        rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pad ι (Fin w)) K, h4, Matrix.one_mul]
    _ = 1 := by
        rw [← h3, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (runExact c), runExact_unitary, Matrix.one_mul, h4]

lemma inv (h : Exact m K f g w) : Exact m Kᴴ f g w := by
  have hK := h.unitary
  obtain ⟨c, h1, h2, h3⟩ := h
  have h4 (o : Op m (ι ⊕ Fin w)) : o.inv.isFourier = o.isFourier := by cases o <;> rfl
  refine ⟨(c.map Op.inv).reverse, ?_, ?_, ?_⟩
  · rw [← h1, fourierCount, fourierCount, List.countP_reverse, List.countP_map]; congr 1; ext o; exact h4 o
  · refine le_of_eq_of_le ?_ h2
    rw [furtherGates, furtherGates, List.countP_reverse, List.countP_map]; congr 2; ext o; simp [h4 o]
  · rw [runExact_inv]
    calc (runExact c)ᴴ * pad ι (Fin w) = (runExact c)ᴴ * (runExact c * pad ι (Fin w)) * Kᴴ := by
          rw [h3, Matrix.mul_assoc, Matrix.mul_assoc _ K, mul_eq_one_comm.1 hK, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc _ (runExact c), runExact_unitary, Matrix.one_mul]

lemma of_list {ω : Type*} [Fintype ω] [DecidableEq ω] (hw : Fintype.card ω ≤ w) {c : List (Op m (ι ⊕ ω))}
    (h1 : fourierCount c = f) (h2 : furtherGates c ≤ g) (h3 : runExact c * pad ι ω = pad ι ω * K) : Exact m K f g w := by
  obtain ⟨d⟩ : Nonempty (ω ↪ Fin w) := Function.Embedding.nonempty_of_card_le (by simpa using hw)
  exact ⟨c.map (Op.map (Function.Embedding.sumMap (.refl ι) d)), by rw [fourierCount_map, h1], by rwa [furtherGates_map], by
    rw [runExact_map, onQubits_mul_pad _ _ h3, onQubits_refl]⟩

/-- Qubits that start and end in `|0⟩` are ancillas. -/
lemma flatten {r : ℕ} (hr : Fintype.card κ ≤ r) {K : Matrix (Bits (ι ⊕ κ)) (Bits (ι ⊕ κ)) ℂ}
    {L : Matrix (Bits ι) (Bits ι) ℂ} (h : Exact m K f g w) (hL : K * pad ι κ = pad ι κ * L) : Exact m L f g (r + w) := by
  obtain ⟨c, h1, h2, h3⟩ := h
  refine of_list (ω := κ ⊕ Fin w) (c := c.map (Op.map (Equiv.sumAssoc ι κ (Fin w)).toEmbedding)) (by simpa using hr)
    (by rw [fourierCount_map, h1]) (by rwa [furtherGates_map]) ?_
  ext v x
  have h4 : (Sum.elim x 0 ∘ (Equiv.sumAssoc ι κ (Fin w)).toEmbedding : Bits ((ι ⊕ κ) ⊕ Fin w)) = Sum.elim (Sum.elim x 0) 0 := by
    ext ((a | a) | a) <;> rfl
  have h5 := congrFun (congrFun h3 (v ∘ (Equiv.sumAssoc ι κ (Fin w)).toEmbedding)) (Sum.elim x 0)
  have h6 := congrFun (congrFun hL ((v ∘ (Equiv.sumAssoc ι κ (Fin w)).toEmbedding) ∘ .inl)) x
  rw [mul_pad, pad_mul] at h5 h6
  rw [runExact_map, mul_pad, pad_mul, onQubits, of_apply, ite_eq_left, h4, h5, h6]
  · by_cases h7 : ∀ a, v (.inr a) = 0
    · have h8 (a : Fin w) : (v ∘ (Equiv.sumAssoc ι κ (Fin w)).toEmbedding) (.inr a) = 0 := h7 (.inr a)
      have h9 (a : κ) : ((v ∘ (Equiv.sumAssoc ι κ (Fin w)).toEmbedding) ∘ .inl) (.inr a) = 0 := h7 (.inl a)
      rw [ite_eq_left h8, ite_eq_left h9, ite_eq_left h7]; rfl
    · rw [ite_eq_right h7]
      split_ifs with h8 h9
      · exact absurd (by rintro (a | a); exacts [h9 a, h8 a]) h7
      · rfl
      · rfl
  · intro q hq; exact absurd ((Equiv.sumAssoc ι κ (Fin w)).apply_symm_apply q) (hq _)

end Exact

end Jacobi
