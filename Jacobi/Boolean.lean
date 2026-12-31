import Jacobi.Impl

open Matrix WithLp
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {X Y ι ι' κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] {m : ℕ}

/-! ### Boolean functions -/

/-- The functions in the list `l` can be computed one after the other. Each of them has the form `u + v * w`,
where `u`, `v` and `w` are in `F` or earlier in the list. -/
def Chain (F : Set (X → Fin 2)) : List (X → Fin 2) → Prop
  | [] => True
  | f :: l => (∃ u ∈ F, ∃ v ∈ F, ∃ w ∈ F, f = fun x => u x + v x * w x) ∧ Chain (insert f F) l

/-- All functions in `G` can be computed from the functions in `F` with at most `k` steps. -/
def Comp (F : Set (X → Fin 2)) (k : ℕ) (G : Set (X → Fin 2)) : Prop :=
  ∃ l, Chain F l ∧ l.length ≤ k ∧ G ⊆ F ∪ {f | f ∈ l}

variable {F F' G G' H : Set (X → Fin 2)} {k k' : ℕ}

lemma Chain.mono : ∀ {l : List (X → Fin 2)} {F F' : Set (X → Fin 2)}, F ⊆ F' → Chain F l → Chain F' l
  | [], _, _, _, _ => trivial
  | _ :: _, _, _, hF, ⟨⟨u, hu, v, hv, w, hw, h⟩, h'⟩ =>
    ⟨⟨u, hF hu, v, hF hv, w, hF hw, h⟩, h'.mono (Set.insert_subset_insert hF)⟩

lemma Chain.append : ∀ {F : Set (X → Fin 2)} {l l' : List (X → Fin 2)}, Chain F l → Chain (F ∪ {f | f ∈ l}) l' → Chain F (l ++ l')
  | F, [], l', _, h' => by simpa using h'
  | F, f :: l, l', ⟨h, h1⟩, h' => ⟨h, h1.append (by
      convert h' using 1; ext g; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]; tauto)⟩

namespace Comp

lemma mono (h : Comp F k G) (hF : F ⊆ F') (hk : k ≤ k') (hG : G' ⊆ G) : Comp F' k' G' :=
  let ⟨l, h1, h2, h3⟩ := h
  ⟨l, h1.mono hF, h2.trans hk, hG.trans (h3.trans (Set.union_subset_union_left _ hF))⟩

lemma of_subset (h : G ⊆ F) : Comp F k G := ⟨[], trivial, Nat.zero_le _, h.trans Set.subset_union_left⟩

lemma trans (h : Comp F k G) (h' : Comp (F ∪ G) k' H) : Comp F (k + k') (G ∪ H) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  obtain ⟨l', h1', h2', h3'⟩ := h'
  have h4 : F ∪ G ⊆ F ∪ {f | f ∈ l} := Set.union_subset Set.subset_union_left h3
  refine ⟨l ++ l', h1.append (h1'.mono h4), by rw [List.length_append]; omega, ?_⟩
  have h5 : F ∪ {f | f ∈ l ++ l'} = (F ∪ {f | f ∈ l}) ∪ {f | f ∈ l'} := by
    ext g; simp only [Set.mem_union, Set.mem_ofPred_eq, List.mem_append]; tauto
  rw [h5]
  exact Set.union_subset (h3.trans Set.subset_union_left) (h3'.trans (Set.union_subset_union_left _ h4))

lemma union (h : Comp F k G) (h' : Comp F k' H) : Comp F (k + k') (G ∪ H) :=
  h.trans (h'.mono Set.subset_union_left le_rfl subset_rfl)

lemma step {u v w : X → Fin 2} (hu : u ∈ F) (hv : v ∈ F) (hw : w ∈ F) : Comp F 1 {fun x => u x + v x * w x} :=
  ⟨[fun x => u x + v x * w x], ⟨⟨u, hu, v, hv, w, hw, rfl⟩, trivial⟩, le_rfl, by simp⟩

/-- The functions for the indices in a finite set, one after the other -/
lemma biUnion {ι : Type*} (s : Finset ι) (f : ι → Set (X → Fin 2)) (h : ∀ i ∈ s, Comp F k (f i)) :
    Comp F (s.card * k) (⋃ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using of_subset (Set.empty_subset _)
  | insert a s ha ih =>
    rw [Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, Finset.set_biUnion_insert]
    exact (h a (Finset.mem_insert_self a s)).union (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end Comp

/-- The same steps for functions on another set -/
lemma Chain.lift (ψ : X → Y) : ∀ {l : List (X → Fin 2)} {F : Set (X → Fin 2)} {F' : Set (Y → Fin 2)},
    (∀ f ∈ F, ∃ f' ∈ F', f' ∘ ψ = f) → Chain F l → ∃ l', Chain F' l' ∧ l'.length = l.length ∧ ∀ f ∈ l, ∃ f' ∈ l', f' ∘ ψ = f
  | [], _, _, _, _ => ⟨[], trivial, rfl, by simp⟩
  | f :: l, F, F', h, ⟨⟨u, hu, v, hv, w, hw, hf⟩, h'⟩ => by
    obtain ⟨u', hu', rfl⟩ := h u hu
    obtain ⟨v', hv', rfl⟩ := h v hv
    obtain ⟨w', hw', rfl⟩ := h w hw
    obtain ⟨l', h1, h2, h3⟩ := h'.lift ψ (F' := insert (fun y => u' y + v' y * w' y) F') (by
      rintro g (rfl | hg)
      · exact ⟨_, Set.mem_insert _ _, hf.symm⟩
      · obtain ⟨g', h4, h5⟩ := h g hg; exact ⟨g', Set.mem_insert_of_mem _ h4, h5⟩)
    refine ⟨_ :: l', ⟨⟨u', hu', v', hv', w', hw', rfl⟩, h1⟩, by simp [h2], ?_⟩
    rintro g (_ | ⟨_, hg⟩)
    · exact ⟨_, List.mem_cons_self, hf.symm⟩
    · obtain ⟨g', h4, h5⟩ := h3 g hg; exact ⟨g', List.mem_cons_of_mem _ h4, h5⟩

/-- We compute the functions in `G` from the functions in `F` in several stages. Each stage has at most `w` steps
and then keeps the values of some functions. In total, there are at most `g` gates and at most `r` such values. -/
inductive Reach (w : ℕ) (F : Set (X → Fin 2)) : ℕ → ℕ → Set (X → Fin 2) → Prop
  | refl (g r : ℕ) : Reach w F g r F
  | stage {g r k G H} (l : List (X → Fin 2)) : Reach w F g r G → Comp G k H → k ≤ w → (∀ f ∈ l, f ∈ G ∪ H) →
      Reach w F (g + 12 * k + 3 * l.length) (r + l.length) (G ∪ {f | f ∈ l})

lemma Reach.add {w g r : ℕ} (h : Reach w F g r G) (g' r' : ℕ) : Reach w F (g + g') (r + r') G := by
  induction h with
  | refl => exact .refl _ _
  | stage l _ h1 h2 h3 ih => convert ih.stage l h1 h2 h3 using 1 <;> ring

lemma Reach.le {w g g' r r' : ℕ} (h : Reach w F g r G) (hg : g ≤ g') (hr : r ≤ r') : Reach w F g' r' G := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hg
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hr
  exact h.add a b

/-! ### Qubits that hold the values of Boolean functions -/

/-- The matrix that takes `|x⟩` to the basis state `|g(x)⟩` -/
def basis {X : Type*} (g : X → Bits ι) : Matrix (Bits ι) X ℂ := .of fun v x => if v = g x then 1 else 0

lemma mul_basis {X δ : Type*} (g : X → Bits ι) (A : Matrix δ (Bits ι) ℂ) (v : δ) (x : X) :
    (A * basis g) v x = A v (g x) := by
  simp [Matrix.mul_apply, basis]

lemma pad_eq_basis : pad ι κ = basis fun x => Sum.elim x 0 := rfl

/-- The operations that we control with the values of Boolean functions: the reflection `A X A†` on a qubit,
where `X` is the NOT gate and `A` is unitary, and a phase -/
inductive Ctrl (ι : Type*)
  | refl (A : unitaryGroup (Fin 2) ℂ) (t : ι)
  | phase (φ : ℝ)

/-- The operation `u` if the value of `f` is `1`, and the identity otherwise -/
def Ctrl.matrix (f : Bits ι → Fin 2) : Ctrl ι → Matrix (Bits ι) (Bits ι) ℂ
  | refl A t => .of fun x y => if ∀ q ≠ t, x q = y q then ∑ b, A.1 (x t) (b + f y) * star (A.1 (y t) b) else 0
  | phase φ => diagonal fun x => if f x = 1 then Complex.exp (φ * Complex.I) else 1

lemma agree_iff {x y : Bits ι} {t : ι} : (∀ q ≠ t, x q = y q) ↔ x = Function.update y t (x t) :=
  ⟨fun h => funext fun q => by
    by_cases hq : q = t
    · subst hq; rw [Function.update_self]
    · rw [Function.update_of_ne hq, h q hq], fun h q hq => by rw [h, Function.update_of_ne hq]⟩

lemma single_mul_apply {δ : Type*} (U : unitaryGroup (Fin 2) ℂ) (t : ι) (M : Matrix (Bits ι) δ ℂ) (x : Bits ι) (y : δ) :
    ((Gate.single U t).matrix * M) x y = ∑ b, U.1 (x t) b * M (Function.update x t b) y := by
  rw [Matrix.mul_apply, ← Fintype.sum_of_injective (fun b => Function.update x t b) (Function.update_injective x t)]
  · intro z hz
    rw [Gate.matrix, of_apply, ite_eq_right, zero_mul]
    exact fun h => hz ⟨z t, (agree_iff.1 fun q hq => (h q hq).symm).symm⟩
  · intro b
    rw [Gate.matrix, of_apply, ite_eq_left fun q hq => (Function.update_of_ne hq _ _).symm, Function.update_self]

/-- A reflection that is controlled by the product of two qubits takes three gates. -/
lemma exact_refl (A : unitaryGroup (Fin 2) ℂ) {c d t : ι} (hc : c ≠ t) (hd : d ≠ t) :
    Exact m ((Ctrl.refl A t).matrix fun x => x c * x d) 0 3 0 := by
  have key (g : Gate ι) (hg : ∀ x y, g.matrix x y = if x = Function.update y t (y t + y c * y d) then 1 else 0) :
      Exact m ((Ctrl.refl A t).matrix fun x => x c * x d) 0 3 0 := by
    have h := ((Exact.gate (m := m) (.single (star A) t)).mul (.gate g)).mul (.gate (.single A t))
    have hf (x : Bits ι) (b : Fin 2) : Function.update x t b c * Function.update x t b d = x c * x d := by
      rw [Function.update_of_ne hc, Function.update_of_ne hd]
    have hg' (M : Matrix (Bits ι) (Bits ι) ℂ) (x y : Bits ι) :
        (g.matrix * M) x y = M (Function.update x t (x t + x c * x d)) y := by
      rw [Matrix.mul_apply, Finset.sum_eq_single (Function.update x t (x t + x c * x d))]
      · rw [hg, ite_eq_left ((eq_update_comm (fun x => x c * x d) hf).2 rfl), one_mul]
      · intro z _ hz
        rw [hg, ite_eq_right fun h => hz ((eq_update_comm (fun x => x c * x d) hf).1 h), zero_mul]
      · simp
    convert h using 1
    · ext x y
      simp only [single_mul_apply, hg']
      simp only [Gate.matrix, of_apply, Ctrl.matrix, Function.update_self, Function.update_idem, hf]
      have h1 (b : Fin 2) : (∀ q ≠ t, Function.update x t b q = y q) ↔ ∀ q ≠ t, x q = y q :=
        forall₂_congr fun q hq => by rw [Function.update_of_ne hq]
      simp only [h1]
      split_ifs with h2
      · rw [h2 c hc, h2 d hd, ← Equiv.sum_comp (Equiv.addRight (y c * y d))]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Equiv.coe_addRight, add_add_self]
        rfl
      · simp
    · norm_num
  by_cases hcd : c = d
  · subst hcd
    refine key (.cnot c t hc) fun x y => ?_
    rw [Gate.matrix, of_apply, show y c * y c = y c by generalize y c = b; revert b; decide]
  · exact key (.toffoli c d t hcd hc hd) fun x y => rfl

/-- A phase that is controlled by a qubit is a single-qubit gate. -/
lemma exact_phase (φ : ℝ) (c : ι) : Exact m ((Ctrl.phase φ).matrix fun x => x c) 0 1 0 := by
  let U : Matrix (Fin 2) (Fin 2) ℂ := diagonal fun b => if b = 1 then Complex.exp (φ * Complex.I) else 1
  have hU : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    congr 1; ext b
    fin_cases b <;> simp [← Complex.exp_conj, ← Complex.exp_add]
  convert Exact.gate (m := m) (.single ⟨U, hU⟩ c) using 1
  ext x y
  simp only [Ctrl.matrix, Gate.matrix, of_apply, diagonal_apply, U]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    by_cases h1 : ∀ q ≠ c, x q = y q
    · have h2 : x c ≠ y c := fun h2 => h (funext fun q => by by_cases hq : q = c; exacts [hq ▸ h2, h1 q hq])
      simp [h2]
    · simp [h1]

/-! ### Circuits that compute Boolean functions -/

lemma refl_not_mul_basis {X : Type*} (g : X → Bits ι) (f : Bits ι → Fin 2) (t : ι) :
    (Ctrl.refl 1 t).matrix f * basis g = basis fun x => Function.update (g x) t (g x t + f (g x)) := by
  ext v x
  have h (a b : Fin 2) : ∑ i, (1 : unitaryGroup (Fin 2) ℂ).1 a (i + b) * star ((1 : unitaryGroup (Fin 2) ℂ).1 (g x t) i) =
      if a = g x t + b then 1 else 0 := by
    simp [Matrix.one_apply]
  rw [mul_basis, basis, of_apply, Ctrl.matrix, of_apply, h, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => (agree_iff.1 h1).trans (by rw [h2]), fun h1 => ?_⟩ rfl rfl
  rw [h1]
  exact ⟨fun q hq => Function.update_of_ne hq _ _, Function.update_self _ _ _⟩

lemma eq_iff_of_embedding (e : κ ↪ ι) {v u : Bits ι} : v = u ↔ (∀ q, (∀ a, e a ≠ q) → v q = u q) ∧ v ∘ e = u ∘ e :=
  ⟨fun h => h ▸ ⟨fun _ _ => rfl, rfl⟩, fun ⟨h1, h2⟩ => funext fun q => by
    by_cases h : ∃ a, e a = q
    · obtain ⟨a, rfl⟩ := h; exact congrFun h2 a
    · exact h1 q (not_exists.1 h)⟩

lemma onQubits_mul_basis {κ' : Type*} [Fintype κ'] [DecidableEq κ'] {U : Matrix (Bits (ι ⊕ κ)) (Bits (ι ⊕ κ)) ℂ}
    {y : Bits ι → Bits κ} (e : ι ↪ ι') (d : κ ↪ κ') (h : U * pad ι κ = basis fun x => Sum.elim x (y x)) :
    onQubits (e.sumMap d) U * pad ι' κ' = basis fun x => Sum.elim x (load d (y (x ∘ e))) := by
  ext v x
  have h1 : (Sum.elim x 0 ∘ e.sumMap d : Bits (ι ⊕ κ)) = Sum.elim (x ∘ e) 0 := by ext (a | a) <;> rfl
  have h2 : (Sum.elim x (load d (y (x ∘ e))) ∘ e.sumMap d : Bits (ι ⊕ κ)) = Sum.elim (x ∘ e) (y (x ∘ e)) := by
    ext (a | a)
    · rfl
    · exact congrArg _ (d.injective.extend_apply _ _ a)
  rw [mul_pad, onQubits, of_apply, h1, ← mul_pad U, h, basis, basis, of_apply, of_apply, ← ite_and]
  refine if_congr ?_ rfl rfl
  rw [eq_iff_of_embedding (e.sumMap d), h2]
  refine and_congr_left fun _ => forall₂_congr fun q hq => ?_
  rcases q with q | a
  · rfl
  · rw [Sum.elim_inr, Sum.elim_inr, load, Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hq (.inr b) (congrArg Sum.inr hb)]

variable (m) in
/-- There is a circuit that takes `|x⟩|0…0⟩` to `|x⟩|y(x)⟩`, and each function in `F` is the value of one of the qubits
in this state. The circuit has at most `g` gates and `w` further qubits, and `y` consists of at most `r` bits. -/
def Avail (F : Set (Bits ι → Fin 2)) (g : ℝ) (r w : ℕ) : Prop :=
  ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (K : Matrix (Bits (ι ⊕ κ)) (Bits (ι ⊕ κ)) ℂ) (y : Bits ι → Bits κ),
    Fintype.card κ ≤ r ∧ Exact m K 0 g w ∧ K * pad ι κ = basis (fun x => Sum.elim x (y x)) ∧
    ∀ f ∈ F, ∃ q, ∀ x, f x = (Sum.elim x (y x) : Bits (ι ⊕ κ)) q

/-- An operation on other qubits -/
def Ctrl.map (e : ι → ι') : Ctrl ι → Ctrl ι'
  | refl A t => refl A (e t)
  | phase φ => phase φ

/-- The operation `u` does not change the qubits in the register `b`. -/
def Ctrl.Avoids (b : κ ↪ ι) : Ctrl ι → Prop
  | refl _ t => ∀ a, b a ≠ t
  | phase _ => True

lemma ctrl_mul_basis (b : κ ↪ ι) (y : Bits κ → Bits τ) (f : Bits κ → Fin 2) (f' : Bits (ι ⊕ τ) → Fin 2)
    (hf : ∀ x : Bits ι, f' (Sum.elim x (y (x ∘ b))) = f (x ∘ b)) (u : Ctrl ι) (hu : u.Avoids b) :
    (u.map .inl).matrix f' * basis (fun x : Bits ι => (Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ))) =
      basis (fun x : Bits ι => (Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ))) * u.matrix fun x => f (x ∘ b) := by
  ext v x
  have h (M : Matrix (Bits ι) (Bits ι) ℂ) : (basis (fun x : Bits ι => (Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ))) * M) v x =
      if v ∘ .inr = y (v ∘ .inl ∘ b) then M (v ∘ .inl) x else 0 := by
    have h1 (z : Bits ι) : v = Sum.elim z (y (z ∘ b)) ↔ z = v ∘ .inl ∧ v ∘ .inr = y (v ∘ .inl ∘ b) := by
      constructor
      · intro h; rw [h]; exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, h⟩; ext (q | q); exacts [rfl, congrArg _ (congrFun h q)]
    simp only [Matrix.mul_apply, basis, of_apply, h1, ite_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  rw [h, mul_basis]
  cases u with
  | refl A t =>
    simp only [Ctrl.matrix, Ctrl.map, of_apply, hf, ← ite_and]
    refine if_congr ⟨fun h1 => ?_, fun ⟨h1, h2⟩ => ?_⟩ rfl rfl
    · have h2 : v ∘ .inl ∘ b = x ∘ b := funext fun a => h1 _ (Sum.inl_injective.ne (hu a))
      exact ⟨h2 ▸ funext fun a => h1 _ Sum.inr_ne_inl, fun q hq => h1 _ (Sum.inl_injective.ne hq)⟩
    · rintro (q | a) hq
      · exact h2 q fun h3 => hq (congrArg _ h3)
      · rw [show v (.inr a) = (v ∘ .inr) a from rfl, h1, show v ∘ .inl ∘ b = x ∘ b from funext fun a => h2 _ (hu a)]; rfl
  | phase φ =>
    simp only [Ctrl.matrix, Ctrl.map, diagonal_apply, ← ite_and]
    by_cases h1 : v = Sum.elim x (y (x ∘ b))
    · subst h1
      have h2 : (Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ)) ∘ .inr = y ((Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ)) ∘ .inl ∘ b) ∧
        (Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ)) ∘ .inl = x := And.intro rfl rfl
      rw [ite_eq_left rfl, ite_eq_left h2, hf]; rfl
    · rw [ite_eq_right h1, ite_eq_right]
      rintro ⟨h2, h3⟩
      refine h1 (funext ?_)
      rintro (q | a)
      · exact congrFun h3 q
      · rw [← h3]; exact congrFun h2 a

/-- An operation that is controlled by a function -/
abbrev Ctrl.pull (b : κ ↪ ι) (p : (Bits κ → Fin 2) × Ctrl ι) : Matrix (Bits ι) (Bits ι) ℂ :=
  p.2.matrix fun x => p.1 (x ∘ b)

namespace Avail

variable {F G : Set (Bits κ → Fin 2)} {g : ℝ} {r w k : ℕ}

/-- **Layers.** We compute some functions of the qubits in the register `b`, apply operations on other qubits that are
controlled by the values, and reverse the computation. -/
lemma layer (h : Avail m F g r w) (b : κ ↪ ι) (l : List ((Bits κ → Fin 2) × Ctrl ι))
    (hl : ∀ p ∈ l, p.1 ∈ F ∧ p.2.Avoids b) :
    Exact m (l.map (Ctrl.pull b)).reverse.prod 0 (2 * g + 3 * l.length) (r + w) := by
  obtain ⟨τ, _, _, K, y, hr, hK, h1, h2⟩ := h
  set Γ : Matrix (Bits (ι ⊕ τ)) (Bits ι) ℂ := basis fun x => Sum.elim x (y (x ∘ b))
  set K' := onQubits (b.sumMap (.refl τ)) K
  have h3 : Exact m K' 0 g w := hK.embed _ le_rfl le_rfl
  have h4 : K' * pad ι τ = Γ := by
    refine (onQubits_mul_basis b (.refl τ) h1).trans (congrArg basis (funext fun x => ?_))
    congr 1
    exact funext fun a => (Function.Embedding.refl τ).injective.extend_apply _ _ a
  have h5 (l : List ((Bits κ → Fin 2) × Ctrl ι)) (hl : ∀ p ∈ l, p.1 ∈ F ∧ p.2.Avoids b) :
      ∃ M : Matrix (Bits (ι ⊕ τ)) (Bits (ι ⊕ τ)) ℂ, Exact m M 0 (3 * l.length) 0 ∧ M * Γ = Γ * (l.map (Ctrl.pull b)).reverse.prod := by
    induction l with
    | nil => exact ⟨1, by simpa using Exact.one, by simp⟩
    | cons p l ih =>
      obtain ⟨M, h6, h7⟩ := ih fun q hq => hl q (List.mem_cons_of_mem _ hq)
      obtain ⟨hp, hu⟩ := hl p List.mem_cons_self
      obtain ⟨q, hq⟩ := h2 _ hp
      obtain ⟨M', h8, h9⟩ : ∃ M' : Matrix (Bits (ι ⊕ τ)) (Bits (ι ⊕ τ)) ℂ, Exact m M' 0 3 0 ∧ M' * Γ = Γ * Ctrl.pull b p := by
        have h10 (x : Bits ι) : (Sum.elim x (y (x ∘ b)) : Bits (ι ⊕ τ)) (b.sumMap (.refl τ) q) = p.1 (x ∘ b) := by
          rw [hq]; cases q <;> rfl
        obtain ⟨f, u⟩ := p
        cases u with
        | refl A t =>
          have h11 : b.sumMap (.refl τ) q ≠ .inl t := by
            rcases q with q | q
            · exact Sum.inl_injective.ne (hu q)
            · exact Sum.inr_ne_inl
          refine ⟨_, exact_refl A h11 h11, ctrl_mul_basis b y f _ (fun x => ?_) (.refl A t) hu⟩
          rw [h10]; exact (show ∀ c : Fin 2, c * c = c by decide) _
        | phase φ =>
          exact ⟨_, (exact_phase φ (b.sumMap (.refl τ) q)).mono (by norm_num) le_rfl, ctrl_mul_basis b y f _ h10 (.phase φ) hu⟩
      refine ⟨M * M', (h8.mul h6).mono (by rw [List.length_cons]; push_cast; linarith) le_rfl, ?_⟩
      rw [Matrix.mul_assoc, h9, ← Matrix.mul_assoc, h7, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
        Matrix.mul_assoc]
  obtain ⟨M, h6, h7⟩ := h5 l hl
  refine Exact.flatten hr (((h3.mul (h6.mono le_rfl (Nat.zero_le w))).mul h3.inv).mono (by linarith) le_rfl) ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, h4, h7, ← Matrix.mul_assoc, ← h4, ← Matrix.mul_assoc, h3.unitary, Matrix.one_mul]

/-- The qubits themselves and the constants -/
lemma base : Avail m ({f | ∃ q : κ, f = fun x => x q} ∪ {fun _ => 0, fun _ => 1}) 1 2 0 := by
  let X : unitaryGroup (Fin 2) ℂ := ⟨!![0, 1; 1, 0], by
    rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Matrix.star_apply]⟩
  refine ⟨Fin 2, inferInstance, inferInstance, _, fun _ => ![0, 1], by simp, .gate (.single X (.inr 1)), ?_, ?_⟩
  · ext v x
    rw [mul_pad, basis, of_apply, Gate.matrix, of_apply]
    by_cases h : v = Sum.elim x ![0, 1]
    · subst h
      rw [ite_eq_left, ite_eq_left rfl]
      · rfl
      · rintro (q | q) hq
        · rfl
        · fin_cases q
          · rfl
          · exact absurd rfl hq
    · rw [ite_eq_right h]
      split_ifs with h1
      · have h2 : v (.inr 1) ≠ 1 := fun h2 => h (funext (by
          rintro (q | q)
          · exact h1 _ (by simp)
          · fin_cases q
            · exact h1 (.inr 0) (by simp)
            · exact h2))
        have h3 : v (.inr 1) = 0 := by generalize v (.inr 1) = c at h2; revert c; decide
        rw [h3]; rfl
      · rfl
  · rintro f (⟨q, rfl⟩ | rfl | rfl)
    · exact ⟨.inl q, fun _ => rfl⟩
    · exact ⟨.inr 0, fun _ => rfl⟩
    · exact ⟨.inr 1, fun _ => rfl⟩

lemma step {u v z : Bits κ → Fin 2} (h : Avail m F g r w) (hu : u ∈ F) (hv : v ∈ F) (hz : z ∈ F) :
    Avail m (insert (fun x => u x + v x * z x) F) (g + 6) (r + 1) w := by
  obtain ⟨τ, _, _, K, y, hr, hK, h1, h2⟩ := h
  obtain ⟨a, ha⟩ := h2 u hu
  obtain ⟨b, hb⟩ := h2 v hv
  obtain ⟨c, hc⟩ := h2 z hz
  let e : κ ⊕ τ ↪ κ ⊕ (τ ⊕ Unit) := (Function.Embedding.refl κ).sumMap .inl
  let t : κ ⊕ (τ ⊕ Unit) := .inr (.inr ())
  have he (q) : e q ≠ t := by rcases q with q | q <;> simp [e, t]
  let y₀ : Bits κ → Bits (τ ⊕ Unit) := fun x => Sum.elim (y x) 0
  have h3 : onQubits e K * pad κ (τ ⊕ Unit) = basis fun x => Sum.elim x (y₀ x) := by
    refine (onQubits_mul_basis (.refl κ) .inl h1).trans (congrArg basis (funext fun x => ?_))
    congr 1
    ext (q | q)
    · exact congrArg _ (Function.Embedding.inl.injective.extend_apply _ _ q)
    · exact congrArg _ (Function.extend_apply' _ _ _ (by simp))
  have h4 (x : Bits κ) (q) : (Sum.elim x (y₀ x) : Bits (κ ⊕ (τ ⊕ Unit))) (e q) = (Sum.elim x (y x) : Bits (κ ⊕ τ)) q := by
    cases q <;> rfl
  refine ⟨τ ⊕ Unit, inferInstance, inferInstance, _, fun x => Sum.elim (y x) fun _ => u x + v x * z x, by simpa using hr,
    (((hK.embed e le_rfl le_rfl).mul ((exact_refl 1 (he a) (he a)).mono le_rfl (Nat.zero_le _))).mul
      ((exact_refl 1 (he b) (he c)).mono le_rfl (Nat.zero_le _))).mono (by linarith) le_rfl, ?_, ?_⟩
  · rw [Matrix.mul_assoc, Matrix.mul_assoc, h3, refl_not_mul_basis, refl_not_mul_basis]
    refine congrArg basis (funext fun x => ?_)
    simp only [Function.update_self, Function.update_idem, Function.update_of_ne (he _), h4, ← ha, ← hb, ← hc]
    ext (q | q | q)
    · rfl
    · rfl
    · rw [show (Sum.inr (Sum.inr q) : κ ⊕ (τ ⊕ Unit)) = t from rfl, Function.update_self,
        (show ∀ c : Fin 2, c * c = c by decide) (u x)]
      exact congrArg _ (congrArg (· + _) (zero_add _))
  · rintro f (rfl | hf)
    · exact ⟨t, fun x => rfl⟩
    · obtain ⟨q, hq⟩ := h2 f hf
      refine ⟨e q, fun x => (hq x).trans ?_⟩
      cases q <;> rfl

/-- The values of a chain of functions, without the reversed computation -/
lemma chain : ∀ {l : List (Bits κ → Fin 2)} {F : Set (Bits κ → Fin 2)} {g : ℝ} {r : ℕ}, Avail m F g r w → Chain F l →
    Avail m (F ∪ {f | f ∈ l}) (g + 6 * l.length) (r + l.length) w
  | [], _, _, _, h, _ => by simpa using h
  | f :: l, F, g, r, h, ⟨⟨u, hu, v, hv, z, hz, hf⟩, h'⟩ => by
    have h1 := (hf ▸ h.step hu hv hz).chain h'
    convert h1 using 1
    · ext f'; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_ofPred_eq, List.mem_cons]; tauto
    · rw [List.length_cons]; push_cast; ring
    · rw [List.length_cons]; ring

lemma mono {g' : ℝ} {r' w' : ℕ} (h : Avail m F g r w) (hG : G ⊆ F) (hg : g ≤ g') (hr : r ≤ r') (hw : w ≤ w') :
    Avail m G g' r' w' :=
  let ⟨τ, h1, h2, K, y, h3, h4, h5, h6⟩ := h
  ⟨τ, h1, h2, K, y, h3.trans hr, h4.mono hg hw, h5, fun f hf => h6 f (hG hf)⟩

lemma wires : Avail m {f | ∃ q : κ, f = fun x => x q} 0 0 0 := by
  refine ⟨Empty, inferInstance, inferInstance, 1, fun _ => 0, by simp, .one, by rw [Matrix.one_mul]; rfl, ?_⟩
  rintro f ⟨q, rfl⟩
  exact ⟨.inl q, fun _ => rfl⟩

lemma prod_not_mul_basis {s : ℕ} (c : Fin s → Bits κ → Fin 2) : ∀ {js : List (Fin s)} (_ : js.Nodup) (u : Bits κ → Bits (Fin s)),
    ((js.map fun j => (c j, Ctrl.refl 1 (Sum.inr j))).map (Ctrl.pull (.inl : κ ↪ κ ⊕ Fin s))).reverse.prod *
      basis (fun v => Sum.elim v (u v)) = basis fun v => Sum.elim v fun j => if j ∈ js then u v j + c j v else u v j
  | [], _, u => by simp
  | j :: js, h, u => by
    have h1 := List.nodup_cons.1 h
    have h2 (v : Bits κ) : (Sum.elim v (u v) : Bits (κ ⊕ Fin s)) ∘ .inl = v := rfl
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_assoc, Ctrl.pull,
      refl_not_mul_basis, Sum.elim_inr, Sum.update_elim_inr]
    have h3 := prod_not_mul_basis c h1.2 fun v => Function.update (u v) j (u v j + c j v)
    refine h3.trans (congrArg basis (funext fun v => congrArg _ (funext fun i => ?_)))
    by_cases hi : i = j
    · subst hi; simp [h1.1]
    · simp [hi]

/-- **Stages.** We compute some functions, keep some of the values, and reverse the computation. -/
lemma stage (h : Avail m F g r w) (hG : Comp F k G) (l : List (Bits κ → Fin 2)) (hl : ∀ f ∈ l, f ∈ F ∪ G) :
    Avail m (F ∪ {f | f ∈ l}) (g + 12 * k + 3 * l.length) (r + l.length) (max w k) := by
  obtain ⟨τ, _, _, K, y, hr, hK, h1, h2⟩ := h
  obtain ⟨l₀, h3, h4, h5⟩ := hG
  let G' : Bits κ → Bits (κ ⊕ τ) := fun x => Sum.elim x (y x)
  have h6 : ∀ f ∈ F, ∃ f' ∈ {f | ∃ q : κ ⊕ τ, f = fun x => x q}, f' ∘ G' = f := fun f hf =>
    let ⟨q, hq⟩ := h2 f hf; ⟨_, ⟨q, rfl⟩, funext fun x => (hq x).symm⟩
  obtain ⟨l₁, h7, h8, h9⟩ := h3.lift G' h6
  have h10 (j : Fin l.length) : ∃ f' ∈ {f | ∃ q : κ ⊕ τ, f = fun x => x q} ∪ {f | f ∈ l₁}, f' ∘ G' = l[j] := by
    rcases hl _ (List.getElem_mem j.2) with h | h
    · obtain ⟨f', h11, h12⟩ := h6 _ h; exact ⟨f', .inl h11, h12⟩
    · rcases h5 h with h | h
      · obtain ⟨f', h11, h12⟩ := h6 _ h; exact ⟨f', .inl h11, h12⟩
      · obtain ⟨f', h11, h12⟩ := h9 _ h; exact ⟨f', .inr h11, h12⟩
  choose c hc1 hc2 using h10
  have h11 := (wires.chain (m := m) h7).layer (.inl : κ ⊕ τ ↪ (κ ⊕ τ) ⊕ Fin l.length)
    ((List.finRange l.length).map fun j => (c j, Ctrl.refl 1 (Sum.inr j))) (by
      simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun j => ⟨hc1 j, fun a => Sum.inl_ne_inr⟩)
  have h12 := prod_not_mul_basis c (List.nodup_finRange l.length) 0
  set L := (((List.finRange l.length).map fun j => (c j, Ctrl.refl 1 (Sum.inr j))).map
    (Ctrl.pull (.inl : κ ⊕ τ ↪ (κ ⊕ τ) ⊕ Fin l.length))).reverse.prod
  let E := Equiv.sumAssoc κ τ (Fin l.length)
  have h13 : onQubits ((Function.Embedding.refl κ).sumMap .inl) K * pad κ (τ ⊕ Fin l.length) =
      basis fun x => Sum.elim x (Sum.elim (y x) 0) := by
    refine (onQubits_mul_basis (.refl κ) .inl h1).trans (congrArg basis (funext fun x => ?_))
    congr 1
    ext (q | q)
    · exact congrArg _ (Function.Embedding.inl.injective.extend_apply _ _ q)
    · exact congrArg _ (Function.extend_apply' _ _ _ (by simp))
  refine ⟨τ ⊕ Fin l.length, inferInstance, inferInstance, onQubits E.toEmbedding L *
    onQubits ((Function.Embedding.refl κ).sumMap .inl) K, fun x => Sum.elim (y x) fun j => l[j] x, by simpa using hr, ?_, ?_, ?_⟩
  · refine ((hK.embed _ le_rfl (le_max_left w k)).mul (h11.embed E.toEmbedding le_rfl (?_ : _ ≤ max w k))).mono ?_ le_rfl
    · rw [h8]; exact (by omega : 0 + l₀.length + 0 ≤ k).trans (le_max_right w k)
    · rw [h8, List.length_map, List.length_finRange]
      have : (l₀.length : ℝ) ≤ k := by exact_mod_cast h4
      linarith
  · rw [Matrix.mul_assoc]
    refine (congrArg (onQubits E.toEmbedding L * ·) h13).trans ?_
    ext v x
    have h14 : (Sum.elim x (Sum.elim (y x) 0) ∘ E.toEmbedding : Bits ((κ ⊕ τ) ⊕ Fin l.length)) = Sum.elim (G' x) 0 := by
      ext ((q | q) | q) <;> rfl
    have h15 := congrFun (congrFun h12 (v ∘ E.toEmbedding)) (G' x)
    rw [mul_basis] at h15
    rw [mul_basis, onQubits, of_apply, ite_eq_left, h14]
    · refine h15.trans ?_
      rw [basis, basis, of_apply, of_apply]
      refine if_congr ?_ rfl rfl
      have h16 : (Sum.elim x (Sum.elim (y x) fun j => l[j] x) : Bits (κ ⊕ (τ ⊕ Fin l.length))) ∘ E =
          Sum.elim (G' x) fun j => if j ∈ List.finRange l.length then (0 : Bits (κ ⊕ τ) → Bits (Fin l.length)) (G' x) j + c j (G' x)
            else (0 : Bits (κ ⊕ τ) → Bits (Fin l.length)) (G' x) j := by
        ext ((q | q) | q)
        · rfl
        · rfl
        · simp only [List.mem_finRange, ite_true]
          exact congrArg Fin.val ((congrFun (hc2 q) x).symm.trans (zero_add _).symm)
      rw [← h16]
      exact ⟨fun h => funext fun q => by simpa using congrFun h (E.symm q), fun h => by rw [h]; rfl⟩
    · intro q hq; exact absurd (E.apply_symm_apply q) (hq _)
  · rintro f (hf | hf)
    · obtain ⟨q, hq⟩ := h2 f hf
      exact ⟨(Function.Embedding.refl κ).sumMap .inl q, fun x => (hq x).trans (by cases q <;> rfl)⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      exact ⟨.inr (.inr ⟨j, hj⟩), fun x => rfl⟩

lemma reach {g' r' : ℕ} {F' : Set (Bits κ → Fin 2)} (h : Avail m F g r w) (h' : Reach w F g' r' F') :
    Avail m F' (g + g') (r + r') w := by
  induction h' with
  | refl => exact h.mono subset_rfl (by simp) (by omega) le_rfl
  | stage l _ h1 h2 h3 ih =>
    refine (ih.stage h1 l h3).mono subset_rfl (by push_cast; linarith) (by omega) (max_le le_rfl h2)

end Avail

end Jacobi
