import Jacobi.Boolean

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {ι κ τ Γ Γ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  [Fintype Γ] [DecidableEq Γ] [Fintype Γ'] [DecidableEq Γ'] {m : ℕ}

/-! ### Operations that do not change the coins -/

/-- The matrix that applies `M c` if the coins `Γ` are in the state `c` -/
def blocks (M : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) : Matrix (Bits (ι ⊕ Γ)) (Bits (ι ⊕ Γ)) ℂ :=
  .of fun x y => if x ∘ .inr = y ∘ .inr then M (y ∘ .inr) (x ∘ .inl) (y ∘ .inl) else 0

lemma sum_bits {M : Type*} [AddCommMonoid M] (f : Bits (ι ⊕ Γ) → M) : ∑ x, f x = ∑ c : Bits Γ, ∑ y : Bits ι, f (Sum.elim y c) := by
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι Γ (Fin 2)) _ _ fun x => by
    congr 1; ext (q | q) <;> rfl

lemma blocks_mul (M M' : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) : blocks M * blocks M' = blocks fun c => M c * M' c := by
  ext x y
  simp only [Matrix.mul_apply, blocks, of_apply, sum_bits, Sum.elim_comp_inr, Sum.elim_comp_inl]
  rw [Finset.sum_eq_single (y ∘ .inr)]
  · split_ifs with h <;> simp [h]
  · intro c _ hc; simp [hc]
  · simp

lemma blocks_one : blocks (fun _ => 1 : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) = 1 := by
  ext x y
  simp only [blocks, of_apply, Matrix.one_apply, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ?_, fun h => by rw [h]; exact ⟨rfl, rfl⟩⟩ rfl rfl
  ext (q | q) : 1
  exacts [congrFun h2 q, congrFun h1 q]

lemma blocks_list : ∀ l : List (Bits Γ → Matrix (Bits ι) (Bits ι) ℂ), (l.map blocks).prod = blocks fun c => (l.map (· c)).prod
  | [] => by simp [blocks_one]
  | M :: l => by simp only [List.map_cons, List.prod_cons, blocks_list l, blocks_mul]

lemma onQubits_inl_eq (K : Matrix (Bits ι) (Bits ι) ℂ) : onQubits (.inl : ι ↪ ι ⊕ Γ) K = blocks fun _ => K := by
  ext x y
  simp only [onQubits, blocks, of_apply]
  refine if_congr ⟨fun h => funext fun q => h (.inr q) (by simp), fun h q hq => ?_⟩ rfl rfl
  rcases q with q | q
  exacts [absurd rfl (hq q), congrFun h q]

/-- The register `b` together with the coins -/
abbrev withCoins (b : κ ↪ ι) : κ ⊕ Γ ↪ ι ⊕ Γ := b.sumMap (.refl Γ)

lemma pull_blocks (b : κ ↪ ι) (f : Bits (κ ⊕ Γ) → Fin 2) (u : Ctrl ι) :
    Ctrl.pull (withCoins b) (f, u.map .inl) = blocks fun c => Ctrl.pull b (fun y => f (Sum.elim y c), u) := by
  ext x y
  have h1 : (y ∘ withCoins b : Bits (κ ⊕ Γ)) = Sum.elim ((y ∘ .inl) ∘ b) (y ∘ .inr) := by ext (q | q) <;> rfl
  cases u with
  | refl A t =>
    simp only [Ctrl.pull, Ctrl.map, Ctrl.matrix, blocks, of_apply, h1, ← ite_and]
    refine if_congr ⟨fun h => ⟨funext fun q => h _ (by simp), fun q hq => h _ (by simpa using hq)⟩, fun ⟨h, h'⟩ => ?_⟩ rfl rfl
    rintro (q | q) hq
    exacts [h' q (by simpa using hq), congrFun h q]
  | phase φ =>
    simp only [Ctrl.pull, Ctrl.map, Ctrl.matrix, blocks, of_apply, diagonal_apply, ← ite_and]
    have h2 (x y : Bits (ι ⊕ Γ)) : x = y ↔ x ∘ .inr = y ∘ .inr ∧ x ∘ .inl = y ∘ .inl :=
      ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun ⟨h, h'⟩ => by ext (q | q) : 1; exacts [congrFun h' q, congrFun h q]⟩
    by_cases h3 : x = y
    · subst h3; simp only [h1, and_self, ite_true]
    · rw [ite_eq_right h3, ite_eq_right fun h => h3 ((h2 x y).2 h)]

/-- A layer of controlled operations if the coins are in the state `c` -/
def layer (b : κ ↪ ι) (l : List ((Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι)) (c : Bits Γ) : Matrix (Bits ι) (Bits ι) ℂ :=
  (l.map fun p => Ctrl.pull b (fun y => p.1 (Sum.elim y c), p.2)).reverse.prod

lemma Avail.blocks {F : Set (Bits (κ ⊕ Γ) → Fin 2)} {g : ℝ} {r w : ℕ} (h : Avail m F g r w) (b : κ ↪ ι) (l : List ((Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι))
    (hl : ∀ p ∈ l, p.1 ∈ F ∧ p.2.Avoids b) : Exact m (Jacobi.blocks (Jacobi.layer b l)) 0 (2 * g + 3 * l.length) (r + w) := by
  have h1 := h.layer (withCoins b) (l.map fun p => (p.1, p.2.map .inl)) (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    refine fun p hp => ⟨(hl p hp).1, ?_⟩
    have h2 := (hl p hp).2
    generalize p.2 = u at h2 ⊢
    cases u with
    | refl A t => rintro (a | a); exacts [Sum.inl_injective.ne (h2 a), Sum.inr_ne_inl]
    | phase φ => trivial)
  rw [List.length_map, List.map_map] at h1
  convert h1 using 1
  rw [show (Ctrl.pull (withCoins b) ∘ fun p : (Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι => (p.1, p.2.map .inl)) =
    Jacobi.blocks ∘ fun p c => Ctrl.pull b (fun y => p.1 (Sum.elim y c), p.2) from funext fun p => pull_blocks b p.1 p.2, ← List.map_map,
    ← List.map_reverse, blocks_list]
  congr 1; funext c
  rw [Jacobi.layer, ← List.map_reverse, ← List.map_reverse, List.map_map]; rfl

/-! ### Products of operations on different qubits -/

/-- The product of operations on different qubits `d t`, where the operation on `d t` can depend on the other qubits -/
lemma prod_targets (d : τ ↪ ι) (U : τ → Matrix (Bits ι) (Bits ι) ℂ) (G : Bits ι → τ → Matrix (Fin 2) (Fin 2) ℂ)
    (hG : ∀ y t b, G (Function.update y (d t) b) = G y)
    (hU : ∀ t x y, U t x y = if ∀ q ≠ d t, x q = y q then G y t (x (d t)) (y (d t)) else 0) :
    ∀ {l : List τ}, l.Nodup → ∀ x y, (l.map U).reverse.prod x y =
      if ∀ q, (∀ t ∈ l, d t ≠ q) → x q = y q then (l.map fun t => G y t (x (d t)) (y (d t))).prod else 0
  | [], _, x, y => by
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply, List.not_mem_nil, false_imp_iff, implies_true, true_imp_iff, funext_iff]
  | t :: l, h, x, y => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    have h3 (z : Bits ι) : (∀ q ≠ d t, z q = y q) ↔ z = Function.update y (d t) (z (d t)) := by
      rw [funext_iff]
      refine forall_congr' fun q => ?_
      by_cases hq : q = d t
      · subst hq; simp
      · simp [hq]
    rw [Finset.sum_eq_single (Function.update y (d t) (x (d t)))]
    · rw [prod_targets d U G hG hU h2, hU, ite_eq_left (fun q hq => Function.update_of_ne hq _ _), hG, Function.update_self, List.map_cons, List.prod_cons,
        ite_mul, zero_mul, mul_comm]
      refine if_congr ⟨fun h4 q hq => ?_, fun h4 q hq => ?_⟩ ?_ rfl
      · rw [h4 q fun t' ht' => hq t' (List.mem_cons_of_mem _ ht'), Function.update_of_ne (hq t List.mem_cons_self).symm]
      · by_cases hq' : q = d t
        · subst hq'; rw [Function.update_self]
        · rw [Function.update_of_ne hq']
          exact h4 q fun t' ht' => by
            rcases List.mem_cons.1 ht' with rfl | h5
            exacts [fun h6 => hq' h6.symm, hq t' h5]
      · congr 1
        refine congrArg List.prod (List.map_congr_left fun t' ht' => ?_)
        rw [Function.update_of_ne fun h5 => h1 (by rwa [← d.injective h5])]
    · intro z _ hz
      rw [hU, prod_targets d U G hG hU h2]
      split_ifs with h4 h5
      · exact absurd ((h3 z).1 h5 ▸ by rw [← h4 (d t) fun t' ht' h6 => h1 (d.injective h6 ▸ ht')]) hz
      all_goals simp
    · simp

/-! ### Independent random coins -/

/-- The probability of the state `c` of independent coins, where the coin `t` shows `1` with probability `q t` -/
def weight (q : Γ → ℝ) (c : Bits Γ) : ℝ := ∏ t, if c t = 1 then q t else 1 - q t

lemma weight_nonneg {q : Γ → ℝ} (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) (c : Bits Γ) : 0 ≤ weight q c :=
  Finset.prod_nonneg fun t _ => by split_ifs; exacts [(hq t).1, sub_nonneg.2 (hq t).2]

/-- One gate for each coin prepares the superposition of all states of the coins. -/
lemma exists_prep {q : Γ → ℝ} (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) : ∃ P : Matrix (Bits (ι ⊕ Γ)) (Bits (ι ⊕ Γ)) ℂ,
    Exact m P 0 (Fintype.card Γ) 0 ∧ ∀ x y, (P * pad ι Γ) x y = if x ∘ .inl = y then ((√(weight q (x ∘ .inr)) : ℝ) : ℂ) else 0 := by
  have h1 (t : Γ) : (√(1 - q t) : ℂ) * √(1 - q t) + √(q t) * √(q t) = 1 := by
    exact_mod_cast (by rw [Real.mul_self_sqrt (hq t).1, Real.mul_self_sqrt (sub_nonneg.2 (hq t).2)]; ring :
      √(1 - q t) * √(1 - q t) + √(q t) * √(q t) = 1)
  let U (t : Γ) : unitaryGroup (Fin 2) ℂ := ⟨!![(√(1 - q t) : ℂ), -√(q t); √(q t), √(1 - q t)], by
    rw [mem_unitaryGroup_iff]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.star_apply, Complex.conj_ofReal, mul_comm (√(q t) : ℂ) √(1 - q t), h1]
    linear_combination h1 t⟩
  let G (t : Γ) : Gate (ι ⊕ Γ) := .single (U t) (.inr t)
  have h2 (l : List Γ) : Exact m (l.map fun t => (G t).matrix).reverse.prod 0 l.length 0 := by
    induction l with
    | nil => simpa using Exact.one
    | cons t l ih =>
      rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
      exact ((Exact.gate (G t)).mul ih).mono (by push_cast [List.length_cons]; linarith) le_rfl
  refine ⟨_, by simpa using h2 Finset.univ.toList, fun x y => ?_⟩
  rw [mul_pad, prod_targets (.inr : Γ ↪ ι ⊕ Γ) (fun t => (G t).matrix) (fun _ t => (U t).1) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (Finset.nodup_toList _)]
  refine if_congr ⟨fun h => funext fun q => h (.inl q) (by simp), ?_⟩ ?_ rfl
  · rintro rfl (q | t) h
    exacts [rfl, absurd rfl (h t (by simp))]
  · rw [Finset.prod_map_toList, weight, Real.sqrt_prod _ fun t _ => by split_ifs; exacts [(hq t).1, sub_nonneg.2 (hq t).2], Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun t _ => ?_
    change (U t).1 (x (.inr t)) 0 = ((√(if x (.inr t) = 1 then q t else 1 - q t) : ℝ) : ℂ)
    generalize x (.inr t) = a
    fin_cases a <;> simp [U]

/-- The mean value over all states of the coins -/
lemma average (q : Γ → ℝ) (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) {Q : Matrix (Bits (ι ⊕ Γ)) (Bits ι) ℂ}
    (hQ : ∀ x y, Q x y = if x ∘ .inl = y then ((√(weight q (x ∘ .inr)) : ℝ) : ℂ) else 0) (M : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) :
    Qᴴ * blocks M * Q = ∑ c, (weight q c : ℂ) • M c := by
  have h1 (A : Matrix (Bits ι) (Bits (ι ⊕ Γ)) ℂ) (x y : Bits ι) : (A * Q) x y = ∑ c, A x (Sum.elim y c) * √(weight q c) := by
    simp only [Matrix.mul_apply, sum_bits, hQ, Sum.elim_comp_inl, Sum.elim_comp_inr, mul_ite, mul_zero]
    exact Finset.sum_congr rfl fun c _ => (Fintype.sum_eq_single y fun z hz => ite_eq_right hz).trans (ite_eq_left rfl)
  ext x y
  rw [h1, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h2 : (Qᴴ * blocks M) x (Sum.elim y c) = √(weight q c) * M c x y := by
    simp only [Matrix.mul_apply, sum_bits, conjTranspose_apply, hQ, blocks, of_apply, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [Finset.sum_eq_single c, Finset.sum_eq_single x]
    · simp [Complex.conj_ofReal]
    · intro z _ hz; simp [hz]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  rw [h2, Matrix.smul_apply, smul_eq_mul, mul_right_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt (weight_nonneg hq c)]

end Jacobi
