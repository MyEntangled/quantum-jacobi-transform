import Jacobi.Cossin

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype Γ] [DecidableEq Γ] {n : ℕ}

/-! ### Operations that act only if the coins give `g = 1` -/

/-- The operations of the list, each controlled in addition by `g` of the coins -/
def gated (g : Bits Γ → Fin 2) (l : List ((Bits κ → Fin 2) × Ctrl ι)) : List ((Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι) :=
  l.map fun p => (fun z => g (z ∘ .inr) * p.1 (z ∘ .inl), p.2)

lemma Ctrl.matrix_zero (u : Ctrl ι) : u.matrix (fun _ => 0) = 1 := by
  cases u with
  | refl A t =>
    ext x y
    rw [Matrix.one_apply]
    change (if ∀ q ≠ t, x q = y q then cond A 0 (x t) (y t) else 0) = _
    rw [cond_zero]
    by_cases h : ∀ q ≠ t, x q = y q
    · rw [ite_eq_left h]
      exact if_congr ⟨fun h' => funext fun q => if hq : q = t then hq ▸ h' else h q hq, fun h' => h' ▸ rfl⟩ rfl rfl
    · rw [ite_eq_right h, ite_eq_right fun (h' : x = y) => h fun q _ => h' ▸ rfl]
  | phase φ => ext x y; simp [Ctrl.matrix, diagonal_apply, Matrix.one_apply]

lemma layer_gated (b : κ ↪ ι) (g : Bits Γ → Fin 2) (l : List ((Bits κ → Fin 2) × Ctrl ι)) (c : Bits Γ) :
    layer b (gated g l) c = if g c = 1 then (l.map (Ctrl.pull b)).reverse.prod else 1 := by
  rw [layer, gated, List.map_map]
  rcases two (g c) with h | h
  · rw [ite_eq_right (by rw [h]; decide), List.map_congr_left (g := fun _ => 1) fun p _ => by
      simp only [Function.comp_apply, Ctrl.pull, Sum.elim_comp_inr, h, zero_mul]; exact Ctrl.matrix_zero _]
    simp
  · rw [ite_eq_left h]
    congr 2
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, Ctrl.pull, Sum.elim_comp_inr, Sum.elim_comp_inl, h, one_mul]


/-- The control functions of a gated list: one step for `1 + c β`, and one step for each operation -/
lemma comp_gated {F : Set (Bits (κ ⊕ Γ) → Fin 2)} (hF : HasConst F) {β : Γ} (hβ : (fun z => z (.inr β)) ∈ F)
    (l : List ((Bits κ → Fin 2) × Ctrl ι)) (hl : ∀ p ∈ l, (fun z => p.1 (z ∘ .inl)) ∈ F) :
    Comp F (1 + l.length) {f | ∃ p ∈ gated (fun c => 1 + c β) l, f = p.1} := by
  classical
  set u : Bits (κ ⊕ Γ) → Fin 2 := fun z => 1 + 1 * z (.inr β)
  have h1 : Comp F 1 {u} := Comp.step hF.2 hF.2 hβ
  have h2 : Comp (F ∪ {u}) (l.toFinset.card * 1) (⋃ p ∈ l.toFinset, {fun z => 0 + u z * p.1 (z ∘ .inl)}) :=
    Comp.biUnion _ _ fun p hp => Comp.step (.inl hF.1) (.inr rfl) (.inl (hl p (List.mem_toFinset.1 hp)))
  refine (h1.trans h2).mono subset_rfl (by have := List.toFinset_card_le l; omega) ?_
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  refine .inr (Set.mem_biUnion (List.mem_toFinset.2 hq) (funext fun z => ?_))
  simp [u]

/-- The operations of `blocks` on a part of the qubits -/
lemma blocks_onQubits {ι' Γ' : Type*} [Fintype ι'] [DecidableEq ι'] [Fintype Γ'] [DecidableEq Γ'] (M : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) :
    blocks (fun c : Bits (Γ ⊕ Γ') => onQubits (.inl : ι ↪ ι ⊕ ι') (M (c ∘ .inl))) =
      onQubits (Function.Embedding.sumMap .inl .inl) (blocks M) := by
  ext x y
  simp only [blocks, onQubits, of_apply]
  have e1 (z : Bits ((ι ⊕ ι') ⊕ (Γ ⊕ Γ'))) : (z ∘ ⇑(Function.Embedding.sumMap Function.Embedding.inl Function.Embedding.inl)) ∘ Sum.inr =
      (z ∘ Sum.inr) ∘ Sum.inl := rfl
  have e2 (z : Bits ((ι ⊕ ι') ⊕ (Γ ⊕ Γ'))) : (z ∘ ⇑(Function.Embedding.sumMap Function.Embedding.inl Function.Embedding.inl)) ∘ Sum.inl =
      (z ∘ Sum.inl) ∘ Sum.inl := rfl
  simp only [e1, e2, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun q hq => ?_, congrArg (· ∘ Sum.inl) h1⟩, fun ⟨h1, h2⟩ => ⟨funext fun q => ?_, fun q hq => ?_⟩⟩ rfl rfl
  · rcases q with (q | q) | (q | q)
    · exact absurd rfl (hq (.inl q))
    · exact h2 (.inr q) (by simp)
    · exact absurd rfl (hq (.inr q))
    · exact congrFun h1 (.inr q)
  · rcases q with q | q
    · exact congrFun h2 q
    · exact h1 (.inr (.inr q)) (by simp)
  · rcases q with q | q
    · exact absurd rfl (hq q)
    · exact h1 (.inl (.inr q)) (by simp)


lemma blocks_onQubits' (e : κ ↪ ι) (M : Bits Γ → Matrix (Bits κ) (Bits κ) ℂ) :
    blocks (fun c => onQubits e (M c)) = onQubits (withCoins e) (blocks M) := by
  ext x y
  simp only [blocks, onQubits, of_apply, ← ite_and]
  have e1 (z : Bits (ι ⊕ Γ)) : (z ∘ ⇑(withCoins e : κ ⊕ Γ ↪ ι ⊕ Γ)) ∘ Sum.inr = z ∘ Sum.inr := rfl
  have e2 (z : Bits (ι ⊕ Γ)) : (z ∘ ⇑(withCoins e : κ ⊕ Γ ↪ ι ⊕ Γ)) ∘ Sum.inl = (z ∘ Sum.inl) ∘ e := rfl
  simp only [e1, e2]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨fun q hq => ?_, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, fun q hq => h1 (.inl q) (by simpa using hq)⟩⟩ rfl rfl
  rcases q with q | q
  · exact h2 q fun a ha => hq (.inl a) (by simp [ha])
  · exact absurd rfl (hq (.inr q))

/-! ### The cosine-sine circuit in one branch only -/

section Mid

variable (n) (A : unitaryGroup (Fin 2) ℂ) (g : Bits Γ → Fin 2)

/-- `preM` if `g = 1`, and the identity otherwise -/
def preG (c : Bits Γ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ :=
  layer topE (gated g (preL₂ n)) c * layer Fin.castSuccEmb (gated g (preL₁ A)) c

/-- The factors after the Fourier transform: `sdM`, `xhM`, `negM`, `phM`, where `xhM` and `phM` act only if `g = 1` -/
def postG (c : Bits Γ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ :=
  sdM n * layer Fin.castSuccEmb (gated g (xhL A)) c * negM n * layer (.refl _) (gated g (phL n)) c

variable {n A}

lemma postG_mul (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)) (c : Bits Γ) :
    postG n A g c * fourier (n + 1) * preG n A g c = if g c = 1 then cosSin n else sdM n * negM n * fourier (n + 1) := by
  simp only [postG, preG, layer_gated]
  rcases two (g c) with h | h
  · simp [h]
  · simp only [h, ite_true, ← cosSin_eq, preM_eq hA, phM_eq, xhM_eq hA, Matrix.mul_assoc]

variable {β : Γ}

@[simp] lemma length_gated (g : Bits Γ → Fin 2) (l : List ((Bits κ → Fin 2) × Ctrl ι)) : (gated g l).length = l.length :=
  List.length_map _

lemma gated_avoids {κ' : Type*} {b : κ' ↪ ι} {l : List ((Bits κ → Fin 2) × Ctrl ι)} (h : ∀ p ∈ l, p.2.Avoids b) (g : Bits Γ → Fin 2) :
    ∀ p ∈ gated g l, p.2.Avoids b := by
  intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h q hq

lemma exact_preG : Exact (n + 1) (blocks (preG n A fun c => 1 + c β)) 0 (43 + 15 * n) (4 + n) := by
  have h1 := (Avail.of_comp (m := n + 1) (comp_gated (wires_const (Fin n ⊕ Γ)) (wire (Sum.inr β : Fin n ⊕ Γ)) (preL₁ A)
    (by simp [preL₁, wires_const (Fin n ⊕ Γ) |>.2]))).blocks Fin.castSuccEmb (gated (fun c => 1 + c β) (preL₁ A))
      fun p hp => ⟨⟨p, hp, rfl⟩, gated_avoids (by simp [preL₁, Ctrl.Avoids, (Fin.castSucc_lt_last _).ne]) _ p hp⟩
  have h2 := (Avail.of_comp (m := n + 1) (comp_gated (wires_const (Unit ⊕ Γ)) (wire (Sum.inr β : Unit ⊕ Γ)) (preL₂ n)
    (by simp only [preL₂, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
        exact fun t => wire (Sum.inl () : Unit ⊕ Γ)))).blocks topE (gated (fun c => 1 + c β) (preL₂ n))
      fun p hp => ⟨⟨p, hp, rfl⟩, gated_avoids (by simp only [preL₂, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]; exact fun t _ => (Fin.castSucc_lt_last t).ne') _ p hp⟩
  simp only [gated, preL₁, preL₂, List.length_map, List.length_finRange, List.length_singleton] at h1 h2
  have h3 := ((h1.mono le_rfl (by omega : 2 + (1 + 1) + 0 ≤ 4 + n)).mul (h2.mono le_rfl (by omega))).mono (g' := 43 + 15 * n) ?_ le_rfl
  · rwa [blocks_mul] at h3
  · push_cast; linarith

lemma exact_postG : Exact (n + 1) (blocks (postG n A fun c => 1 + c β)) 0 (78 + 159 * n) (5 + 5 * n) := by
  have h0 := comp_nz (κ := Fin n ⊕ Γ) fun t => .inl t
  have hx : ∀ p ∈ xhL A, (fun z => p.1 (z ∘ Sum.inl)) ∈ wires (Fin n ⊕ Γ) ∪ {fun y => por (fun t => y (Sum.inl t)) n} := by
    simp only [xhL, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> exact .inr rfl
  have hx' : ∀ p ∈ xhL A, p.2.Avoids (Fin.castSuccEmb : Fin n ↪ Fin (n + 1)) := by
    simp only [xhL, List.mem_cons, List.not_mem_nil, or_false]
    rintro p (rfl | rfl) <;> exact fun a => (Fin.castSucc_lt_last a).ne
  have h1 := (Avail.of_comp (m := n + 1) ((h0.trans (comp_gated ((wires_const (Fin n ⊕ Γ)).mono Set.subset_union_left)
    (.inl (wire (Sum.inr β : Fin n ⊕ Γ))) (xhL A) hx)).mono subset_rfl le_rfl Set.subset_union_right)).blocks Fin.castSuccEmb
    (gated (fun c => 1 + c β) (xhL A)) fun p hp => ⟨⟨p, hp, rfl⟩, gated_avoids hx' _ p hp⟩
  have h2 := (Avail.of_comp (m := n + 1) (comp_gated (wires_const (Fin (n + 1) ⊕ Γ)) (wire (Sum.inr β : Fin (n + 1) ⊕ Γ)) (phL n)
    (by simp only [phL, List.map_map, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
        exact fun t => wire (Sum.inl t : Fin (n + 1) ⊕ Γ)))).blocks (.refl _) (gated (fun c => 1 + c β) (phL n))
      fun p hp => ⟨⟨p, hp, rfl⟩, gated_avoids (by
        simp only [phL, List.map_map, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
        exact fun t => trivial) _ p hp⟩
  have h3 : Exact (n + 1) (blocks fun _ : Bits Γ => sdM n) 0 1 0 := by
    rw [← onQubits_inl_eq]; exact exact_sdM.embed _ le_rfl le_rfl
  have h4 : Exact (n + 1) (blocks fun _ : Bits Γ => negM n) 0 (4 + 108 * n) (n + (2 + 4 * n)) := by
    rw [← onQubits_inl_eq]; exact exact_negM.embed _ le_rfl le_rfl
  have l1 : (xhL A (n := n)).length = 2 := rfl
  have l2 : (phL n).length = n + 1 := by simp [phL]
  rw [length_gated, l1] at h1
  rw [length_gated, l2] at h2
  have h2' := h2.mono le_rfl (by omega : 2 + (1 + (n + 1)) + 0 ≤ 5 + 5 * n)
  have h4' := h4.mono le_rfl (by omega : n + (2 + 4 * n) ≤ 5 + 5 * n)
  have h1' := h1.mono le_rfl (by omega : 2 + (n * 3 + (1 + 2)) + 0 ≤ 5 + 5 * n)
  have h3' := h3.mono le_rfl (Nat.zero_le (5 + 5 * n))
  have h5 := ((h2'.mul h4').mul h1').mul h3'
  have e : blocks (postG n A fun c => 1 + c β) = blocks (fun _ => sdM n) * (blocks (layer Fin.castSuccEmb (gated (fun c => 1 + c β) (xhL A))) *
      (blocks (fun _ => negM n) * blocks (layer (.refl _) (gated (fun c => 1 + c β) (phL n))))) := by
    rw [blocks_mul, blocks_mul, blocks_mul]; congr 1; funext c; simp only [postG, Matrix.mul_assoc]
  rw [e]
  refine h5.mono ?_ le_rfl
  push_cast; linarith

end Mid

/-! ### The step of Theorem 1 without phases -/

lemma Ctrl.matrix_phase_zero (f : Bits ι → Fin 2) : (Ctrl.phase 0 : Ctrl ι).matrix f = 1 := by
  ext x y; simp [Ctrl.matrix, diagonal_apply, Matrix.one_apply]

lemma layer_eq_one (b : κ ↪ ι) {l : List ((Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι)} (c : Bits Γ)
    (h : ∀ p ∈ l, (∀ y, p.1 (Sum.elim y c) = 0) ∨ p.2 = .phase 0) : layer b l c = 1 := by
  rw [layer]
  have : ∀ p ∈ l, (fun p => Ctrl.pull b (fun y => p.1 (Sum.elim y c), p.2)) p = 1 := fun p hp => by
    rcases h p hp with h' | h'
    · simp only [Ctrl.pull, h']; exact Ctrl.matrix_zero _
    · simp only [Ctrl.pull, h']; exact Ctrl.matrix_phase_zero _
  rw [List.map_congr_left this]; simp

lemma mem_refls {τ : Type*} [Fintype τ] {A : unitaryGroup (Fin 2) ℂ} {d : τ ↪ ι} {f : τ → Bits (κ ⊕ Γ) → Fin 2} {p} (h : p ∈ refls A d f) :
    ∃ t, p = (f t, .refl A (d t)) := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h; exact ⟨t, rfl⟩

section Wave

variable {m W : ℕ}

/-- The step of Theorem 1 with all phases `0` and no pairs of qubits -/
def step0 (A : unitaryGroup (Fin 2) ℂ) (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)
    (c : Bits (Coins m W ∅)) : Matrix (Bits (Fin (m + 2) ⊕ Fin (m + 1))) (Bits (Fin (m + 2) ⊕ Fin (m + 1))) ℂ :=
  oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ fun _ => 0) (l₅ (fun _ => 0) (fun _ _ => 0) 0 (digitCtrl W ζ δ)) c

/-- In the branch `0` with the reflection coin `0`, the step is the Fourier transform. -/
lemma step0_wave (A : unitaryGroup (Fin 2) ℂ) (ζ δ) {c : Bits (Coins m W ∅)} (hb : Coins.branch c = 0) (hr : Coins.refl c = 0) :
    step0 A ζ δ c = onQubits .inl (fourier (m + 2)) := by
  have e (y : Bits (Fin (m + 2))) : (Sum.elim y c : Bits (Fin (m + 2) ⊕ Coins m W ∅)) ∘ Sum.inr = c := rfl
  have e' (y : Bits (Fin (m + 1))) : (Sum.elim y c : Bits (Fin (m + 1) ⊕ Coins m W ∅)) ∘ Sum.inr = c := rfl
  have e'' (y : Bits ((Fin (m + 2) ⊕ Fin (m + 1)))) : (Sum.elim y c : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W ∅)) ∘ Sum.inr = c := rfl
  rw [step0, oneStep, layer_eq_one _ c, layer_eq_one _ c, layer_eq_one _ c, layer_eq_one _ c, layer_eq_one _ c, layer_eq_one _ c]
  · simp only [Matrix.one_mul, Matrix.mul_one]
  · intro p hp; obtain ⟨t, rfl⟩ := mem_refls hp; left; intro y; simp only [f₁, e, hb, zero_mul]
  · intro p hp; obtain ⟨t, rfl⟩ := mem_refls hp; left; intro y
    simp only [f₂, e', hb, hr, zero_mul, mul_zero, add_zero]
    induction t using Fin.lastCases with
    | last => exact Fin.snoc_last (α := fun _ => Fin 2) _ _
    | cast t => exact Fin.snoc_castSucc (α := fun _ => Fin 2) _ _ _
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [l₃, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨t, rfl⟩ | ⟨q, -⟩
    · right; rfl
    · exact absurd q.2 (Finset.notMem_empty _)
  · intro p hp; obtain ⟨t, rfl⟩ := mem_refls hp; left; intro y; simp only [f₄, e', hb, zero_mul]
  · intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
    simp only [l₅, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with (((⟨t, rfl⟩ | ⟨q, -⟩) | ⟨q, -⟩) | ⟨q, -⟩) | rfl | rfl
    · right; rfl
    · exact absurd q.2 (Finset.notMem_empty _)
    · exact absurd q.2 (Finset.notMem_empty _)
    · exact absurd q.2 (Finset.notMem_empty _)
    · right; rfl
    · left; intro y; simp only [e'', hb, zero_mul]
  · intro p hp; obtain ⟨t, rfl⟩ := mem_refls hp; left; intro y; simp only [f₆, e, hb, zero_mul]

/-- The step of Theorem 6 on the registers of Theorem 1: the cosine-sine circuit in branch `0`, and the step of Theorem 1 in branch `1` -/
def mid1 (A : unitaryGroup (Fin 2) ℂ) (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)
    (c : Bits (Coins m W ∅)) : Matrix (Bits (Fin (m + 2) ⊕ Fin (m + 1))) (Bits (Fin (m + 2) ⊕ Fin (m + 1))) ℂ :=
  onQubits .inl (postG (m + 1) A (fun c => 1 + c (.inl ())) c) * step0 A ζ δ c * onQubits .inl (preG (m + 1) A (fun c => 1 + c (.inl ())) c)

variable {A : unitaryGroup (Fin 2) ℂ}

lemma mid1_wave (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)) (ζ δ) {c : Bits (Coins m W ∅)}
    (hb : Coins.branch c = 0) (hr : Coins.refl c = 0) : mid1 A ζ δ c = onQubits .inl (cosSin (m + 1)) := by
  have h : (1 + c (.inl ()) : Fin 2) = 1 := by change 1 + Coins.branch c = 1; rw [hb]; rfl
  have h2 := postG_mul (n := m + 1) (fun c : Bits (Coins m W ∅) => 1 + c (.inl ())) hA c
  rw [ite_eq_left h] at h2
  rw [mid1, step0_wave A ζ δ hb hr, ← onQubits_mul, ← onQubits_mul]
  exact congrArg _ h2

lemma sdM_negM_apply (k : Bits (Fin n)) (u : Bits (Fin (n + 1))) : (sdM n * negM n) (mk 0 k) u = if u = mk 0 k then 1 else 0 := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (mk 0 k)]
  · simp [sdM, negM, negMap, lo_mk]
  · intro w _ hw; simp [sdM, Ne.symm hw]
  · simp

lemma mid1_ends (ζ δ) {c : Bits (Coins m W ∅)} (hb : Coins.branch c = 1) (k j : Bits (Fin (m + 1))) :
    mid1 A ζ δ c (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) = step0 A ζ δ c (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) := by
  have h : (1 + c (.inl ()) : Fin 2) ≠ 1 := by change 1 + Coins.branch c ≠ 1; rw [hb]; decide
  rw [mid1, postG, preG, layer_gated, layer_gated, layer_gated, layer_gated, ite_eq_right h, ite_eq_right h, ite_eq_right h,
    ite_eq_right h, Matrix.mul_one, Matrix.mul_one, Matrix.mul_one, onQubits_one, Matrix.mul_one, Matrix.mul_apply]
  rw [Finset.sum_eq_single (Sum.elim (snoc k) 0)]
  · rw [onQubits, of_apply, ite_eq_left fun q hq => rfl]
    change (sdM (m + 1) * negM (m + 1)) (mk 0 k) (mk 0 k) * _ = _
    rw [sdM_negM_apply, ite_eq_left rfl, one_mul]
  · intro w _ hw
    rw [onQubits, of_apply]
    split_ifs with h1
    · change (sdM (m + 1) * negM (m + 1)) (mk 0 k) (w ∘ Sum.inl) * _ = _
      rw [sdM_negM_apply, ite_eq_right, zero_mul]
      intro h2; refine hw (funext fun q => ?_)
      rcases q with q | q
      · exact congrFun h2 q
      · exact (h1 (.inr q) (by simp)).symm
    · rw [zero_mul]
  · simp

end Wave

end Jacobi
