import Jacobi.Pick

open Finset

noncomputable section

namespace Jacobi

/-! ### The number of steps for the chains of coins -/

section

variable {X : Type*} {F : Set (X → Fin 2)} {g c s v D B : ℕ → X → Fin 2} {d : X → Fin 2} {n k : ℕ}

lemma comp_up (h : HasConst F) (hg : ∀ i, g i ∈ F) (hc : ∀ i, c i ∈ F) (M : ℕ) : Comp F (M * 4) {f | ∃ i < M, f = fun x => up (g · x) (c · x) i} :=
  .loop (f := fun i x => up (g · x) (c · x) i) M fun j hj G hG hG' => by
    have h' := h.mono hG
    cases j with
    | zero => exact (Comp.var h'.2).mono subset_rfl (by omega) subset_rfl
    | succ j => exact (Comp.var (hG (hg _))).add h' (((Comp.var h'.2).add h' (.var (hG (hg _)))).mul h' ((Comp.var (hG (hc _))).mul h' (.var (hG' j (by omega)))))

lemma comp_dn (h : HasConst F) (hg : ∀ i, g i ∈ F) (hc : ∀ i, c i ∈ F) (n M : ℕ) : Comp F (M * 4) {f | ∃ i < M, f = fun x => dn n (g · x) (c · x) i} :=
  .loop (f := fun i x => dn n (g · x) (c · x) i) M fun j hj G hG hG' => by
    have h' := h.mono hG
    cases j with
    | zero => exact (Comp.var h'.1).mono subset_rfl (by omega) subset_rfl
    | succ j => exact (Comp.var (hG (hg _))).mul h' ((Comp.var h'.2).add h' ((Comp.var (hG (hc _))).mul h' ((Comp.var h'.2).add h' (.var (hG' j (by omega))))))

lemma comp_pick (h : HasConst F) (hD : ∀ i, Comp F k {D i}) (hB : ∀ i, B i ∈ F) (M : ℕ) : Comp F ((M + 1) * (k + 3)) {fun x => pick (D · x) (B · x) M} :=
  (Comp.loop (F := F) (k := k + 3) (f := fun i x => pick (D · x) (B · x) i) (M + 1) fun j hj G hG hG' => by
    have h' := h.mono hG
    cases j with
    | zero => exact (Comp.var h'.1).mono subset_rfl (by omega) subset_rfl
    | succ j =>
      refine (((hD j).mono hG le_rfl subset_rfl).trans (k' := 3) (H := {fun x => pick (D · x) (B · x) (j + 1)}) ?_).mono subset_rfl le_rfl Set.subset_union_right
      have h1 : HasConst (G ∪ {D j}) := h'.mono Set.subset_union_left
      have h2 : D j ∈ G ∪ {D j} := .inr rfl
      have h3 : B j ∈ G ∪ {D j} := .inl (hG (hB j))
      have h4 : (fun x => pick (D · x) (B · x) j) ∈ G ∪ {D j} := .inl (hG' j (by omega))
      exact (Comp.var h2).add h1 ((Comp.var h3).mul h1 ((Comp.var h2).add h1 (.var h4)))).mono
    subset_rfl le_rfl (by rintro _ rfl; exact ⟨M, by omega, rfl⟩)

lemma comp_prod (h : HasConst F) {f : ℕ → X → Fin 2} (hf : ∀ i, Comp F k {f i}) (M : ℕ) : Comp F ((M + 1) * (k + 1)) {fun x => ∏ i ∈ range M, f i x} :=
  (Comp.loop (F := F) (k := k + 1) (f := fun j x => ∏ i ∈ range j, f i x) (M + 1) fun j hj G hG hG' => by
    have h' := h.mono hG
    cases j with
    | zero => simp only [range_zero, prod_empty]; exact (Comp.var h'.2).mono subset_rfl (by omega) subset_rfl
    | succ j =>
      simp only [prod_range_succ]
      exact ((Comp.var (hG' j (by omega))).mul h' ((hf j).mono hG le_rfl subset_rfl)).mono subset_rfl (by omega) subset_rfl).mono
    subset_rfl le_rfl (by rintro _ rfl; exact ⟨M, by omega, rfl⟩)

lemma comp_link (h : HasConst F) {s v : X → ℕ} (hs : ∀ i, (fun x => th (s x) i) ∈ F) (hv : ∀ i, (fun x => th (v x) i) ∈ F) (hc : ∀ i, c i ∈ F) (hd : d ∈ F) (n : ℕ) :
    Comp F ((n + 3) * 20) {fun x => link n (s x) (v x) (c · x) (d x)} := by
  refine (comp_prod h (k := 17) (f := fun i x => (1 + (1 + th (s x) (i + 1) * th (v x) (i + 1)) * (th (s x) (i - 1) + (1 + th (s x) (i - 1)) * th (v x) (i - 1)) * (c i x + (th (s x) i + th (v x) i))) *
    (1 + (th (s x) i + th (v x) i) * (d x + th (v x) i))) (fun i => ?_) (n + 2)).mono subset_rfl (by omega) subset_rfl
  have h1 := Comp.var h.2
  exact ((h1.add h (((h1.add h ((Comp.var (hs _)).mul h (.var (hv _)))).mul h ((Comp.var (hs _)).add h ((h1.add h (.var (hs _))).mul h (.var (hv _))))).mul h
    ((Comp.var (hc i)).add h ((Comp.var (hs i)).add h (.var (hv i)))))).mul h
    (h1.add h (((Comp.var (hs i)).add h (.var (hv i))).mul h ((Comp.var hd).add h (.var (hv i)))))).mono subset_rfl (by omega) subset_rfl

end

/-! ### Functions of some of the qubits -/

section

variable {X Y : Type*} (π : Y → X)

lemma Chain.comp : ∀ {l : List (X → Fin 2)} {F : Set (X → Fin 2)}, Chain F l → Chain ((· ∘ π) '' F) (l.map (· ∘ π))
  | [], _, _ => trivial
  | f :: l, F, ⟨⟨u, hu, v, hv, w, hw, hf⟩, h⟩ => by
    refine ⟨⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, _, ⟨w, hw, rfl⟩, by rw [hf]; rfl⟩, ?_⟩
    have := h.comp; rwa [Set.image_insert_eq] at this

variable {F G : Set (X → Fin 2)} {k g r w : ℕ}

lemma Comp.comp (h : Comp F k G) : Comp ((· ∘ π) '' F) k ((· ∘ π) '' G) := by
  obtain ⟨l, h1, h2, h3⟩ := h
  refine ⟨l.map (· ∘ π), h1.comp π, by simpa using h2, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  rcases h3 hf with h | h
  exacts [.inl ⟨f, h, rfl⟩, .inr (List.mem_map.2 ⟨f, h, rfl⟩)]

lemma Reach.comp (h : Reach w F g r G) : Reach w ((· ∘ π) '' F) g r ((· ∘ π) '' G) := by
  induction h with
  | refl g r => exact .refl g r
  | stage l _ h1 h2 h3 ih =>
    have h4 := ih.stage (l.map (· ∘ π)) (h1.comp π) h2 (by
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, ← Set.image_union]
      exact fun f hf => ⟨f, h3 f hf, rfl⟩)
    rw [List.length_map] at h4
    convert h4 using 1
    rw [Set.image_union]; congr 1; ext f; simp

end

end Jacobi
