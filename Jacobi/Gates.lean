import Jacobi.WaveEntry

open Finset

noncomputable section

namespace Jacobi

/-! ### The number of steps for the controlling functions -/

section

variable {Y : Type*} {F : Set (Y → Fin 2)} {n : ℕ}

/-- The qubits and the constants -/
def wires (κ : Type*) : Set (Bits κ → Fin 2) := {f | ∃ q : κ, f = fun x => x q} ∪ {fun _ => 0, fun _ => 1}

lemma wire {κ : Type*} (q : κ) : (fun x => x q) ∈ wires κ := .inl ⟨q, rfl⟩

lemma wires_const (κ : Type*) : HasConst (wires κ) := ⟨.inr (.inl rfl), .inr (.inr rfl)⟩

lemma bit_label_mem (h : HasConst F) {l : Y → Bits (Fin n)} (hl : ∀ t, (fun y => l y t) ∈ F) (b : ℕ) : bit (fun y => label (l y)) b ∈ F := by
  rcases lt_or_ge b n with hb | hb
  · rw [show bit (fun y => label (l y)) b = fun y => l y ⟨b, hb⟩ from funext fun y => Fin.ext (digit_label (l y) ⟨b, hb⟩).symm]
    exact hl _
  · rw [show bit (fun y => label (l y)) b = fun _ => 0 from funext fun y => by
      rw [bit, Nat.div_eq_of_lt ((label_lt (l y)).trans_le (Nat.pow_le_pow_right two_pos hb))]; rfl]
    exact h.1

/-- The indicators of the numbers up to the size of a label -/
lemma comp_th (h : HasConst F) {l : Y → Bits (Fin n)} (hl : ∀ t, (fun y => l y t) ∈ F) : Comp F (n * 3) {f | ∃ i, f = fun y => th (label (l y)).size i} :=
  comp_ge h (fun y => Nat.size_le.2 (label_lt (l y))) fun b _ => bit_label_mem h hl b

/-- The indicators for the opposite position -/
lemma comp_th_sub (h : HasConst F) {u : Y → ℕ} (hu : ∀ y, u y ≤ n) (hF : ∀ i, (fun y => th (u y) i) ∈ F) :
    Comp F (n + 1) {f | ∃ i, f = fun y => th (n - u y) i} := by
  have h1 : Comp F ((n + 1) * 1) {f | ∃ i < n + 1, f = fun y => 1 + th (u y) (n + 1 - i)} :=
    .family (f := fun i y => 1 + th (u y) (n + 1 - i)) (n + 1) fun i _ => (Comp.var h.2).add h (.var (hF _))
  refine (h1.trans (.of_subset (k := 0) (G := {f | ∃ i, f = fun y => th (n - u y) i}) ?_)).mono subset_rfl (by omega) Set.subset_union_right
  rintro _ ⟨i, rfl⟩
  rcases lt_or_ge i (n + 1) with hi | hi
  · refine .inr ⟨i, hi, funext fun y => ?_⟩
    have := hu y
    unfold th; split_ifs <;> first | rfl | omega
  · rw [show (fun y => th (n - u y) i) = fun _ => 0 from funext fun y => th_of_lt (by omega)]
    exact .inl h.1

lemma comp_go (h : HasConst F) {g c : ℕ → Y → Fin 2} {d : Y → Fin 2} (hg : ∀ i, g i ∈ F) (hc : ∀ i, c i ∈ F) (hd : d ∈ F) (n : ℕ) :
    Comp F ((n + 2) * 12) {f | ∃ i < n + 1, f = fun y => go n (g · y) (c · y) (d y) i} := by
  have h1 := (comp_up h hg hc (n + 2)).union (comp_dn h hg hc n (n + 2))
  set F' := F ∪ ({f | ∃ i < n + 2, f = fun y => up (g · y) (c · y) i} ∪ {f | ∃ i < n + 2, f = fun y => dn n (g · y) (c · y) i})
  have h' : HasConst F' := h.mono Set.subset_union_left
  have h2 : Comp F' ((n + 1) * 4) {f | ∃ i < n + 1, f = fun y => go n (g · y) (c · y) (d y) i} :=
    .family (f := fun i y => go n (g · y) (c · y) (d y) i) (n + 1) fun i hi => by
      have h3 : (fun y => up (g · y) (c · y) i) ∈ F' := .inr (.inl ⟨i, by omega, rfl⟩)
      have h4 : (fun y => dn n (g · y) (c · y) (n + 1 - i)) ∈ F' := .inr (.inr ⟨n + 1 - i, by omega, rfl⟩)
      have h5 : d ∈ F' := .inl hd
      exact ((((Comp.var h'.2).add h' (.var h5)).mul h' (.var h3)).add h' ((Comp.var h5).mul h' (.var h4))).mono subset_rfl (by omega) subset_rfl
  exact (h1.trans h2).mono subset_rfl (by omega) Set.subset_union_right

/-- The functions for the elements of a finite type -/
lemma Comp.range {τ : Type*} [Fintype τ] {k : ℕ} {f : τ → Y → Fin 2} (h : ∀ t, Comp F k {f t}) : Comp F (Fintype.card τ * k) (Set.range f) :=
  (Comp.biUnion univ (fun t => {f t}) fun t _ => h t).mono subset_rfl le_rfl (by rintro _ ⟨t, rfl⟩; simp)

end

section

variable {m W : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))} {κ : Type*}

lemma ext_mem {M : ℕ} {e : Fin M → κ} (i : ℕ) : (fun z : Bits κ => ext (fun t => z (e t)) i) ∈ wires κ := by
  by_cases h : i < M
  · simp only [ext, h, dite_true]; exact wire _
  · simp only [ext, h, dite_false]; exact (wires_const κ).1

lemma branch_mem : (fun z : Bits (κ ⊕ Coins m W S) => Coins.branch (z ∘ .inr)) ∈ wires (κ ⊕ Coins m W S) := wire (κ := κ ⊕ Coins m W S) (.inr (.inl ()))
lemma refl_mem : (fun z : Bits (κ ⊕ Coins m W S) => Coins.refl (z ∘ .inr)) ∈ wires (κ ⊕ Coins m W S) := wire (κ := κ ⊕ Coins m W S) (.inr (.inr (.inl (.inl ()))))
lemma pair_mem (q : S) : (fun z : Bits (κ ⊕ Coins m W S) => Coins.pair (z ∘ .inr) q) ∈ wires (κ ⊕ Coins m W S) := wire (κ := κ ⊕ Coins m W S) (.inr (.inr (.inl (.inr q))))
lemma join_mem (i : ℕ) : (fun z : Bits (κ ⊕ Coins m W S) => Coins.join (z ∘ .inr) i) ∈ wires (κ ⊕ Coins m W S) :=
  ext_mem (κ := κ ⊕ Coins m W S) (e := fun i => .inr (.inr (.inr (.inl (.inl i))))) i
lemma dir_mem : (fun z : Bits (κ ⊕ Coins m W S) => Coins.dir (z ∘ .inr)) ∈ wires (κ ⊕ Coins m W S) := wire (κ := κ ⊕ Coins m W S) (.inr (.inr (.inr (.inl (.inr ())))))
lemma sel_mem (i : ℕ) : (fun z : Bits (κ ⊕ Coins m W S) => Coins.sel (z ∘ .inr) i) ∈ wires (κ ⊕ Coins m W S) :=
  ext_mem (κ := κ ⊕ Coins m W S) (e := fun i => .inr (.inr (.inr (.inr i)))) i

lemma comp_una {n : ℕ} {F : Set (Bits κ → Fin 2)} (h : HasConst F) {l : Bits κ → Bits (Fin (n + 1))} (hl : ∀ t, (fun z => l z t) ∈ F) (t : Fin (n + 1)) :
    Comp F 1 {fun z => una (l z) t} := by
  refine (Comp.var (hl t)).add h (.var (?_ : (fun z => if t = Fin.last n then 0 else l z (Fin.last n)) ∈ F))
  split_ifs; exacts [h.1, hl _]

lemma comp_f₁ : Comp (wires (Fin (m + 2) ⊕ Coins m W S)) ((m + 1) * 2) (Set.range f₁) := by
  have h := wires_const (Fin (m + 2) ⊕ Coins m W S)
  have := Comp.range (f := f₁ (m := m) (W := W) (S := S)) fun t => (Comp.var branch_mem).mul h
    (comp_una h (l := fun z t => z (.inl t.castSucc)) (fun t => wire (κ := Fin (m + 2) ⊕ Coins m W S) (.inl t.castSucc)) t)
  rwa [Fintype.card_fin] at this

lemma comp_f₂ : Comp (wires (Fin (m + 1) ⊕ Coins m W S)) ((m + 2) * 5) (Set.range f₂) := by
  have h := wires_const (Fin (m + 1) ⊕ Coins m W S)
  have := Comp.range (k := 5) (f := f₂ (m := m) (W := W) (S := S)) fun t => by
    have h1 : Comp (wires (Fin (m + 1) ⊕ Coins m W S)) 2 {fun z => Fin.snoc (α := fun _ => Fin 2) (fun t => Coins.branch (z ∘ .inr) * una (z ∘ .inl) t) 0 t} := by
      refine Fin.lastCases ?_ (fun t => ?_) t
      · simp only [Fin.snoc_last]; exact (Comp.var h.1).mono subset_rfl (by omega) subset_rfl
      · simp only [Fin.snoc_castSucc]
        exact (Comp.var branch_mem).mul h (comp_una h (l := fun z => z ∘ .inl) (fun t => wire (κ := Fin (m + 1) ⊕ Coins m W S) (.inl t)) t)
    exact h1.add h (((Comp.var h.2).add h (.var branch_mem)).mul h (.var refl_mem))
  rwa [Fintype.card_fin] at this

/-- The functions for the layers with the coins that connect positions -/
lemma comp_ctrl {κ' : Type*} {F : Set (Bits (κ' ⊕ Coins m W S) → Fin 2)} (h : HasConst F) (hF : wires (κ' ⊕ Coins m W S) ⊆ F) {n : ℕ}
    {g : ℕ → Bits (κ' ⊕ Coins m W S) → Fin 2} {d : Bits (κ' ⊕ Coins m W S) → Fin 2} (hg : ∀ i, g i ∈ F) (hd : d ∈ F) (e : Fin n → ℕ) (he : ∀ t, e t < m + 2) :
    Comp F ((m + 3) * 12 + (n + 1) * 2) (Set.range fun (t : Fin (n + 1)) (z : Bits (κ' ⊕ Coins m W S)) => Coins.branch (z ∘ .inr) *
      Fin.snoc (α := fun _ => Fin 2) (fun t : Fin n => 1 + go (m + 1) (g · z) (Coins.join (z ∘ .inr)) (d z) (e t)) 1 t) := by
  have h1 := comp_go h (c := fun i z => Coins.join (z ∘ .inr) i) hg (fun i => hF (join_mem i)) hd (m + 1)
  refine (h1.trans (k' := (n + 1) * 2) ?_).mono subset_rfl le_rfl Set.subset_union_right
  set F' := F ∪ {f | ∃ i < m + 1 + 1, f = fun z => go (m + 1) (g · z) (Coins.join (z ∘ .inr)) (d z) i}
  have h2 : HasConst F' := h.mono Set.subset_union_left
  have h3 : (fun z : Bits (κ' ⊕ Coins m W S) => Coins.branch (z ∘ .inr)) ∈ F' := .inl (hF branch_mem)
  have := Comp.range (k := 2) (F := F') (f := fun (t : Fin (n + 1)) (z : Bits (κ' ⊕ Coins m W S)) => Coins.branch (z ∘ .inr) *
      Fin.snoc (α := fun _ => Fin 2) (fun t : Fin n => 1 + go (m + 1) (g · z) (Coins.join (z ∘ .inr)) (d z) (e t)) 1 t) fun t => by
    refine (Comp.var h3).mul h2 (k' := 1) ?_
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp only [Fin.snoc_last]; exact (Comp.var h2.2).mono subset_rfl (by omega) subset_rfl
    · simp only [Fin.snoc_castSucc]
      have h4 : (fun z => go (m + 1) (g · z) (Coins.join (z ∘ .inr)) (d z) (e t)) ∈ F' := .inr ⟨e t, by have := he t; omega, rfl⟩
      exact (Comp.var h2.2).add h2 (.var h4)
  rwa [Fintype.card_fin] at this

lemma comp_f₄ : Comp (wires (Fin (m + 1) ⊕ Coins m W S)) ((m + 3) * 20) (Set.range f₄) := by
  have h := wires_const (Fin (m + 1) ⊕ Coins m W S)
  have h1 := comp_th h (l := fun (z : Bits (Fin (m + 1) ⊕ Coins m W S)) (t : Fin m) => z (.inl t.castSucc)) fun t => wire (κ := Fin (m + 1) ⊕ Coins m W S) (.inl t.castSucc)
  set F₁ := wires (Fin (m + 1) ⊕ Coins m W S) ∪ {f | ∃ i, f = fun z => th (label fun t : Fin m => z (.inl t.castSucc)).size i}
  have h1' : HasConst F₁ := h.mono Set.subset_union_left
  have h2 := comp_th_sub h1' (n := m + 1) (u := fun z => (label fun t : Fin m => z (.inl t.castSucc)).size) (fun z => (Nat.size_le.2 (label_lt _)).trans (Nat.le_succ m))
    fun i => .inr ⟨i, rfl⟩
  set F₂ := F₁ ∪ {f | ∃ i, f = fun z : Bits (Fin (m + 1) ⊕ Coins m W S) => th (m + 1 - (label fun t : Fin m => z (.inl t.castSucc)).size) i}
  have h3 : wires (Fin (m + 1) ⊕ Coins m W S) ⊆ F₂ := Set.subset_union_left.trans Set.subset_union_left
  have h4 := comp_ctrl (h.mono h3) h3 (n := m + 1) (g := fun i z => th (m + 1 - (label fun t : Fin m => z (.inl t.castSucc)).size) i) (d := fun z => Coins.dir (z ∘ .inr))
    (fun i => .inr ⟨i, rfl⟩) (h3 dir_mem) (fun t => t + 1) fun t => by omega
  exact (h1.trans (h2.trans h4)).mono subset_rfl (by omega) (Set.subset_union_right.trans Set.subset_union_right)

lemma comp_f₆ : Comp (wires (Fin (m + 2) ⊕ Coins m W S)) ((m + 3) * 20) (Set.range f₆) := by
  have h := wires_const (Fin (m + 2) ⊕ Coins m W S)
  have h1 := comp_th h (l := fun (z : Bits (Fin (m + 2) ⊕ Coins m W S)) (t : Fin (m + 1)) => z (.inl t.castSucc)) fun t => wire (κ := Fin (m + 2) ⊕ Coins m W S) (.inl t.castSucc)
  set F₁ := wires (Fin (m + 2) ⊕ Coins m W S) ∪ {f | ∃ i, f = fun z => th (label fun t : Fin (m + 1) => z (.inl t.castSucc)).size i}
  have h1' : HasConst F₁ := h.mono Set.subset_union_left
  have h2 : Comp F₁ 1 {fun z => 1 + Coins.dir (z ∘ .inr)} := (Comp.var h1'.2).add h1' (.var (.inl dir_mem))
  set F₂ := F₁ ∪ {fun z => 1 + Coins.dir (z ∘ .inr)}
  have h3 : wires (Fin (m + 2) ⊕ Coins m W S) ⊆ F₂ := Set.subset_union_left.trans Set.subset_union_left
  have h4 := comp_ctrl (h.mono h3) h3 (n := m) (g := fun i z => th (label fun t : Fin (m + 1) => z (.inl t.castSucc)).size i) (d := fun z => 1 + Coins.dir (z ∘ .inr))
    (fun i => .inl (.inr ⟨i, rfl⟩)) (.inr rfl) (fun t => m + 1 - t) fun t => by omega
  exact (h1.trans (h2.trans h4)).mono subset_rfl (by omega) (Set.subset_union_right.trans Set.subset_union_right)

lemma comp_l₃ (φ : Fin (m + 2) → ℝ) : Comp (wires (Fin (m + 2) ⊕ Coins m W S)) S.card {f | ∃ p ∈ l₃ φ, f = p.1} := by
  have h := wires_const (Fin (m + 2) ⊕ Coins m W S)
  have h1 := (Comp.range (f := fun (q : S) (z : Bits (Fin (m + 2) ⊕ Coins m W S)) => Coins.pair (z ∘ .inr) q * z (.inl q.1.2)) fun q =>
    (Comp.var (pair_mem q)).mul h (.var (wire (κ := Fin (m + 2) ⊕ Coins m W S) (.inl q.1.2)))).union (.of_subset (k := 0) (G := wires _) subset_rfl)
  refine h1.mono subset_rfl (by simp) ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [l₃, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at hp
  rcases hp with ⟨t, rfl⟩ | ⟨q, rfl⟩
  · exact .inr (wire (κ := Fin (m + 2) ⊕ Coins m W S) (.inl t))
  · exact .inl ⟨q, rfl⟩

lemma comp_l₅ {F : Set (Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2)} (h : HasConst F) (hF : wires ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) ⊆ F)
    {σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2} (hσ : σ ∈ F) (φ : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) :
    Comp F (8 * (m + 1 + S.card)) {f | ∃ p ∈ l₅ φ ψ Φ σ, f = p.1} := by
  have hb : Comp F 1 {fun z => 1 + Coins.branch (z ∘ .inr)} := (Comp.var h.2).add h (.var (hF branch_mem))
  have hp (q : S) := Comp.var (hF (pair_mem (κ := Fin (m + 2) ⊕ Fin (m + 1)) q))
  have hw (t : Fin (m + 2)) := Comp.var (hF (wire (κ := (Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) (.inl (.inl t))))
  have h1 := (Comp.range fun t : Fin (m + 1) => hb.mul h (hw t.castSucc)).union ((Comp.range fun q : S => hb.mul h ((hp q).mul h (hw q.1.1.castSucc))).union
    ((Comp.range fun q : S => hb.mul h ((Comp.var h.2).add h (hp q))).union ((Comp.range fun q : S => hb.mul h (hp q)).union
      (hb.union ((Comp.var (hF branch_mem)).mul h (.var hσ))))))
  refine h1.mono subset_rfl (by simp only [Fintype.card_fin, Fintype.card_coe]; omega) ?_
  rintro _ ⟨p, hp, rfl⟩
  simp only [l₅, List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((⟨t, rfl⟩ | ⟨q, rfl⟩) | ⟨q, rfl⟩) | ⟨q, rfl⟩) | rfl | rfl
  · exact .inl ⟨t, rfl⟩
  · exact .inr (.inl ⟨q, rfl⟩)
  · exact .inr (.inr (.inl ⟨q, rfl⟩))
  · exact .inr (.inr (.inr (.inl ⟨q, rfl⟩)))
  · exact .inr (.inr (.inr (.inr (.inl rfl))))
  · exact .inr (.inr (.inr (.inr (.inr rfl))))

lemma length_l₃ (φ : Fin (m + 2) → ℝ) : (l₃ (W := W) (S := S) φ).length = m + 2 + S.card := by simp [l₃]

lemma length_l₅ (φ : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) (σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2) :
    (l₅ φ ψ Φ σ).length = m + 3 + 3 * S.card := by simp [l₅]; ring

end

end Jacobi
