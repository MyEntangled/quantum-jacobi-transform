import Jacobi.Gates

open Finset

noncomputable section

namespace Jacobi

/-! ### The digits that the circuit computes -/

namespace Idx

variable {α β γ : ℝ} (C₀ : ℕ)

/-- The indicator of the pairs of labels whose groups fit together -/
def nearDigit (ι : Idx) (x : ι.X) : Fin 2 := ∑ j ∈ range (2 * C₀ + 1), cls ι.p ι.k ι.i C₀ ((ι.m + 1) / ι.p) j x

lemma nearDigit_eq (ι : Idx) (x : ι.X) [Decidable (ι.near C₀ x)] : ι.nearDigit C₀ x = if ι.near C₀ x then 1 else 0 := by
  simp only [nearDigit, cls]
  split_ifs with h <;> rw [near] at h
  · rw [sum_eq_single ((ι.k x).size / ι.p + (ι.i x).size / ι.p + C₀ - (ι.m + 1) / ι.p), ite_eq_left (by omega)]
    · intro j _ hj; rw [ite_eq_right (by omega)]
    · intro hj; exact absurd (mem_range.2 (by omega)) hj
  · exact sum_eq_zero fun j hj => ite_eq_right (by have := mem_range.1 hj; omega)

/-- The digits of an integer that gives the number `value` -/
lemma exists_digits (hα : -1 < α) (hβ : -1 < β) (hγ : 0 < γ) (c : Idx → ℝ) (hc : ∀ ι, |c ι| ≤ 1) : ∃ C : ℕ, ∀ ι : Idx,
    (∀ x, ι.near C₀ x → |value α β γ c ι x| ≤ 1 / 2) → ∃ (ζ : ι.X → ℤ) (G : Set (ι.X → Fin 2)), Small (3 * ι.p) ζ ∧ Has G ζ ∧
      Reach (C * ι.p ^ 2) {f | f ∈ ι.list C₀ C} (C * ι.p ^ 3) (C * ι.p ^ 2) G ∧ ∀ x, ι.near C₀ x → |(ζ x + 1) / 2 ^ (3 * ι.p) - value α β γ c ι x| ≤ 2 / 2 ^ ι.p := by
  obtain ⟨C, hC⟩ := good_value (C₀ := C₀) hα hβ hγ c hc 2
  refine ⟨C, fun ι hι => ?_⟩
  obtain ⟨z, G, h1, h2⟩ := hC ι
  have hp := ι.one_le
  obtain ⟨h3, -, h4⟩ := h2 0 (by change 0 < 2 * ι.p; omega)
  refine ⟨fun x => Jacobi.wrap (3 * ι.p) (z 0 x), G, small_wrap _ _, h3.wrap _, h1, fun x hx => ?_⟩
  have h5 : |value α β γ c ι x - z 0 x / 2 ^ (3 * ι.p)| ≤ 1 / 2 ^ (2 * ι.p) := h4 x hx
  have h6 := hι x hx
  have h7 : (1 : ℝ) / 2 ^ (2 * ι.p) ≤ 1 / 4 := (one_div_two_pow_le (by omega : 2 ≤ 2 * ι.p)).trans (by norm_num)
  have h8 : |(z 0 x : ℝ) / 2 ^ (3 * ι.p)| < 1 := by
    calc _ = |value α β γ c ι x - (value α β γ c ι x - z 0 x / 2 ^ (3 * ι.p))| := by rw [sub_sub_cancel]
      _ ≤ 1 / 2 + 1 / 4 := (abs_sub _ _).trans (add_le_add h6 (h5.trans h7))
      _ < 1 := by norm_num
  have h9 : (0 : ℝ) < 2 ^ (3 * ι.p) := by positivity
  rw [abs_div, abs_of_pos h9, div_lt_one h9, abs_lt] at h8
  have h10 : Jacobi.wrap (3 * ι.p) (z 0 x) = z 0 x := wrap_eq (by exact_mod_cast h8.1.le) (by exact_mod_cast h8.2)
  have h11 : (1 : ℝ) / 2 ^ (3 * ι.p) ≤ 1 / 2 ^ ι.p := one_div_two_pow_le (by omega)
  have h12 : (1 : ℝ) / 2 ^ (2 * ι.p) ≤ 1 / 2 ^ ι.p := one_div_two_pow_le (by omega)
  dsimp only
  rw [h10, show ((z 0 x : ℝ) + 1) / 2 ^ (3 * ι.p) - value α β γ c ι x = -(value α β γ c ι x - z 0 x / 2 ^ (3 * ι.p)) + 1 / 2 ^ (3 * ι.p) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ (3 * ι.p)), show (2 : ℝ) / 2 ^ ι.p = 1 / 2 ^ ι.p + 1 / 2 ^ ι.p by ring]
  exact add_le_add (h5.trans h12) h11

end Idx

variable {m p : ℕ}

/-- The labels in the two registers of the circuit -/
def wireIdx (m p : ℕ) (hp : 1 ≤ p) : Idx where
  m := m
  p := p
  one_le := hp
  X := Bits (Fin (m + 2) ⊕ Fin (m + 1))
  k x := label fun t : Fin (m + 1) => x (.inl t.castSucc)
  i x := label fun t : Fin m => x (.inr t.castSucc)
  e x := x (.inr (Fin.last m))
  k_lt _ := label_lt _
  i_lt _ := label_lt _

lemma Avail.comp {κ : Type*} [Fintype κ] [DecidableEq κ] {M r w k : ℕ} {g : ℝ} {F G : Set (Bits κ → Fin 2)} (h : Avail M F g r w) (h' : Comp F k G) :
    Avail M G (g + 6 * k) (r + k) w := by
  obtain ⟨l, h1, h2, h3⟩ := h'
  have h4 : (l.length : ℝ) ≤ k := by exact_mod_cast h2
  exact (h.chain h1).mono h3 (by linarith) (by omega) le_rfl

lemma Comp.bind {X : Type*} {F G H : Set (X → Fin 2)} {k k' : ℕ} (h : Comp F k G) (h' : ∀ F', F ⊆ F' → G ⊆ F' → Comp F' k' H) : Comp F (k + k') H :=
  (h.trans (h' _ Set.subset_union_left Set.subset_union_right)).mono subset_rfl le_rfl Set.subset_union_right

/-- The functions for the layer with the digits, if the digits and the indicator `δ` are available -/
lemma comp_digits {S : Finset (Fin (m + 1) × Fin (m + 2))} {W : ℕ} {F : Set (Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2)}
    (hF : wires ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) ⊆ F) {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2}
    (hζ : ∀ j, (fun z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) => digit (ζ (z ∘ .inl)) j) ∈ F)
    (hδ : (fun z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) => δ (z ∘ .inl)) ∈ F) (φ : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) :
    Comp F (50 * (m + W + 3) + 8 * S.card) {f | ∃ q ∈ l₅ φ ψ Φ (digitCtrl W ζ δ), f = q.1} := by
  have h := (wires_const ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S)).mono hF
  let s (z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S)) := (label fun t : Fin (m + 1) => z (.inl (.inl t.castSucc))).size
  let u (z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S)) := (label fun t : Fin m => z (.inl (.inr t.castSucc))).size
  have h1 : Comp F ((m + 1) * 3) {f | ∃ i, f = fun z => th (s z) i} := comp_th h fun t => hF (wire _)
  have h2 : Comp F (m * 3) {f | ∃ i, f = fun z => th (u z) i} := comp_th h fun t => hF (wire _)
  refine (h1.bind fun F₁ g₁ e₁ => (h2.mono g₁ le_rfl subset_rfl).bind fun F₂ g₂ e₂ =>
    (comp_th_sub (n := m + 1) (u := u) (h.mono (g₁.trans g₂)) (fun z => (Nat.size_le.2 (label_lt _)).trans (Nat.le_succ m)) fun i => e₂ ⟨i, rfl⟩).bind fun F₃ g₃ e₃ =>
    ?_).mono (k := (m + 1) * 3 + (m * 3 + (m + 1 + 1 + (20 * (m + 4) + (1 + ((W + 2) * 6 + 8 * (m + 1 + S.card))))))) subset_rfl (by omega) subset_rfl
  have g : F ⊆ F₃ := g₁.trans (g₂.trans g₃)
  have h' := h.mono g
  refine ((comp_link h' (n := m + 1) (s := s) (v := fun z => m + 1 - u z) (c := fun i z => Coins.join (z ∘ .inr) i) (d := fun z => Coins.dir (z ∘ .inr))
    (fun i => g₃ (g₂ (e₁ ⟨i, rfl⟩))) (fun i => e₃ ⟨i, rfl⟩) (fun i => g (hF (join_mem i))) (g (hF dir_mem))).mono subset_rfl (by omega) subset_rfl).bind fun F₄ g₄ e₄ => ?_
  have h₄ := h'.mono g₄
  refine Comp.bind ((Comp.var (e₄ rfl)).mul h₄ (.var (g₄ (g hδ)))) fun F₅ g₅ e₅ => ?_
  have g' := g.trans (g₄.trans g₅)
  have h₅ := h.mono g'
  refine Comp.bind (k := (W + 2) * 6) ((comp_pick h₅ (k := 3) (D := fun i z => dgt W (ζ (z ∘ .inl)) (link (m + 1) (s z) (m + 1 - u z) (fun i => Coins.join (z ∘ .inr) i) (Coins.dir (z ∘ .inr)) * δ (z ∘ .inl)) i)
    (B := fun i z => Coins.sel (z ∘ .inr) i) (fun i => ?_) (fun i => g' (hF (sel_mem i))) (W + 1)).mono subset_rfl (by omega) subset_rfl) fun F₆ g₆ e₆ => ?_
  · have h6 : (fun _ => if i = W then 1 else 0 : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2) ∈ F₅ := by
      split_ifs
      exacts [h₅.2, h₅.1]
    exact (((Comp.var (e₅ rfl)).mul h₅ ((Comp.var h₅.2).add h₅ (.var (g' (hζ i))))).add h₅ (.var h6)).mono subset_rfl (by omega) subset_rfl
  · exact comp_l₅ (h₅.mono g₆) (hF.trans (g'.trans g₆)) (e₆ rfl) φ ψ Φ

/-- **The layer with the digits.** The number of gates is linear in the number of qubits and cubic in the number of digits. -/
lemma avail_l₅ (C₀ C : ℕ) {m p M : ℕ} (hp : 1 ≤ p) {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {G : Set (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)} (hζ : Has G ζ)
    (hG : Reach (C * p ^ 2) {f | f ∈ (wireIdx m p hp).list C₀ C} (C * p ^ 3) (C * p ^ 2) G) {S : Finset (Fin (m + 1) × Fin (m + 2))} (φ : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) :
    Avail M {f | ∃ q ∈ l₅ φ ψ Φ (digitCtrl (3 * p) ζ ((wireIdx m p hp).nearDigit C₀)), f = q.1}
      ((3000 * (C₀ + C + 1) * (m + p ^ 3 + S.card) : ℕ) : ℝ) (3000 * (C₀ + C + 1) * (m + p ^ 2 + S.card)) (3000 * (C₀ + C + 1) * (m + p ^ 2)) := by
  let ι := wireIdx m p hp
  let π (z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m (3 * p) S)) : ι.X := z ∘ .inl
  have h0 := wires_const (Fin (m + 2) ⊕ Fin (m + 1))
  have h1 : (· ∘ π) '' wires (Fin (m + 2) ⊕ Fin (m + 1)) ⊆ wires _ := by
    rintro _ ⟨_, ⟨q, rfl⟩ | rfl | rfl, rfl⟩
    exacts [.inl ⟨.inl q, rfl⟩, .inr (.inl rfl), .inr (.inr rfl)]
  have h2 := ((ι.comp_list (C₀ := C₀) C h0 (wire _) (bit_label_mem h0 fun t => wire _) (bit_label_mem h0 fun t => wire _)).comp π).mono h1 le_rfl subset_rfl
  have h3 := (Avail.base (m := M)).stage h2 ((ι.list C₀ C).map (· ∘ π)) fun f hf => .inr (by simpa using hf)
  obtain ⟨G', h4, h5, h6⟩ := (hG.comp π).mono_left (W := 30 * (C₀ + C + 1) * (m + 1 + p) + C * p ^ 2) (F' := wires _ ∪ {f | f ∈ (ι.list C₀ C).map (· ∘ π)}) (by omega)
    (by rintro _ ⟨f, hf, rfl⟩; exact .inr (List.mem_map.2 ⟨f, hf, rfl⟩))
  have h7 := ((h3.mono subset_rfl le_rfl le_rfl (max_le (Nat.zero_le _) (Nat.le_add_right _ _))).reach h4).comp
    (comp_digits (Set.subset_union_left.trans h6) (fun j => h5 ⟨_, hζ j, rfl⟩) (h6 (.inr (List.mem_map.2 ⟨ι.nearDigit C₀, List.mem_append.2 (.inl (by simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inl rfl)))))), rfl⟩))) φ ψ Φ)
  rw [List.length_map, ι.length_list] at h7
  obtain ⟨c, hc⟩ : ∃ c, c = C₀ + C + 1 := ⟨_, rfl⟩
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have hc1 (q : ℕ) : C * q ≤ c * q := Nat.mul_le_mul_right _ (by omega)
  have hc2 (q : ℕ) : q ≤ c * q := Nat.le_mul_of_pos_left _ (by omega)
  have h8 := Nat.mul_le_mul_left c hp2
  have h9 := Nat.mul_le_mul_left c hp3
  have h10 := Nat.mul_le_mul_left c hp
  have h11 := hc1 p
  have h12 := hc1 (p ^ 2)
  have h13 := hc1 (p ^ 3)
  have h14 := hc2 m
  have h15 := hc2 p
  have h16 := hc2 S.card
  have h17 : 1 ≤ c := by omega
  simp only [← hc, show ι.p = p from rfl, show ι.m = m from rfl] at h7 ⊢
  refine h7.mono subset_rfl ?_ ?_ ?_
  · norm_cast
    simp only [mul_add, mul_assoc, add_mul] at *
    omega
  · simp only [mul_add, mul_assoc, add_mul] at *
    omega
  · simp only [mul_add, mul_assoc] at *
    omega

end Jacobi
