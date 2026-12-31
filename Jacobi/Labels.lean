import Jacobi.Entries

open Finset

noncomputable section

namespace Jacobi

/-! ### Rules for the number of steps -/

namespace Comp

variable {X : Type*} {F G : Set (X → Fin 2)} {k k' M : ℕ} {f g : X → Fin 2}

lemma var (hf : f ∈ F) : Comp F 0 {f} := .of_subset (by simpa using hf)

lemma add (h : HasConst F) (hf : Comp F k {f}) (hg : Comp F k' {g}) : Comp F (k + k' + 1) {fun x => f x + g x} :=
  ((hf.union hg).trans (step_add (h.mono Set.subset_union_left) (.inr (.inl rfl)) (.inr (.inr rfl)))).mono subset_rfl le_rfl
    Set.subset_union_right

lemma mul (h : HasConst F) (hf : Comp F k {f}) (hg : Comp F k' {g}) : Comp F (k + k' + 1) {fun x => f x * g x} :=
  ((hf.union hg).trans (step_mul (h.mono Set.subset_union_left) (.inr (.inl rfl)) (.inr (.inr rfl)))).mono subset_rfl le_rfl
    Set.subset_union_right

/-- Functions that we compute one after the other -/
lemma loop {f : ℕ → X → Fin 2} : ∀ M : ℕ, (∀ j < M, ∀ G, F ⊆ G → (∀ i < j, f i ∈ G) → Comp G k {f j}) → Comp F (M * k) {g | ∃ j < M, g = f j}
  | 0, _ => .of_subset fun g ⟨j, hj, _⟩ => absurd hj (Nat.not_lt_zero j)
  | M + 1, h => ((loop M fun j hj => h j (by omega)).trans (h M (by omega) _ Set.subset_union_left fun i hi => .inr ⟨i, hi, rfl⟩)).mono subset_rfl
      (by rw [add_mul, one_mul]) (by
        rintro g ⟨j, hj, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | rfl
        exacts [.inl ⟨j, h, rfl⟩, .inr rfl])

lemma family {f : ℕ → X → Fin 2} (M : ℕ) (h : ∀ j < M, Comp F k {f j}) : Comp F (M * k) {g | ∃ j < M, g = f j} :=
  loop M fun j hj _ hG _ => (h j hj).mono hG le_rfl subset_rfl

lemma sum {u v : ℕ → X → Fin 2} (h : HasConst F) : ∀ M : ℕ, (∀ a < M, u a ∈ F) → (∀ a < M, v a ∈ F) → Comp F M {fun x => ∑ a ∈ range M, u a x * v a x}
  | 0, _, _ => by simpa using var h.1
  | M + 1, hu, hv => by
    simp only [sum_range_succ]
    exact ((sum h M (fun a ha => hu a (by omega)) fun a ha => hv a (by omega)).trans
      (step (.inr rfl) (.inl (hu M (by omega))) (.inl (hv M (by omega))))).mono subset_rfl le_rfl Set.subset_union_right

end Comp

/-! ### The leading digits of a label -/

section

variable {X : Type*} {F : Set (X → Fin 2)} (p : ℕ) (l : X → ℕ) {N : ℕ}

/-- The digit with the weight `2 ^ b` -/
def bit (b : ℕ) (x : X) : Fin 2 := Fin.ofNat 2 (l x / 2 ^ b)

/-- Has the label at least `b` digits? -/
def ge (b : ℕ) (x : X) : Fin 2 := if b ≤ (l x).size then 1 else 0

/-- We divide the positions of the digits into groups of `p` positions. The group that contains the size of the label: -/
def grp (a : ℕ) (x : X) : Fin 2 := if (l x).size / p = a then 1 else 0

/-- The digit number `m`, counted from the upper end of this group -/
def dig (m : ℕ) (x : X) : Fin 2 := if m < p * ((l x).size / p + 1) then bit l (p * ((l x).size / p + 1) - 1 - m) x else 0

/-- The position of the size of the label in its group -/
def rem (j : ℕ) (x : X) : Fin 2 := if (l x).size % p = j then 1 else 0

variable {p l}

lemma ge_eq (b : ℕ) (x : X) : ge l (b + 1) x = ge l (b + 2) x + (1 + ge l (b + 2) x) * bit l b x := by
  have h1 (b : ℕ) : b + 1 ≤ (l x).size ↔ 0 < l x / 2 ^ b := by rw [Nat.succ_le_iff, Nat.lt_size, Nat.div_pos_iff]; simp
  simp only [ge, bit, h1, show b + 2 = b + 1 + 1 from rfl, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize l x / 2 ^ b = y
  have h2 : Fin.ofNat 2 y = if y % 2 = 1 then 1 else 0 := by ext; rw [Fin.val_ofNat]; split_ifs <;> simp <;> omega
  rw [h2]
  split_ifs <;> first | rfl | omega

lemma ge_zero : ge l 0 = fun _ => 1 := funext fun _ => ite_eq_left (Nat.zero_le _)

lemma ge_eq_zero (hl : ∀ x, (l x).size ≤ N) {b : ℕ} (hb : N < b) : ge l b = fun _ => 0 :=
  funext fun x => ite_eq_right (by have := hl x; omega)

lemma comp_ge (h : HasConst F) (hl : ∀ x, (l x).size ≤ N) (hb : ∀ b < N, bit l b ∈ F) : Comp F (N * 3) {f | ∃ b, f = ge l b} := by
  have h2 : Comp F (N * 3) {f | ∃ j < N, f = ge l (N - j)} := .loop N fun j hj G hG hG' => by
    obtain ⟨b, hb'⟩ : ∃ b, N - j = b + 1 := ⟨N - j - 1, by omega⟩
    have h3 : ge l (b + 2) ∈ G := by
      rcases Nat.eq_zero_or_pos j with rfl | h4
      · rw [ge_eq_zero hl (by omega)]; exact hG h.1
      · rw [show b + 2 = N - (j - 1) by omega]; exact hG' _ (by omega)
    have h4 := h.mono hG
    rw [hb', show ge l (b + 1) = _ from funext (ge_eq b)]
    exact (Comp.var h3).add h4 (((Comp.var h4.2).add h4 (.var h3)).mul h4 (.var (hG (hb b (by omega)))))
  refine (h2.trans (.of_subset (k := 0) (G := {f | ∃ b, f = ge l b}) ?_)).mono subset_rfl le_rfl Set.subset_union_right
  rintro _ ⟨b, rfl⟩
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [ge_zero]; exact .inl h.2
  · rcases lt_or_ge N b with hb' | hb'
    · rw [ge_eq_zero hl hb']; exact .inl h.1
    · exact .inr ⟨N - b, by omega, by rw [show N - (N - b) = b by omega]⟩

lemma ge_add_ge (hp : 1 ≤ p) (a : ℕ) (x : X) : grp p l a x = ge l (p * a) x + ge l (p * (a + 1)) x := by
  have h1 : (l x).size / p = a ↔ p * a ≤ (l x).size ∧ ¬p * (a + 1) ≤ (l x).size := by
    rw [mul_comm p a, mul_comm p (a + 1), ← Nat.le_div_iff_mul_le (by omega), ← Nat.le_div_iff_mul_le (by omega)]; omega
  have h2 : p * a ≤ p * (a + 1) := Nat.mul_le_mul_left _ (by omega)
  simp only [grp, ge, h1]
  split_ifs <;> first | rfl | omega

lemma grp_eq_zero (hl : ∀ x, (l x).size ≤ N) {a : ℕ} (ha : N / p < a) : grp p l a = fun _ => 0 :=
  funext fun x => ite_eq_right (by have := Nat.div_le_div_right (c := p) (hl x); omega)

lemma comp_grp (h : HasConst F) (hp : 1 ≤ p) (hl : ∀ x, (l x).size ≤ N) (hF : ∀ b, ge l b ∈ F) : Comp F (N / p + 1) {f | ∃ a, f = grp p l a} := by
  have h1 : Comp F ((N / p + 1) * 1) {f | ∃ a < N / p + 1, f = grp p l a} := .family _ fun a _ => by
    rw [show grp p l a = _ from funext (ge_add_ge hp a)]; exact (Comp.var (hF _)).add h (.var (hF _))
  refine (h1.trans (.of_subset (k := 0) (G := {f | ∃ a, f = grp p l a}) ?_)).mono subset_rfl (by omega) Set.subset_union_right
  rintro _ ⟨a, rfl⟩
  rcases lt_or_ge a (N / p + 1) with ha | ha
  · exact .inr ⟨a, ha, rfl⟩
  · rw [grp_eq_zero hl ha]; exact .inl h.1

lemma sum_grp (hl : ∀ x, (l x).size ≤ N) (v : ℕ → X → Fin 2) (x : X) : ∑ a ∈ range (N / p + 1), grp p l a x * v a x = v ((l x).size / p) x := by
  rw [Finset.sum_eq_single ((l x).size / p)]
  · rw [grp, ite_eq_left rfl, one_mul]
  · intro a _ ha; rw [grp, ite_eq_right ha.symm, zero_mul]
  · intro ha; exact absurd (mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (hl x)))) ha

lemma comp_dig (h : HasConst F) (hl : ∀ x, (l x).size ≤ N) (hb : ∀ b, bit l b ∈ F) (hF : ∀ a, grp p l a ∈ F) (m : ℕ) :
    Comp F (N / p + 1) {dig p l m} := by
  rw [show dig p l m = fun x => ∑ a ∈ range (N / p + 1), grp p l a x * (if m < p * (a + 1) then bit l (p * (a + 1) - 1 - m) x else 0) from
    funext fun x => (sum_grp hl (fun a x => if m < p * (a + 1) then bit l (p * (a + 1) - 1 - m) x else 0) x).symm]
  refine .sum h _ (fun a _ => hF a) fun a _ => ?_
  split_ifs
  exacts [hb _, h.1]

lemma comp_rem (h : HasConst F) (hl : ∀ x, (l x).size ≤ N) (hF : ∀ b, ge l b ∈ F) (hF' : ∀ a, grp p l a ∈ F) (j : ℕ) :
    Comp F ((N / p + 1) * 1 + (N / p + 1)) {rem p l j} := by
  rw [show rem p l j = fun x => ∑ a ∈ range (N / p + 1), grp p l a x * (ge l (p * a + j) x + ge l (p * a + j + 1) x) from
    funext fun x => by
      rw [sum_grp hl (fun a x => ge l (p * a + j) x + ge l (p * a + j + 1) x), rem, ge, ge]
      have := Nat.div_add_mod (l x).size p
      split_ifs <;> first | rfl | omega]
  exact ((Comp.family (N / p + 1) fun a _ => (Comp.var (hF (p * a + j))).add h (.var (hF (p * a + j + 1)))).trans
    (.sum (h.mono Set.subset_union_left) _ (fun a _ => .inl (hF' a)) fun a ha => .inr ⟨a, ha, rfl⟩)).mono subset_rfl le_rfl
      Set.subset_union_right

variable (p l) in
/-- The sum of the numbers of the groups of two labels, compared with `g` -/
def cls (l' : X → ℕ) (C₀ g j : ℕ) (x : X) : Fin 2 := if (l x).size / p + (l' x).size / p + C₀ = g + j then 1 else 0

lemma comp_cls {l' : X → ℕ} (h : HasConst F) (hl : ∀ x, (l x).size ≤ N) (hF : ∀ a, grp p l a ∈ F) (hF' : ∀ a, grp p l' a ∈ F) (C₀ g j : ℕ) :
    Comp F (N / p + 1) {cls p l l' C₀ g j} := by
  rw [show cls p l l' C₀ g j = fun x => ∑ a ∈ range (N / p + 1), grp p l a x * (if a + C₀ ≤ g + j then grp p l' (g + j - C₀ - a) x else 0) from
    funext fun x => by
      rw [sum_grp hl (fun a x => if a + C₀ ≤ g + j then grp p l' (g + j - C₀ - a) x else 0), cls, grp]
      generalize (l x).size / p = a; generalize (l' x).size / p = b
      split_ifs <;> first | rfl | omega]
  refine .sum h _ (fun a _ => hF a) fun a _ => ?_
  split_ifs
  exacts [hF' _, h.1]

end

/-! ### The functions that the circuit computes first -/

/-- The labels `k < 2^(m+1)` and `i < 2^m` and one more bit `e` as functions on a set `X`, and the number of digits `p` -/
structure Idx where
  (m p : ℕ)
  one_le : 1 ≤ p
  X : Type
  (k i : X → ℕ)
  e : X → Fin 2
  k_lt (x : X) : k x < 2 ^ (m + 1)
  i_lt (x : X) : i x < 2 ^ m

namespace Idx

variable (C₀ : ℕ) (ι : Idx)

/-- The groups of the two labels fit together up to `C₀` groups. -/
def near (x : ι.X) : Prop :=
  (ι.m + 1) / ι.p ≤ (ι.k x).size / ι.p + (ι.i x).size / ι.p + C₀ ∧ (ι.k x).size / ι.p + (ι.i x).size / ι.p ≤ (ι.m + 1) / ι.p + C₀

/-- All functions that we need for `(C + 1) p` digits -/
def list (C : ℕ) : List (ι.X → Fin 2) :=
  [fun _ => 0, fun _ => 1, ι.e, bit ι.k 0, fun x => ∑ j ∈ range (2 * C₀ + 1), cls ι.p ι.k ι.i C₀ ((ι.m + 1) / ι.p) j x] ++
    (List.range ((C + 1) * ι.p)).flatMap fun j => [dig ι.p ι.k j, dig ι.p ι.i j, rem ι.p ι.k j, rem ι.p ι.i j, ge ι.k j, ge ι.i j,
      cls ι.p ι.k ι.i C₀ ((ι.m + 1) / ι.p) j]

lemma length_list (C : ℕ) : (ι.list C₀ C).length = 5 + 7 * ((C + 1) * ι.p) := by
  simp [list, List.length_flatMap]; ring

lemma size_k (x : ι.X) : (ι.k x).size ≤ ι.m + 1 := Nat.size_le.2 (ι.k_lt x)

lemma size_i (x : ι.X) : (ι.i x).size ≤ ι.m + 1 := (Nat.size_le.2 (ι.i_lt x)).trans (Nat.le_succ _)

/-- The number of gates for these functions grows linearly with the number of digits of the labels. -/
lemma comp_list (C : ℕ) {F : Set (ι.X → Fin 2)} (h : HasConst F) (he : ι.e ∈ F) (hk : ∀ b, bit ι.k b ∈ F) (hi : ∀ b, bit ι.i b ∈ F) :
    Comp F (30 * (C₀ + C + 1) * (ι.m + 1 + ι.p)) {f | f ∈ ι.list C₀ C} := by
  have h1 := (comp_ge h ι.size_k fun b _ => hk b).union (comp_ge h ι.size_i fun b _ => hi b)
  set F₁ := F ∪ ({f | ∃ b, f = ge ι.k b} ∪ {f | ∃ b, f = ge ι.i b})
  have hF₁ : F ⊆ F₁ := Set.subset_union_left
  have gk (b) : ge ι.k b ∈ F₁ := .inr (.inl ⟨b, rfl⟩)
  have gi (b) : ge ι.i b ∈ F₁ := .inr (.inr ⟨b, rfl⟩)
  have h2 := (comp_grp (h.mono hF₁) ι.one_le ι.size_k gk).union (comp_grp (h.mono hF₁) ι.one_le ι.size_i gi)
  set F₂ := F₁ ∪ ({f | ∃ a, f = grp ι.p ι.k a} ∪ {f | ∃ a, f = grp ι.p ι.i a})
  have hF₂ : F₁ ⊆ F₂ := Set.subset_union_left
  have h3 := h.mono (hF₁.trans hF₂)
  have hgk (a) : grp ι.p ι.k a ∈ F₂ := .inr (.inl ⟨a, rfl⟩)
  have hgi (a) : grp ι.p ι.i a ∈ F₂ := .inr (.inr ⟨a, rfl⟩)
  have hc (j) := comp_cls (C₀ := C₀) (g := (ι.m + 1) / ι.p) (j := j) h3 ι.size_k hgk hgi
  have h4 := ((Comp.family ((C + 1) * ι.p) fun j _ => comp_dig h3 ι.size_k (fun b => hF₂ (hF₁ (hk b))) hgk j).union
    ((Comp.family ((C + 1) * ι.p) fun j _ => comp_dig h3 ι.size_i (fun b => hF₂ (hF₁ (hi b))) hgi j).union
    ((Comp.family ((C + 1) * ι.p) fun j _ => comp_rem h3 ι.size_k (fun b => hF₂ (gk b)) hgk j).union
    ((Comp.family ((C + 1) * ι.p) fun j _ => comp_rem h3 ι.size_i (fun b => hF₂ (gi b)) hgi j).union
    (Comp.family ((C + 1) * ι.p) fun j _ => hc j)))))
  have h5 : Comp F₂ ((2 * C₀ + 1) * ((ι.m + 1) / ι.p + 1) + (2 * C₀ + 1)) {fun x => ∑ j ∈ range (2 * C₀ + 1), cls ι.p ι.k ι.i C₀ ((ι.m + 1) / ι.p) j x} := by
    refine ((Comp.family (2 * C₀ + 1) fun j _ => hc j).trans (Comp.sum (u := cls ι.p ι.k ι.i C₀ ((ι.m + 1) / ι.p)) (v := fun _ _ => 1)
      (h3.mono Set.subset_union_left) (2 * C₀ + 1) (fun j hj => .inr ⟨j, hj, rfl⟩) fun _ _ => .inl h3.2)).mono subset_rfl le_rfl ?_
    rintro _ rfl; right; simp
  refine (h1.trans (h2.trans (h4.union (h5.union (.of_subset (k := 0) (G := {fun _ => 0, fun _ => 1, ι.e, bit ι.k 0}) ?_))))).mono subset_rfl ?_ ?_
  · rintro _ (rfl | rfl | rfl | rfl)
    exacts [h3.1, h3.2, hF₂ (hF₁ he), hF₂ (hF₁ (hk 0))]
  · have hp := ι.one_le
    have h6 : ((ι.m + 1) / ι.p + 1) * ι.p ≤ ι.m + 1 + ι.p := by rw [add_mul, one_mul]; exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
    have h7 : (ι.m + 1) / ι.p ≤ ι.m + 1 := Nat.div_le_self _ _
    generalize (ι.m + 1) / ι.p = M at *
    nlinarith [Nat.mul_le_mul_left (C + 1) h6, Nat.mul_le_mul_left C₀ h7, Nat.mul_le_mul_left C₀ hp, Nat.zero_le (C * (ι.m + 1 + ι.p)), Nat.zero_le (C₀ * (ι.m + 1 + ι.p))]
  · intro f hf
    simp only [list, Set.mem_ofPred_eq, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap, List.mem_range] at hf
    rcases hf with (rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    · exact .inr (.inr (.inr (.inr (.inl rfl))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl rfl)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))
    · exact .inr (.inr (.inr (.inl rfl)))
    · exact .inr (.inr (.inl (.inl ⟨j, hj, rfl⟩)))
    · exact .inr (.inr (.inl (.inr (.inl ⟨j, hj, rfl⟩))))
    · exact .inr (.inr (.inl (.inr (.inr (.inl ⟨j, hj, rfl⟩)))))
    · exact .inr (.inr (.inl (.inr (.inr (.inr (.inl ⟨j, hj, rfl⟩))))))
    · exact .inl (.inl ⟨j, rfl⟩)
    · exact .inl (.inr ⟨j, rfl⟩)
    · exact .inr (.inr (.inl (.inr (.inr (.inr (.inr ⟨j, hj, rfl⟩))))))

/-- The rounding uses `ι.p` digits, and these functions are available at the beginning. -/
def setting : Setting fun ι : Idx => ι.X where
  p ι := ι.p
  F C ι := {f | f ∈ ι.list C₀ C}
  one_le ι := ι.one_le
  mono {C C'} h ι f hf := by
    simp only [list, Set.mem_ofPred_eq, List.mem_append, List.mem_flatMap, List.mem_range] at hf ⊢
    exact hf.imp_right fun ⟨j, hj, h'⟩ => ⟨j, hj.trans_le (Nat.mul_le_mul_right _ (by omega)), h'⟩
  const C ι := ⟨by simp [list], by simp [list]⟩

end Idx

section

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)}

lemma Good.bits {v : ∀ i, ℕ → X i → Fin 2} (h : ∀ A, ∃ C, ∀ i, ∀ m < A * S.p i, v i m ∈ S.F C i) : Good S D fun i x m => ((v i m x).val : ℝ) :=
  .of_int fun A => by
    obtain ⟨C, hC⟩ := h A
    refine ⟨C + 1, fun i => ⟨fun m x => (v i m x).val, 0, fun m hm => ⟨?_, fun x => ?_, fun x _ => ?_⟩⟩⟩
    · simpa using (Has.const (S.const (C + 1) i) 0).two_mul_add (S.mono (Nat.le_succ C) i (hC i m hm))
    · have h1 : (2 : ℤ) ^ 1 ≤ 2 ^ ((C + 1) * S.p i) := pow_le_pow_right₀ (by norm_num) (Nat.mul_pos (Nat.succ_pos C) (S.one_le i))
      have := (v i m x).2
      dsimp only
      constructor <;> omega
    · simp

/-- The digits give an approximation of the label, divided by a power of two that belongs to its group. -/
lemma sum_dig {Y : Type*} {p : ℕ} (hp : 1 ≤ p) (l : Y → ℕ) (x : Y) (M : ℕ) :
    |(l x : ℝ) / 2 ^ (p * ((l x).size / p + 1)) - ∑ m ∈ range M, ((dig p l m x).val : ℝ) * (1 / 2) ^ (m + 1)| ≤ 1 / 2 ^ M := by
  have hT : (l x).size ≤ p * ((l x).size / p + 1) := (Nat.lt_mul_div_succ _ hp).le
  have h1 (m : ℕ) : dig p l m x = if m < p * ((l x).size / p + 1) then Fin.ofNat 2 (l x / 2 ^ (p * ((l x).size / p + 1) - 1 - m)) else 0 := rfl
  simp only [h1]
  generalize p * ((l x).size / p + 1) = T at *
  generalize l x = y at *
  have h2 (M : ℕ) : y * 2 ^ (M + 1) / 2 ^ T = 2 * (y * 2 ^ M / 2 ^ T) + (if M < T then Fin.ofNat 2 (y / 2 ^ (T - 1 - M)) else 0 : Fin 2).val := by
    rcases lt_or_ge M T with h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [ite_eq_left h, Fin.val_ofNat, show M + t + 1 - 1 - M = t by omega, show 2 ^ (M + t + 1) = 2 ^ t * 2 ^ (M + 1) by ring,
        Nat.mul_div_mul_right _ _ (by positivity), show 2 ^ t * 2 ^ (M + 1) = 2 ^ t * 2 * 2 ^ M by ring, Nat.mul_div_mul_right _ _ (by positivity),
        ← Nat.div_div_eq_div_mul]
      omega
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [ite_eq_right (by omega), show y * 2 ^ (T + t + 1) = y * 2 ^ t * 2 * 2 ^ T by ring, show y * 2 ^ (T + t) = y * 2 ^ t * 2 ^ T by ring,
        Nat.mul_div_cancel _ (by positivity), Nat.mul_div_cancel _ (by positivity)]
      simp [mul_comm]
  have h3 (M : ℕ) : ∑ m ∈ range M, (((if m < T then Fin.ofNat 2 (y / 2 ^ (T - 1 - m)) else 0 : Fin 2).val : ℕ) : ℝ) * (1 / 2) ^ (m + 1) =
      (y * 2 ^ M / 2 ^ T : ℕ) / 2 ^ M := by
    induction M with
    | zero => rw [pow_zero, mul_one, Nat.div_eq_of_lt ((Nat.lt_size_self y).trans_le (Nat.pow_le_pow_right (by norm_num) hT))]; simp
    | succ M ih => rw [sum_range_succ, ih, h2 M]; push_cast; rw [one_div, inv_pow]; field_simp; ring
  rw [h3]
  have h4 : ((y * 2 ^ M / 2 ^ T : ℕ) : ℝ) * 2 ^ T ≤ y * 2 ^ M := by exact_mod_cast Nat.div_mul_le_self _ _
  have h5 : (y : ℝ) * 2 ^ M < ((y * 2 ^ M / 2 ^ T : ℕ) + 1) * 2 ^ T := by exact_mod_cast Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
  rw [show (y : ℝ) / 2 ^ T - (y * 2 ^ M / 2 ^ T : ℕ) / 2 ^ M = (y * 2 ^ M - (y * 2 ^ M / 2 ^ T : ℕ) * 2 ^ T) / 2 ^ T / 2 ^ M by field_simp, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ M), div_le_div_iff_of_pos_right (by positivity), abs_of_nonneg (div_nonneg (by linarith) (by positivity)),
    div_le_one (by positivity)]
  linarith

end

namespace Idx

variable {C₀ : ℕ} {D : ∀ ι : Idx, Set ι.X}

/-- A label is available if its digits, its size and the position of its size are among the functions at the beginning. -/
lemma label (l : ∀ ι : Idx, ι.X → ℕ) (hd : ∀ (ι : Idx) (C : ℕ), ∀ j < (C + 1) * ι.p, dig ι.p (l ι) j ∈ ι.list C₀ C ∧ rem ι.p (l ι) j ∈ ι.list C₀ C ∧
    ge (l ι) j ∈ ι.list C₀ C) : Label (setting C₀) D l := by
  have h1 (C j p : ℕ) (hj : j < C * p) : j < (C + 1) * p := hj.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ C))
  constructor
  · have h2 : Good (setting C₀) D fun ι x _ => (l ι x : ℝ) / 2 ^ (ι.p * ((l ι x).size / ι.p + 1)) := by
      refine .of_approx fun A => ⟨_, ((Good.bits (v := fun ι j => dig ι.p (l ι) j) fun A => ⟨A, fun ι m hm => (hd ι A m (h1 _ _ _ hm)).1⟩).mul
        (.const (fun _ m => (1 / 2) ^ (m + 1)) fun A => ⟨0, fun ι m _ => ?_⟩)).sum_range (fun ι => A * ι.p) A fun ι => le_rfl, fun ι m _ x _ => ?_⟩
      · rw [zero_mul, pow_zero, abs_of_pos (by positivity)]; exact pow_le_one₀ (by norm_num) (by norm_num)
      · exact sum_dig ι.one_le _ _ _
    have h3 := Good.table (S := setting C₀) (D := D) (cl := fun ι x => (l ι x).size % ι.p) (C₀ := 1) ((Good.bits (v := fun ι j => rem ι.p (l ι) j)
      fun A => ⟨A, fun ι m hm => (hd ι A m (h1 _ _ _ hm)).2.1⟩).congr fun ι x _ m => ?_) (fun ι x _ => ?_) (fun ι j _ => 2 ^ (ι.p - j)) fun A => ⟨1, fun ι j _ m _ => ?_⟩
    · refine (h2.mul h3).congr fun ι x _ _ => ?_
      have h4 := Nat.div_add_mod (l ι x).size ι.p
      have h5 := Nat.mod_lt (l ι x).size ι.one_le
      rw [show ι.p * ((l ι x).size / ι.p + 1) = (l ι x).size + (ι.p - (l ι x).size % ι.p) by rw [mul_add]; omega, pow_add]
      field_simp
    · simp only [rem, eq_comm]; split_ifs <;> simp
    · rw [one_mul]; exact Nat.mod_lt _ ι.one_le
    · rw [abs_of_pos (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by change ι.p - j ≤ 1 * ι.p; omega)
  · intro B
    refine ((Good.bits (v := fun ι j => ge (l ι) (j + 1)) fun A => ⟨A, fun ι m hm => (hd ι A (m + 1) ?_).2.2⟩).sum_range (fun ι => B * ι.p) B
      fun ι => le_rfl).congr fun ι x _ _ => ?_
    · have := ι.one_le; have : m + 1 ≤ A * ι.p := hm
      rw [add_mul]; omega
    · have h2 (s M : ℕ) : ∑ j ∈ range M, (((if j + 1 ≤ s then 1 else 0 : Fin 2).val : ℕ) : ℝ) = (min s M : ℕ) := by
        induction M with
        | zero => simp
        | succ M ih =>
          rw [sum_range_succ, ih]
          split_ifs with h
          · rw [min_eq_right (by omega), min_eq_right h]; simp
          · rw [min_eq_left (by omega), min_eq_left (by omega)]; simp
      exact h2 _ _

lemma label_k : Label (setting C₀) D fun ι => ι.k := label _ fun ι C j hj => by
  simp only [list, List.mem_append, List.mem_flatMap, List.mem_range]
  exact ⟨.inr ⟨j, hj, by simp⟩, .inr ⟨j, hj, by simp⟩, .inr ⟨j, hj, by simp⟩⟩

lemma label_i : Label (setting C₀) D fun ι => ι.i := label _ fun ι C j hj => by
  simp only [list, List.mem_append, List.mem_flatMap, List.mem_range]
  exact ⟨.inr ⟨j, hj, by simp⟩, .inr ⟨j, hj, by simp⟩, .inr ⟨j, hj, by simp⟩⟩

lemma good_rem {l : ∀ ι : Idx, ι.X → ℕ} (hd : ∀ (ι : Idx) (C : ℕ), ∀ j < (C + 1) * ι.p, rem ι.p (l ι) j ∈ ι.list C₀ C) :
    Good (setting C₀) D fun ι x _ => (((l ι x).size % ι.p : ℕ) : ℝ) := by
  refine Good.table (S := setting C₀) (D := D) (cl := fun ι x => (l ι x).size % ι.p) (C₀ := 1) ((Good.bits (v := fun ι j => rem ι.p (l ι) j)
    fun A => ⟨A, fun ι m hm => hd ι A m (hm.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ A)))⟩).congr fun ι x _ m => ?_) (fun ι x _ => ?_)
    (fun ι j _ => j) fun A => ⟨1, fun ι j hj m _ => ?_⟩
  · simp only [rem, eq_comm]; split_ifs <;> simp
  · rw [one_mul]; exact Nat.mod_lt _ ι.one_le
  · rw [Nat.abs_cast]; exact_mod_cast hj.le.trans Nat.lt_two_pow_self.le

lemma size_eq (ι : Idx) (x : ι.X) : ((ι.k x).size + (ι.i x).size - (ι.m + 1) : ℤ) =
    ι.p * ((ι.k x).size / ι.p + (ι.i x).size / ι.p - (ι.m + 1) / ι.p) + (ι.k x).size % ι.p + (ι.i x).size % ι.p - (ι.m + 1) % ι.p := by
  have h1 := Int.mul_ediv_add_emod (ι.k x).size ι.p
  have h2 := Int.mul_ediv_add_emod (ι.i x).size ι.p
  have h3 := Int.mul_ediv_add_emod (ι.m + 1) ι.p
  rw [mul_sub, mul_add]; linarith

lemma size_bound (ι : Idx) (x : ι.X) (hx : ι.near C₀ x) : |((ι.k x).size + (ι.i x).size - (ι.m + 1) : ℤ)| ≤ (C₀ + 2 : ℕ) * ι.p := by
  have hp : (0 : ℤ) < ι.p := by exact_mod_cast ι.one_le
  have h1 := Int.emod_nonneg (ι.k x).size hp.ne'
  have h2 := Int.emod_lt_of_pos (ι.k x).size hp
  have h3 := Int.emod_nonneg (ι.i x).size hp.ne'
  have h4 := Int.emod_lt_of_pos (ι.i x).size hp
  have h5 := Int.emod_nonneg (ι.m + 1 : ℤ) hp.ne'
  have h6 := Int.emod_lt_of_pos (ι.m + 1 : ℤ) hp
  have h7 : ((ι.m + 1 : ℤ) / ι.p) ≤ (ι.k x).size / ι.p + (ι.i x).size / ι.p + C₀ := by exact_mod_cast hx.1
  have h8 : ((ι.k x).size / ι.p + (ι.i x).size / ι.p : ℤ) ≤ (ι.m + 1) / ι.p + C₀ := by exact_mod_cast hx.2
  rw [size_eq, abs_le]
  push_cast
  constructor <;> nlinarith

/-- If the groups do not fit together, the sizes of the labels are far from each other. -/
lemma le_size (ι : Idx) (x : ι.X) (hx : ¬ι.near C₀ x) : (C₀ - 1) * ι.p ≤ |((ι.k x).size + (ι.i x).size - (ι.m + 1) : ℤ)| := by
  have hp : (0 : ℤ) < ι.p := by exact_mod_cast ι.one_le
  have h1 := Int.emod_nonneg (ι.k x).size hp.ne'
  have h2 := Int.emod_lt_of_pos (ι.k x).size hp
  have h3 := Int.emod_nonneg (ι.i x).size hp.ne'
  have h4 := Int.emod_lt_of_pos (ι.i x).size hp
  have h5 := Int.emod_nonneg (ι.m + 1 : ℤ) hp.ne'
  have h6 := Int.emod_lt_of_pos (ι.m + 1 : ℤ) hp
  rw [near, not_and_or, not_le, not_le] at hx
  rw [size_eq, le_abs]
  rcases hx with hx | hx
  · right
    have h7 : ((ι.k x).size / ι.p + (ι.i x).size / ι.p : ℤ) + C₀ + 1 ≤ (ι.m + 1) / ι.p := by exact_mod_cast hx
    nlinarith
  · left
    have h7 : ((ι.m + 1 : ℤ) / ι.p) + C₀ + 1 ≤ (ι.k x).size / ι.p + (ι.i x).size / ι.p := by exact_mod_cast hx
    nlinarith

lemma good_shift : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ =>
    (((ι.k x).size / ι.p + (ι.i x).size / ι.p + C₀ - (ι.m + 1) / ι.p : ℕ) : ℝ) := by
  refine Good.table (S := setting C₀) (cl := fun ι x => (ι.k x).size / ι.p + (ι.i x).size / ι.p + C₀ - (ι.m + 1) / ι.p) (C₀ := 2 * C₀ + 1)
    ((Good.bits (v := fun ι j => cls ι.p ι.k ι.i C₀ ((ι.m + 1) / ι.p) j) fun A => ⟨A, fun ι m hm => ?_⟩).congr fun ι x hx m => ?_)
    (fun ι x hx => ?_) (fun ι j _ => j) fun A => ⟨2 * C₀ + 1, fun ι j hj m _ => ?_⟩
  · simp only [setting, list, Set.mem_ofPred_eq, List.mem_append, List.mem_flatMap, List.mem_range]
    exact .inr ⟨m, hm.trans_le (Nat.mul_le_mul_right _ (Nat.le_succ A)), by simp⟩
  · obtain ⟨h1, h2⟩ := hx
    simp only [cls]
    generalize (ι.k x).size / ι.p = a at *; generalize (ι.i x).size / ι.p = b at *; generalize (ι.m + 1) / ι.p = g at *
    split_ifs <;> first | rfl | omega
  · obtain ⟨h1, h2⟩ := hx
    refine lt_of_lt_of_le ?_ (Nat.le_mul_of_pos_right (2 * C₀ + 1) ι.one_le)
    generalize (ι.k x).size / ι.p = a at *; generalize (ι.i x).size / ι.p = b at *; generalize (ι.m + 1) / ι.p = g at *
    omega
  · rw [Nat.abs_cast]; exact_mod_cast hj.le.trans Nat.lt_two_pow_self.le

lemma good_nat (c : Idx → ℕ) (hc : ∀ ι, c ι ≤ ι.p) : Good (setting C₀) D fun ι _ _ => (c ι : ℝ) :=
  .const (fun ι _ => (c ι : ℝ)) fun _ => ⟨1, fun ι _ _ => by
    rw [Nat.abs_cast, one_mul]; exact_mod_cast (hc ι).trans Nat.lt_two_pow_self.le⟩

lemma good_size : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => (((ι.k x).size + (ι.i x).size - (ι.m + 1) : ℤ) : ℝ) := by
  have h2 := good_nat (C₀ := C₀) (D := fun ι => {x | ι.near C₀ x}) (fun ι => (ι.m + 1) % ι.p) fun ι => (Nat.mod_lt _ ι.one_le).le
  have h3 : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => (((ι.k x).size % ι.p : ℕ) : ℝ) := good_rem (l := fun ι => ι.k) fun ι C j hj => by
    simp only [list, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨j, hj, by simp⟩
  have h4 : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => (((ι.i x).size % ι.p : ℕ) : ℝ) := good_rem (l := fun ι => ι.i) fun ι C j hj => by
    simp only [list, List.mem_append, List.mem_flatMap, List.mem_range]; exact .inr ⟨j, hj, by simp⟩
  refine ((((Good.nat_mul 1).mul (good_shift.sub (.real C₀))).add (h3.add h4)).sub h2).congr fun ι x hx _ => ?_
  have h5 (a b : ℕ) : ((a / b : ℕ) : ℝ) = ((a / b : ℤ) : ℝ) := by norm_cast
  have h6 (a b : ℕ) : ((a % b : ℕ) : ℝ) = ((a % b : ℤ) : ℝ) := by norm_cast
  rw [size_eq, Nat.cast_sub hx.1]
  push_cast
  change (1 : ℕ) * (ι.p : ℝ) * _ + _ - _ = _
  simp only [h5, h6]
  push_cast
  ring

/-- The two labels fit together. -/
lemma pair : Pair (setting C₀) (fun ι => {x | ι.near C₀ x}) (fun ι => ι.m) (fun ι => ι.k) fun ι => ι.i where
  lk := label_k
  li := label_i
  k_lt ι x _ := ι.k_lt x
  i_lt ι x _ := ι.i_lt x
  bound := ⟨C₀ + 2, size_bound⟩
  q := good_size

end Idx

end Jacobi
