import Jacobi.Ctl6
import Jacobi.Design6

/-!
# The classes of labels and the indicators of their values

The classes of Theorem 6 as elements of finite types, and the computation of their indicators from the digits of a label.
-/

open Finset

noncomputable section

namespace Jacobi

/-! ### The classes as elements of finite types -/

section Cls

variable (C : ℕ) {M : ℕ}

lemma div_size_lt (x : ℕ) : x / 2 ^ (x.size - C) < 2 ^ C := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
  exact (Nat.lt_size_self x).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

lemma size_label_lt (x : Bits (Fin M)) : (label x).size < M + 1 := Nat.lt_succ_of_le (Nat.size_le.2 (label_lt x))

/-- The class of a position: the size of its label and its leading digits -/
def clP (x : Bits (Fin M)) : Fin (M + 1) × Fin (2 ^ C) :=
  (⟨(label x).size, size_label_lt x⟩, ⟨label x / 2 ^ ((label x).size - C), div_size_lt C _⟩)

/-- The class of a degree: the size of its label, its parity and its leading digits -/
def clD (x : Bits (Fin M)) : Fin (M + 1) × Fin 2 × Fin (2 ^ C) :=
  (⟨(label x).size, size_label_lt x⟩, ⟨label x % 2, Nat.mod_lt _ two_pos⟩, ⟨label x / 2 ^ ((label x).size - C), div_size_lt C _⟩)

lemma keyP_label (x : Bits (Fin M)) : keyP C (label x) = ((clP C x).1.val, (clP C x).2.val) := rfl

lemma keyD_label (x : Bits (Fin M)) : keyD C (label x) = ((clD C x).1.val, (clD C x).2.1.val, (clD C x).2.2.val) := rfl

end Cls

/-! ### Indicators -/

section Ind

variable {X : Type*} {F : Set (X → Fin 2)} {k k' : ℕ}

/-- The indicator of the value `κ` of a function `f` -/
def ind {K : Type*} [DecidableEq K] (f : X → K) (κ : K) (x : X) : Fin 2 := if f x = κ then 1 else 0

lemma ind_eq_one {K : Type*} [DecidableEq K] {f : X → K} {κ : K} {x : X} : ind f κ x = 1 ↔ f x = κ := by
  unfold ind; split_ifs with h <;> simp [h]

/-- The indicators of the values of a bit -/
lemma comp_ind_bit (h : HasConst F) {b : X → Fin 2} (hb : b ∈ F) : Comp F 2 (Set.range (ind b)) := by
  have h1 : ind b 1 = b := funext fun x => by unfold ind; rcases two (b x) with h' | h' <;> simp [h']
  have h0 : ind b 0 = fun x => 1 + b x := funext fun x => by unfold ind; rcases two (b x) with h' | h' <;> simp [h']
  refine ((Comp.add h (.var h.2) (.var hb)).union (Comp.var hb)).mono subset_rfl (by norm_num) ?_
  rintro _ ⟨κ, rfl⟩
  rcases two κ with rfl | rfl
  · rw [h0]; exact .inl rfl
  · rw [h1]; exact .inr rfl

/-- The indicators of the values of a pair -/
lemma comp_ind_pair (h : HasConst F) {K₁ K₂ : Type*} [Fintype K₁] [Fintype K₂] [DecidableEq K₁] [DecidableEq K₂] {f₁ : X → K₁} {f₂ : X → K₂}
    (h₁ : Comp F k (Set.range (ind f₁))) (h₂ : Comp F k' (Set.range (ind f₂))) :
    Comp F (k + k' + Fintype.card (K₁ × K₂)) (Set.range (ind fun x => (f₁ x, f₂ x))) := by
  have h3 := (h₁.union h₂).trans (Comp.range (F := F ∪ (Set.range (ind f₁) ∪ Set.range (ind f₂))) (k := 1)
    (f := fun κ : K₁ × K₂ => fun x => ind f₁ κ.1 x * ind f₂ κ.2 x) fun κ =>
      step_mul (h.mono Set.subset_union_left) (.inr (.inl ⟨κ.1, rfl⟩)) (.inr (.inr ⟨κ.2, rfl⟩)))
  refine h3.mono subset_rfl (by rw [mul_one]) ?_
  rintro _ ⟨κ, rfl⟩
  refine .inr ⟨κ, funext fun x => ?_⟩
  simp only [ind, Prod.ext_iff]
  split_ifs <;> simp_all

/-- Sums over a finite set -/
lemma comp_sum_set (h : HasConst F) {K : Type*} [DecidableEq K] (f : K → X → Fin 2) :
    ∀ S : Finset K, (∀ κ ∈ S, f κ ∈ F) → Comp F S.card {fun x => ∑ κ ∈ S, f κ x} := by
  intro S
  induction S using Finset.induction with
  | empty => intro _; simpa using Comp.var h.1
  | insert a S ha ih =>
    intro hS
    rw [Finset.card_insert_of_notMem ha]
    have h1 := ih fun κ hκ => hS κ (mem_insert_of_mem hκ)
    refine (h1.trans (Comp.step (.inr rfl) (.inl (hS a (mem_insert_self a S))) (.inl h.2))).mono subset_rfl le_rfl ?_
    rintro _ rfl
    refine .inr (Set.mem_singleton_iff.2 (funext fun x => ?_))
    rw [sum_insert ha, mul_one, add_comm]

/-- Indicators of a function of a key -/
lemma comp_ind_map (hc : HasConst F) {K K' : Type*} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K'] {f : X → K} (g : K → K')
    (h : Comp F k (Set.range (ind f))) : Comp F (k + Fintype.card K' * Fintype.card K) (Set.range (ind fun x => g (f x))) := by
  have h1 := h.trans (Comp.range (F := F ∪ Set.range (ind f)) (k := Fintype.card K)
    (f := fun κ' : K' => fun x => ∑ κ ∈ univ.filter (g · = κ'), ind f κ x) fun κ' =>
      (comp_sum_set (F := F ∪ Set.range (ind f)) (hc.mono Set.subset_union_left) (ind f) _ fun κ _ => .inr ⟨κ, rfl⟩).mono subset_rfl (card_le_univ _) subset_rfl)
  refine h1.mono subset_rfl le_rfl ?_
  rintro _ ⟨κ', rfl⟩
  refine .inr ⟨κ', funext fun x => ?_⟩
  simp only [ind]
  rw [Finset.sum_ite_eq]
  simp

end Ind

/-! ### The indicators of the classes -/

section ClsInd

variable {X : Type*} {F : Set (X → Fin 2)} {M : ℕ} (C : ℕ)

lemma eq_of_digits {x t a : ℕ} (hx : x / 2 ^ a < 2 ^ C) (ht : t < 2 ^ C) :
    x / 2 ^ a = t ↔ ∀ c < C, x / 2 ^ (a + c) % 2 = t / 2 ^ c % 2 := by
  constructor
  · rintro rfl c _; rw [pow_add, Nat.div_div_eq_div_mul]
  · intro h
    refine Nat.eq_of_testBit_eq fun c => ?_
    rcases lt_or_ge c C with hc | hc
    · rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, ← h c hc, pow_add, Nat.div_div_eq_div_mul]
    · rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right two_pos hc)),
        Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right two_pos hc))]

/-- The indicator of a size -/
lemma ind_size (l : X → Bits (Fin M)) (s : ℕ) (x : X) :
    (if (label (l x)).size = s then (1 : Fin 2) else 0) = th (label (l x)).size s + th (label (l x)).size (s + 1) := by
  unfold th; split_ifs <;> first | rfl | omega

/-- The digit of a label as a constant -/
def tbit (t c : ℕ) : Fin 2 := Fin.ofNat 2 (t / 2 ^ c)

lemma fin2_add_eq_zero (a b : Fin 2) : a + b = 0 ↔ a = b := by revert a b; decide

lemma ind_pat (l : X → Bits (Fin M)) (s t : ℕ) (ht : t < 2 ^ C) (x : X) (hs : (label (l x)).size = s) :
    (if label (l x) / 2 ^ (s - C) = t then (1 : Fin 2) else 0) =
      ∏ c ∈ range C, (1 + (tbit t c + bit (fun y => label (l y)) (s - C + c) x)) := by
  have hx : label (l x) / 2 ^ (s - C) < 2 ^ C := hs ▸ div_size_lt C _
  have e (c : ℕ) : tbit t c + bit (fun y => label (l y)) (s - C + c) x = 0 ↔ label (l x) / 2 ^ (s - C + c) % 2 = t / 2 ^ c % 2 := by
    rw [fin2_add_eq_zero, tbit, bit, Fin.ext_iff, Fin.val_ofNat, Fin.val_ofNat, eq_comm]
  rw [prod_one_add]
  by_cases h : ∀ c < C, label (l x) / 2 ^ (s - C + c) % 2 = t / 2 ^ c % 2
  · rw [ite_eq_left ((eq_of_digits C hx ht).2 h), ite_eq_left fun c hc => (e c).2 (h c hc)]
  · rw [ite_eq_right fun h' => h ((eq_of_digits C hx ht).1 h'), ite_eq_right fun h' => h fun c hc => (e c).1 (h' c hc)]

lemma const_mem (h : HasConst F) (a : Fin 2) : (fun _ : X => a) ∈ F := by
  rcases two a with rfl | rfl
  exacts [h.1, h.2]

/-- One factor of the indicator of a pattern -/
lemma comp_pat_factor (h : HasConst F) {f : X → Fin 2} (hf : f ∈ F) (a : Fin 2) : Comp F 2 {fun x => 1 + (a + f x)} :=
  (Comp.add h (.var h.2) (Comp.add h (.var (const_mem h a)) (.var hf))).mono subset_rfl (by norm_num) subset_rfl

/-- The indicator of a class of positions as a formula -/
lemma ind_clP (l : X → Bits (Fin M)) (s : Fin (M + 1)) (t : Fin (2 ^ C)) (x : X) :
    ind (fun x => clP C (l x)) (s, t) x = (th (label (l x)).size s + th (label (l x)).size (s + 1)) *
      ∏ c ∈ range C, (1 + (tbit t c + bit (fun y => label (l y)) (s - C + c) x)) := by
  rw [← ind_size]
  by_cases hs : (label (l x)).size = s
  · rw [ite_eq_left hs, one_mul, ← ind_pat C l s t t.2 x hs, ind]
    simp only [clP, Prod.ext_iff, Fin.ext_iff, hs, true_and]
  · rw [ite_eq_right hs, zero_mul, ind, ite_eq_right]
    intro h'; exact hs (congrArg Fin.val (Prod.ext_iff.1 h').1)

/-- **The indicators of the classes of positions** -/
lemma comp_clP (h : HasConst F) {l : X → Bits (Fin M)} (hl : ∀ u, (fun x => l x u) ∈ F) :
    Comp F (M * 3 + (M + 1) * 2 ^ C * (3 * C + 5)) (Set.range (ind fun x => clP C (l x))) := by
  refine (comp_th h hl).bind fun F' hF hG => ?_
  have h' := h.mono hF
  have h1 := Comp.range (F := F') (k := 3 * C + 5) (f := ind fun x => clP C (l x)) fun κ => by
    rw [show ind (fun x => clP C (l x)) κ = _ from funext (ind_clP C l κ.1 κ.2)]
    refine (Comp.mul h' (Comp.add h' (.var (hG ⟨_, rfl⟩)) (.var (hG ⟨_, rfl⟩)))
      (comp_prod h' (fun c => comp_pat_factor h' (hF (bit_label_mem h hl _)) _) C)).mono subset_rfl (by ring_nf; omega) subset_rfl
  simpa [Fintype.card_prod, Fintype.card_fin] using h1

/-- The indicator of a class of degrees as a formula -/
lemma ind_clD (l : X → Bits (Fin M)) (s : Fin (M + 1)) (b : Fin 2) (t : Fin (2 ^ C)) (x : X) :
    ind (fun x => clD C (l x)) (s, b, t) x = ((th (label (l x)).size s + th (label (l x)).size (s + 1)) *
      (1 + ((b : Fin 2) + bit (fun y => label (l y)) 0 x))) * ∏ c ∈ range C, (1 + (tbit t c + bit (fun y => label (l y)) (s - C + c) x)) := by
  have key : ∀ b y : Fin 2, 1 + (b + y) = if y = b then 1 else 0 := by decide
  have hb : (1 + ((b : Fin 2) + bit (fun y => label (l y)) 0 x)) = if label (l x) % 2 = b then 1 else 0 := by
    rw [key]
    have h1 : bit (fun y => label (l y)) 0 x = b ↔ label (l x) % 2 = b := by
      simp only [bit, pow_zero, Nat.div_one, Fin.ext_iff, Fin.val_ofNat]
    by_cases h2 : label (l x) % 2 = b
    · rw [ite_eq_left (h1.2 h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h' => h2 (h1.1 h')), ite_eq_right h2]
  rw [← ind_size, hb]
  by_cases hs : (label (l x)).size = s
  · rw [ite_eq_left hs, one_mul, ← ind_pat C l s t t.2 x hs, ind]
    simp only [clD, Prod.ext_iff, Fin.ext_iff, hs, true_and]
    by_cases h2 : label (l x) % 2 = b <;> by_cases h3 : label (l x) / 2 ^ (s - C) = t <;> simp [h2, h3]
  · rw [ite_eq_right hs, zero_mul, zero_mul, ind, ite_eq_right]
    intro h'; exact hs (congrArg Fin.val (Prod.ext_iff.1 h').1)

/-- **The indicators of the classes of degrees** -/
lemma comp_clD (h : HasConst F) {l : X → Bits (Fin M)} (hl : ∀ u, (fun x => l x u) ∈ F) :
    Comp F (M * 3 + (M + 1) * 2 * 2 ^ C * (3 * C + 8)) (Set.range (ind fun x => clD C (l x))) := by
  refine (comp_th h hl).bind fun F' hF hG => ?_
  have h' := h.mono hF
  have h1 := Comp.range (F := F') (k := 3 * C + 8) (f := ind fun x => clD C (l x)) fun κ => by
    rw [show ind (fun x => clD C (l x)) κ = _ from funext (ind_clD C l κ.1 κ.2.1 κ.2.2)]
    refine (Comp.mul h' (Comp.mul h' (Comp.add h' (.var (hG ⟨_, rfl⟩)) (.var (hG ⟨_, rfl⟩)))
      (comp_pat_factor h' (hF (bit_label_mem h hl _)) _))
      (comp_prod h' (fun c => comp_pat_factor h' (hF (bit_label_mem h hl _)) _) C)).mono subset_rfl (by ring_nf; omega) subset_rfl
  simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc] using h1

end ClsInd

end Jacobi
