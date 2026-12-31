import Jacobi.Keys6
import Jacobi.Mid6
import Jacobi.Phase6

/-!
# The registers of the circuit of Theorem 6
-/

open Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

/-! ### More rules for computations -/

section CompRules

variable {X : Type*} {F : Set (X → Fin 2)}

/-- Products of `1 + f` over a finite set -/
lemma comp_prod_one_add (h : HasConst F) {K : Type*} [DecidableEq K] (f : K → X → Fin 2) :
    ∀ S : Finset K, (∀ κ ∈ S, f κ ∈ F) → Comp F S.card {fun x => ∏ κ ∈ S, (1 + f κ x)} := by
  intro S
  induction S using Finset.induction with
  | empty => intro _; simpa using Comp.var h.2
  | insert a S ha ih =>
    intro hS
    rw [Finset.card_insert_of_notMem ha]
    have h1 := ih fun κ hκ => hS κ (mem_insert_of_mem hκ)
    refine (h1.trans (Comp.step (.inr rfl) (.inl (hS a (mem_insert_self a S))) (.inr rfl))).mono subset_rfl le_rfl ?_
    rintro _ rfl
    refine .inr (Set.mem_singleton_iff.2 (funext fun x => ?_))
    rw [prod_insert ha, add_mul, one_mul]

/-- A family of functions, each with its own number of steps -/
lemma comp_family {K : Type*} [Fintype K] (f : K → X → Fin 2) (k : K → ℕ) (hf : ∀ κ, Comp F (k κ) {f κ}) :
    Comp F (∑ κ, k κ) (Set.range f) := by
  classical
  have : ∀ S : Finset K, Comp F (∑ κ ∈ S, k κ) (f '' S) := by
    intro S
    induction S using Finset.induction with
    | empty => simpa using Comp.of_subset (F := F) (k := 0) (Set.empty_subset _)
    | insert a S ha ih =>
      rw [sum_insert ha, coe_insert, Set.image_insert_eq]
      exact ((hf a).union ih).mono subset_rfl le_rfl (by rintro _ (rfl | h); exacts [.inl rfl, .inr h])
  simpa using this univ

end CompRules

/-! ### The registers -/

namespace T6

/-- The slots of the main one-hot register: `some (s, c)` for the main part and `none` for the margin -/
abbrev TM (ιE : Type) := Option (Fin 2 × ιE)

/-- The local partners -/
abbrev TL (C₀ C : ℕ) := Fin 2 × Fin (2 * C₀ + 1) × Fin (2 ^ C)

/-- The global triples `(σ, s', t', o, b, t)`: the sign `σ`, the class `(s', t')` of positions and the class
`(m + 1 + o - s' - C₀, b, t)` of degrees -/
abbrev TG (m C₀ C : ℕ) := Fin 2 × Fin (m + 1) × Fin (2 ^ C) × Fin (2 * C₀ + 1) × Fin 2 × Fin (2 ^ C)

/-- All qubits: the data, the ancillas of Theorem 1, the one-hot registers, two flags, and the coins -/
abbrev Reg (m W C₀ C : ℕ) (ιE KQ : Type) :=
  ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ (TM ιE ⊕ (TL C₀ C ⊕ (TG m C₀ C ⊕ Fin 2)))) ⊕ (Coins m W ∅ ⊕ KQ)

section Qubits

variable {m W C₀ C : ℕ} {ιE KQ : Type}

/-- The data qubits: the digits `0, …, m` of the label and the slot `m + 1` -/
def dq (t : Fin (m + 2)) : Reg m W C₀ C ιE KQ := .inl (.inl (.inl t))
/-- The main one-hot register -/
def mq (c : TM ιE) : Reg m W C₀ C ιE KQ := .inl (.inr (.inl c))
/-- The local one-hot register -/
def lq (c : TL C₀ C) : Reg m W C₀ C ιE KQ := .inl (.inr (.inr (.inl c)))
/-- The global one-hot register -/
def gq (c : TG m C₀ C) : Reg m W C₀ C ιE KQ := .inl (.inr (.inr (.inr (.inl c))))
/-- The flags -/
def fq (c : Fin 2) : Reg m W C₀ C ιE KQ := .inl (.inr (.inr (.inr (.inr c))))
/-- The branch coin -/
def bq : Reg m W C₀ C ιE KQ := .inr (.inl (.inl ()))
/-- The coins for the phases -/
def kq (q : KQ) : Reg m W C₀ C ιE KQ := .inr (.inr q)

variable (m W C₀ C ιE KQ)

def datE : Fin (m + 2) ↪ Reg m W C₀ C ιE KQ := ⟨fun t => dq t, fun a b h => by simpa [dq] using h⟩
def omE : TM ιE ↪ Reg m W C₀ C ιE KQ := ⟨fun c => mq c, fun a b h => by simpa [mq] using h⟩
def olE : TL C₀ C ↪ Reg m W C₀ C ιE KQ := ⟨fun c => lq c, fun a b h => by simpa [lq] using h⟩
def ogE : TG m C₀ C ↪ Reg m W C₀ C ιE KQ := ⟨fun c => gq c, fun a b h => by simpa [gq] using h⟩
/-- The digits of the label -/
def loE : Fin (m + 1) ↪ Reg m W C₀ C ιE KQ := ⟨fun u => dq u.castSucc, fun a b h => by simpa [dq] using h⟩
/-- The digits `0, …, m - 1` of the label -/
def iE : Fin m ↪ Reg m W C₀ C ιE KQ := ⟨fun u => dq u.castSucc.castSucc, fun a b h => by simpa [dq] using h⟩
/-- One qubit as a register -/
def oneE (q : Reg m W C₀ C ιE KQ) : Fin 1 ↪ Reg m W C₀ C ιE KQ := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

variable {m W C₀ C ιE KQ}

/-- The input state for the label `j` and the coins `c` -/
def zst (j : Bits (Fin (m + 1))) (c : Bits (Coins m W ∅ ⊕ KQ)) : Bits (Reg m W C₀ C ιE KQ) :=
  Sum.elim (Sum.elim (Sum.elim (snoc j) 0) 0) c

/-- The digits of the label in a state -/
def jOf (y : Bits (Reg m W C₀ C ιE KQ)) : Bits (Fin (m + 1)) := fun u => y (dq u.castSucc)

/-- The digits `0, …, m - 1` of the label in a state -/
def iOf (y : Bits (Reg m W C₀ C ιE KQ)) : Bits (Fin m) := fun u => y (dq u.castSucc.castSucc)

/-- The top digit of the label in a state -/
def topOf (y : Bits (Reg m W C₀ C ιE KQ)) : Fin 2 := y (dq (Fin.last m).castSucc)

/-- The slot in a state -/
def slotOf (y : Bits (Reg m W C₀ C ιE KQ)) : Fin 2 := y (dq (Fin.last (m + 1)))

/-- The branch in a state -/
def brOf (y : Bits (Reg m W C₀ C ιE KQ)) : Fin 2 := y bq

lemma jOf_zst (j : Bits (Fin (m + 1))) (c : Bits (Coins m W ∅ ⊕ KQ)) : jOf (zst (C₀ := C₀) (C := C) (ιE := ιE) j c) = j :=
  funext fun u => snoc_castSucc j u

end Qubits

/-! ### Functions of the state that serve as controls -/

section Fns

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

local notation "Z" => Reg m W C₀ C ιE KQ

/-- `[OM = 0]` -/
def omz (y : Bits Z) : Fin 2 := ∏ c, (1 + y (mq c))
/-- The main register holds a main slot -/
def mainOf (y : Bits Z) : Fin 2 := ∑ c : Fin 2 × ιE, y (mq (some c))
/-- The sign slot `s` of the main slot -/
def sOM (y : Bits Z) : Fin 2 := ∑ c : ιE, y (mq (some (1, c)))
/-- `[OG ≠ 0]` -/
def ogn (y : Bits Z) : Fin 2 := ∑ g, y (gq g)
/-- `[lo = 0]` -/
def loz (y : Bits Z) : Fin 2 := ∏ u : Fin (m + 1), (1 + y (dq u.castSucc))
/-- The number of phase coins `1` -/
def wN (y : Bits Z) : ℕ := ∑ q, (y (kq q)).val
/-- The last digit of the number of phase coins `1` -/
def w0 (y : Bits Z) : Fin 2 := Fin.ofNat 2 (wN y)
/-- The next digit of the number of phase coins `1` -/
def w1 (y : Bits Z) : Fin 2 := Fin.ofNat 2 (wN y / 2)

lemma comp_omz : Comp (wires Z) (Fintype.card (TM ιE)) {omz (m := m) (W := W) (C₀ := C₀) (C := C) (KQ := KQ)} :=
  comp_prod_one_add (wires_const _) (fun c (y : Bits Z) => y (mq c)) univ (fun _ _ => wire _)

lemma comp_mainOf : Comp (wires Z) (Fintype.card (Fin 2 × ιE)) {mainOf (m := m) (W := W) (C₀ := C₀) (C := C) (KQ := KQ)} :=
  comp_sum_set (wires_const _) (fun c (y : Bits Z) => y (mq (some c))) univ (fun _ _ => wire _)

lemma comp_sOM : Comp (wires Z) (Fintype.card ιE) {sOM (m := m) (W := W) (C₀ := C₀) (C := C) (KQ := KQ)} :=
  comp_sum_set (wires_const _) (fun c (y : Bits Z) => y (mq (some (1, c)))) univ (fun _ _ => wire _)

lemma comp_ogn : Comp (wires Z) (Fintype.card (TG m C₀ C)) {ogn (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)} :=
  comp_sum_set (wires_const _) (fun g (y : Bits Z) => y (gq g)) univ (fun _ _ => wire _)

lemma comp_loz : Comp (wires Z) (m + 1) {loz (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ)} := by
  have := comp_prod_one_add (wires_const Z) (fun u (y : Bits Z) => y (dq (Fin.castSucc u))) univ (fun _ _ => wire _)
  rw [card_univ, Fintype.card_fin] at this
  exact this

/-- The digits of a running count -/
lemma count_step (S : ℕ) (b : Fin 2) :
    (Fin.ofNat 2 (S + b.val) : Fin 2) = Fin.ofNat 2 S + b ∧
      (Fin.ofNat 2 ((S + b.val) / 2) : Fin 2) = Fin.ofNat 2 (S / 2) + Fin.ofNat 2 S * b := by
  rcases two b with rfl | rfl
  · simp
  · constructor
    · ext; simp [Fin.val_add]
    · ext; simp only [Fin.val_add, Fin.val_mul, Fin.val_ofNat, Fin.val_one]; omega

lemma comp_w : Comp (wires Z) (2 * Fintype.card KQ + 2)
    {w0 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE) (KQ := KQ), w1 (m := m) (W := W) (C₀ := C₀) (C := C) (ιE := ιE)} := by
  set e := (Fintype.equivFin KQ).symm
  set M := Fintype.card KQ
  set S : ℕ → Bits Z → ℕ := fun j y => ∑ i ∈ range j, if h : i < M then (y (kq (e ⟨i, h⟩))).val else 0
  set f : ℕ → Bits Z → Fin 2 := fun i y => if i % 2 = 0 then Fin.ofNat 2 (S (i / 2) y) else Fin.ofNat 2 (S (i / 2) y / 2)
  have h := wires_const Z
  have hl := Comp.loop (F := wires Z) (k := 1) (f := f) (2 * M + 2) fun i hi G hG hG' => by
    obtain ⟨j, rfl | rfl⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := ⟨i / 2, by omega⟩
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show f (2 * 0) = fun _ => 0 from funext fun y => by simp [f, S]]; exact (Comp.var (hG h.1)).mono subset_rfl (by omega) subset_rfl
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hjM : j < M := by omega
        rw [show f (2 * (j + 1)) = fun y => f (2 * j) y + (y (kq (e ⟨j, hjM⟩))) * 1 from funext fun y => by
          simp only [f, S, show 2 * (j + 1) % 2 = 0 by omega, show 2 * j % 2 = 0 by omega, ite_true, show 2 * (j + 1) / 2 = j + 1 by omega,
            show 2 * j / 2 = j by omega, sum_range_succ, dite_eq_left hjM, mul_one]
          exact (count_step _ _).1]
        exact Comp.step (hG' _ (by omega)) (hG (wire _)) (hG h.2)
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [show f (2 * 0 + 1) = fun _ => 0 from funext fun y => by simp [f, S]]; exact (Comp.var (hG h.1)).mono subset_rfl (by omega) subset_rfl
      · obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
        have hjM : j < M := by omega
        rw [show f (2 * (j + 1) + 1) = fun y => f (2 * j + 1) y + f (2 * j) y * (y (kq (e ⟨j, hjM⟩))) from funext fun y => by
          simp only [f, S, show (2 * (j + 1) + 1) % 2 = 1 by omega, show (2 * j + 1) % 2 = 1 by omega, show 2 * j % 2 = 0 by omega,
            show (2 * (j + 1) + 1) / 2 = j + 1 by omega, show (2 * j + 1) / 2 = j by omega, show 2 * j / 2 = j by omega,
            one_ne_zero, ite_false, ite_true, sum_range_succ, dite_eq_left hjM]
          exact (count_step _ _).2]
        exact Comp.step (hG' _ (by omega)) (hG' _ (by omega)) (hG (wire _))
  have hS (y : Bits Z) : S M y = wN y := by
    simp only [S, wN]
    rw [← Fin.sum_univ_eq_sum_range (fun i => if h : i < M then (y (kq (e ⟨i, h⟩))).val else 0) M]
    simp only [Fin.is_lt, dite_true, Fin.eta]
    exact e.sum_comp fun q => (y (kq q)).val
  refine hl.mono subset_rfl (by omega) ?_
  rintro _ (rfl | rfl)
  · exact ⟨2 * M, by omega, funext fun y => by simp [f, w0, hS]⟩
  · exact ⟨2 * M + 1, by omega, funext fun y => by simp [f, w1, show (2 * M + 1) / 2 = M by omega, hS]⟩

end Fns

end T6

end Jacobi
