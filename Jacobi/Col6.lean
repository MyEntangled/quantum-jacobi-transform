import Jacobi.Right6

/-!
# The column of the circuit on the side of the positions (Theorem 6)

The states of the registers are written by their parts with `mkS`. On the input with the label `j` and the coins `c`, the
circuit `U_R` does nothing in the branch `1`. In the branch `0`, it gives the main part (the main one-hot register at a
slot, with the slot qubit set) and the rest (the global one-hot register at a triple, with all digits of the label in a
uniform superposition). All other parts with the flag `0` vanish.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

namespace T6

/-! ### Rows of layers whose controls vanish -/

section Rows

variable {Z R : Type*} [Fintype Z] [DecidableEq Z]

lemma xor_row0 {d : R ↪ Z} {F : R → Bits Z → Fin 2} {K B : Matrix (Bits Z) (Bits Z) ℂ} {y z : Bits Z}
    (hK : (K * B) y z = B (upd d (fun t => y (d t) + F t y) y) z) (h : ∀ t, F t y = 0) : (K * B) y z = B y z := by
  rw [hK]; simp only [h, add_zero]; exact congrArg (B · z) (upd_self d y)

lemma had_row0 {s : ℕ} {A : unitaryGroup (Fin 2) ℂ} {d : Fin s ↪ Z} {F : Fin s → Bits Z → Fin 2} {K B : Matrix (Bits Z) (Bits Z) ℂ}
    {y z : Bits Z} (hK : (K * B) y z = ∑ v : Bits (Fin s), (∏ t, cond A (F t y) (y (d t)) (v t)) * B (upd d v y) z)
    (h : ∀ t, F t y = 0) : (K * B) y z = B y z := by
  rw [hK]; simp only [h]; exact sum_had_zero d B y z

lemma ohT_ne_zero {T : Type*} [DecidableEq T] (c : T) : ohT c ≠ 0 := fun h => by simpa using congrFun h c

lemma ohT_inj {T : Type*} [DecidableEq T] {c c' : T} : ohT c = ohT c' ↔ c = c' :=
  ⟨fun h => by by_contra h'; simpa [Pi.single_apply, h'] using congrFun h c, fun h => h ▸ rfl⟩

variable {T K' : Type*} [Fintype T] [DecidableEq T] {o : T ↪ Z} {key : Bits Z → K'} {v : K' → T → ℝ} {U B : Matrix (Bits Z) (Bits Z) ℂ}
  {z : Bits Z}

lemma oh_row_zero (hU : (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
      ((∑ c, if y ∘ o = ohT c then (v (key y) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) else 0) *
        B (upd o 0 y) z)
    (hB : ∀ x, B x z ≠ 0 → x ∘ o = 0) {y : Bits Z} (hy : y ∘ o = 0) : (U * B) y z = (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) * B y z := by
  have h1 : upd o 0 y = y := by rw [← hy]; exact upd_self o y
  rw [hU hB y, hy, h1]
  simp [fun c => (ohT_ne_zero c).symm]

lemma oh_row_ohT (hU : (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
      ((∑ c, if y ∘ o = ohT c then (v (key y) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) else 0) *
        B (upd o 0 y) z)
    (hB : ∀ x, B x z ≠ 0 → x ∘ o = 0) {y : Bits Z} {c₀ : T} (hy : y ∘ o = ohT c₀) :
    (U * B) y z = (v (key y) c₀ : ℂ) * B (upd o 0 y) z := by
  rw [hU hB y, hy]
  simp [ohT_inj]

end Rows

/-! ### States by their parts -/

section St

variable {m W C₀ C : ℕ} {ιE KQ : Type}

/-- A state from its parts: the digits `i` of the position, the top digit `t`, the slot `s`, the ancillas `a` of
Theorem 1, the one-hot registers `o`, `p`, `g`, the flags `f₀`, `f₁` and the coins `c` -/
def mkS (i : Bits (Fin m)) (t s : Fin 2) (a : Bits (Fin (m + 1))) (o : Bits (TM ιE)) (p : Bits (TL C₀ C)) (g : Bits (TG m C₀ C))
    (f₀ f₁ : Fin 2) (c : Bits (Coins m W ∅ ⊕ KQ)) : Bits (Reg m W C₀ C ιE KQ) :=
  Sum.elim (Sum.elim (Sum.elim (Fin.snoc (Fin.snoc i t) s) a) (Sum.elim o (Sum.elim p (Sum.elim g ![f₀, f₁])))) c

variable {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

@[simp] lemma mkS_i (u : Fin m) : mkS i t s a o p g f₀ f₁ c (dq u.castSucc.castSucc) = i u := by simp [mkS, dq]

@[simp] lemma mkS_i' (u : Fin m) : mkS i t s a o p g f₀ f₁ c (.inl (.inl (.inl u.castSucc.castSucc))) = i u := mkS_i u
@[simp] lemma mkS_t : mkS i t s a o p g f₀ f₁ c (dq (Fin.last m).castSucc) = t := by simp [mkS, dq]
@[simp] lemma mkS_s : mkS i t s a o p g f₀ f₁ c (dq (Fin.last (m + 1))) = s := by simp [mkS, dq]
@[simp] lemma mkS_a (u : Fin (m + 1)) : mkS i t s a o p g f₀ f₁ c (.inl (.inl (.inr u))) = a u := rfl
@[simp] lemma mkS_o (x : TM ιE) : mkS i t s a o p g f₀ f₁ c (mq x) = o x := rfl
@[simp] lemma mkS_p (x : TL C₀ C) : mkS i t s a o p g f₀ f₁ c (lq x) = p x := rfl
@[simp] lemma mkS_g (x : TG m C₀ C) : mkS i t s a o p g f₀ f₁ c (gq x) = g x := rfl
@[simp] lemma mkS_f0 : mkS i t s a o p g f₀ f₁ c (fq 0) = f₀ := rfl
@[simp] lemma mkS_f1 : mkS i t s a o p g f₀ f₁ c (fq 1) = f₁ := rfl
@[simp] lemma mkS_c (q : Coins m W ∅ ⊕ KQ) : mkS i t s a o p g f₀ f₁ c (.inr q) = c q := rfl

/-- Every state is written by its parts. -/
lemma mkS_eta (y : Bits (Reg m W C₀ C ιE KQ)) : y = mkS (iOf y) (topOf y) (slotOf y) (fun u => y (.inl (.inl (.inr u))))
    (fun x => y (mq x)) (fun x => y (lq x)) (fun x => y (gq x)) (y (fq 0)) (y (fq 1)) (fun q => y (.inr q)) := by
  funext q
  rcases q with (((d | u) | (x | x | x | f)) | q)
  · induction d using Fin.lastCases with
    | last => simp [mkS, dq, slotOf]
    | cast d =>
      induction d using Fin.lastCases with
      | last => simp [mkS, dq, topOf]
      | cast u => simp [mkS, dq, iOf]
  · rfl
  · rfl
  · rfl
  · rfl
  · fin_cases f <;> rfl
  · rfl

lemma mkS_inj {i' : Bits (Fin m)} {t' s' : Fin 2} {a' : Bits (Fin (m + 1))} {o' : Bits (TM ιE)} {p' : Bits (TL C₀ C)}
    {g' : Bits (TG m C₀ C)} {f₀' f₁' : Fin 2} {c' : Bits (Coins m W ∅ ⊕ KQ)} :
    mkS i t s a o p g f₀ f₁ c = mkS i' t' s' a' o' p' g' f₀' f₁' c' ↔
      i = i' ∧ t = t' ∧ s = s' ∧ a = a' ∧ o = o' ∧ p = p' ∧ g = g' ∧ f₀ = f₀' ∧ f₁ = f₁' ∧ c = c' := by
  constructor
  · intro h
    refine ⟨funext fun u => ?_, ?_, ?_, funext fun u => ?_, funext fun x => ?_, funext fun x => ?_, funext fun x => ?_, ?_, ?_,
      funext fun q => ?_⟩
    · simpa using congrFun h (dq u.castSucc.castSucc)
    · simpa using congrFun h (dq (Fin.last m).castSucc)
    · simpa using congrFun h (dq (Fin.last (m + 1)))
    · simpa using congrFun h (.inl (.inl (.inr u)))
    · simpa using congrFun h (mq x)
    · simpa using congrFun h (lq x)
    · simpa using congrFun h (gq x)
    · simpa using congrFun h (fq 0)
    · simpa using congrFun h (fq 1)
    · simpa using congrFun h (.inr q)
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

lemma mkS_eq_iff (y : Bits (Reg m W C₀ C ιE KQ)) : y = mkS i t s a o p g f₀ f₁ c ↔ iOf y = i ∧ topOf y = t ∧ slotOf y = s ∧
    (fun u => y (.inl (.inl (.inr u)))) = a ∧ (fun x => y (mq x)) = o ∧ (fun x => y (lq x)) = p ∧ (fun x => y (gq x)) = g ∧
      y (fq 0) = f₀ ∧ y (fq 1) = f₁ ∧ (fun q => y (.inr q)) = c := by
  conv_lhs => rw [mkS_eta y]
  exact mkS_inj

section Upd

attribute [local simp] upd_ne upd_mk upd_one last_ne_castSucc iE loE omE olE ogE oneE dq mq lq gq fq iOf topOf slotOf topQ slotQ

macro "updS" : tactic => `(tactic| (rw [mkS_eq_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (try funext) <;> simp [mkS]))

@[simp] lemma upd_loE_mkS (v : Bits (Fin (m + 1))) : upd (loE m W C₀ C ιE KQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS (fun u => v u.castSucc) (v (Fin.last m)) s a o p g f₀ f₁ c := by updS

@[simp] lemma upd_iE_mkS (v : Bits (Fin m)) : upd (iE m W C₀ C ιE KQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS v t s a o p g f₀ f₁ c := by updS

@[simp] lemma upd_top_mkS (v : Bits (Fin 1)) : upd (oneE m W C₀ C ιE KQ topQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS i (v 0) s a o p g f₀ f₁ c := by updS

@[simp] lemma upd_slot_mkS (v : Bits (Fin 1)) : upd (oneE m W C₀ C ιE KQ slotQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS i t (v 0) a o p g f₀ f₁ c := by updS

@[simp] lemma upd_omE_mkS (v : Bits (TM ιE)) : upd (omE m W C₀ C ιE KQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS i t s a v p g f₀ f₁ c := by updS

@[simp] lemma upd_olE_mkS (v : Bits (TL C₀ C)) : upd (olE m W C₀ C ιE KQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS i t s a o v g f₀ f₁ c := by updS

@[simp] lemma upd_ogE_mkS (v : Bits (TG m C₀ C)) : upd (ogE m W C₀ C ιE KQ) v (mkS i t s a o p g f₀ f₁ c) =
    mkS i t s a o p v f₀ f₁ c := by updS

@[simp] lemma upd_f0_mkS (v : Bits (Fin 1)) : upd (oneE m W C₀ C ιE KQ (fq 0)) v (mkS i t s a o p g f₀ f₁ c) =
    mkS i t s a o p g (v 0) f₁ c := by updS

end Upd

/-! ### Parts of states seen through the embeddings -/

@[simp] lemma mkS_loE (u : Fin (m + 1)) : mkS i t s a o p g f₀ f₁ c (loE m W C₀ C ιE KQ u) = (Fin.snoc i t : Bits (Fin (m + 1))) u := by
  simp [mkS, loE, dq]
@[simp] lemma mkS_iE (u : Fin m) : mkS i t s a o p g f₀ f₁ c (iE m W C₀ C ιE KQ u) = i u := mkS_i u
@[simp] lemma mkS_omE (x : TM ιE) : mkS i t s a o p g f₀ f₁ c (omE m W C₀ C ιE KQ x) = o x := rfl
@[simp] lemma mkS_olE (x : TL C₀ C) : mkS i t s a o p g f₀ f₁ c (olE m W C₀ C ιE KQ x) = p x := rfl
@[simp] lemma mkS_ogE (x : TG m C₀ C) : mkS i t s a o p g f₀ f₁ c (ogE m W C₀ C ιE KQ x) = g x := rfl
@[simp] lemma mkS_oneE (q : Reg m W C₀ C ιE KQ) (u : Fin 1) : mkS i t s a o p g f₀ f₁ c (oneE m W C₀ C ιE KQ q u) = mkS i t s a o p g f₀ f₁ c q := rfl
@[simp] lemma mkS_topQ : mkS i t s a o p g f₀ f₁ c topQ = t := mkS_t
@[simp] lemma mkS_slotQ : mkS i t s a o p g f₀ f₁ c slotQ = s := mkS_s
@[simp] lemma mkS_comp_omE : mkS i t s a o p g f₀ f₁ c ∘ omE m W C₀ C ιE KQ = o := rfl
@[simp] lemma mkS_comp_olE : mkS i t s a o p g f₀ f₁ c ∘ olE m W C₀ C ιE KQ = p := rfl
@[simp] lemma mkS_comp_ogE : mkS i t s a o p g f₀ f₁ c ∘ ogE m W C₀ C ιE KQ = g := rfl

/-! ### The functions of states on states by their parts -/

@[simp] lemma iOf_mkS : iOf (mkS i t s a o p g f₀ f₁ c) = i := funext mkS_i
@[simp] lemma topOf_mkS : topOf (mkS i t s a o p g f₀ f₁ c) = t := mkS_t
@[simp] lemma slotOf_mkS : slotOf (mkS i t s a o p g f₀ f₁ c) = s := mkS_s
@[simp] lemma jOf_mkS : jOf (mkS i t s a o p g f₀ f₁ c) = (Fin.snoc i t : Bits (Fin (m + 1))) := funext fun u => mkS_loE (W := W) u
@[simp] lemma brOf_mkS : brOf (mkS i t s a o p g f₀ f₁ c) = c (.inl (.inl ())) := rfl

end St

/-! ### Values of the controls on states by their parts -/

section Vals

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
variable {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

lemma unf_snoc : unf (Fin.snoc i t : Bits (Fin (m + 1))) = fun u => i u + t := funext fun u => by simp [unf]

lemma omz_mkS : omz (mkS i t s a o p g f₀ f₁ c) = ∏ x, (1 + o x) := rfl
@[simp] lemma mainOf_mkS : mainOf (mkS i t s a o p g f₀ f₁ c) = ∑ x : Fin 2 × ιE, o (some x) := rfl
@[simp] lemma sOM_mkS : sOM (mkS i t s a o p g f₀ f₁ c) = ∑ x : ιE, o (some (1, x)) := rfl
@[simp] lemma ogn_mkS : ogn (mkS i t s a o p g f₀ f₁ c) = ∑ x, g x := rfl
@[simp] lemma loz_mkS : loz (mkS i t s a o p g f₀ f₁ c) = (∏ u, (1 + i u)) * (1 + t) := by
  simp only [loz, Fin.prod_univ_castSucc, mkS_i, mkS_t]
@[simp] lemma w0_mkS : w0 (mkS i t s a o p g f₀ f₁ c) = Fin.ofNat 2 (∑ q, (c (.inr q)).val) := rfl
@[simp] lemma ctl0_mkS : ctl0 (mkS i t s a o p g f₀ f₁ c) = (1 + c (.inl (.inl ()))) * omz (mkS i t s a o p g f₀ f₁ c) := rfl
@[simp] lemma keyR1_mkS : keyR1 (mkS i t s a o p g f₀ f₁ c) = (c (.inl (.inl ())), t, clP C (fun u => i u + t)) := by
  simp [keyR1, unf_snoc]
@[simp] lemma keyR4_mkS : keyR4 (mkS i t s a o p g f₀ f₁ c) = (c (.inl (.inl ())), omz (mkS i t s a o p g f₀ f₁ c), t, clP C i) := by
  simp [keyR4]
@[simp] lemma keyRP_mkS : keyRP (mkS i t s a o p g f₀ f₁ c) = (t, clP C i) := by simp [keyRP]

lemma prod_one_add_zero {T : Type*} [Fintype T] : ∏ x : T, (1 + (0 : Bits T) x) = 1 := by simp

open Fin.CommRing in
lemma prod_one_add_ohT {T : Type*} [Fintype T] [DecidableEq T] (c₀ : T) : ∏ x : T, (1 + ohT c₀ x) = 0 :=
  prod_eq_zero (f := fun x => 1 + ohT c₀ x) (mem_univ c₀) (by rw [show ohT c₀ c₀ = 1 from Pi.single_eq_same c₀ 1]; rfl)

lemma sum_ohT {T : Type*} [Fintype T] [DecidableEq T] (c₀ : T) : ∑ x : T, ohT c₀ x = 1 := by simp

lemma sum_mul_ohT {T : Type*} [DecidableEq T] (S : Finset T) (f : T → Fin 2) (c₀ : T) :
    ∑ x ∈ S, f x * ohT c₀ x = if c₀ ∈ S then f c₀ else 0 := by
  simp [Pi.single_apply]

lemma sum_ohT_mul' {T : Type*} [Fintype T] [DecidableEq T] (f : T → Fin 2) (c₀ : T) : ∑ x : T, ohT c₀ x * f x = f c₀ := by
  simp [Pi.single_apply]

open Fin.CommRing in
lemma prod_one_add_eq {T : Type*} [Fintype T] [DecidableEq T] (v : Bits T) : ∏ x, (1 + v x) = if v = 0 then 1 else 0 := by
  split_ifs with h
  · simp [h]
  · obtain ⟨x, hx⟩ := Function.ne_iff.1 h
    have : v x = 1 := by rcases two (v x) with h' | h' <;> simp_all
    exact prod_eq_zero (mem_univ x) (by rw [this]; rfl)

@[simp] lemma add_add_self2 (a b : Fin 2) : a + b + b = a := by rw [add_assoc, two_add, add_zero]

lemma loz_snoc {m : ℕ} (v : Bits (Fin (m + 1))) :
    (∏ u : Fin m, (1 + v u.castSucc)) * (1 + v (Fin.last m)) = if v = 0 then 1 else 0 := by
  rw [← Fin.prod_univ_castSucc (f := fun u => 1 + v u)]
  exact prod_one_add_eq v

lemma add_eq_iff2 (a b c : Fin 2) : a + b = c ↔ a = c + b := by fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- The digits of a position above its free digits are those of its class. -/
lemma bit_clP {M : ℕ} (x : Bits (Fin M)) (u : Fin M) (hu : (clP C x).1.val ≤ u + C) :
    x u = Fin.ofNat 2 ((clP C x).2.val * 2 ^ ((clP C x).1.val - C) / 2 ^ (u : ℕ)) := by
  apply Fin.ext
  rw [Fin.val_ofNat, digit_label x u]
  simp only [clP] at hu ⊢
  have hk : (label x).size - C ≤ u := by omega
  congr 1
  rw [show (2 : ℕ) ^ (u : ℕ) = 2 ^ ((label x).size - C) * 2 ^ ((u : ℕ) - ((label x).size - C)) by rw [← pow_add]; congr 1; omega,
    ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (by positivity)]

end Vals

/-! ### The partial products of the layers -/

section Parts

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
variable {A : unitaryGroup (Fin 2) ℂ} {aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ}
  {wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ} {sg : Bits (Reg m W C₀ C ιE KQ) → ℕ}

namespace RL

def P2 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L2 * R.L1
def P3 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L3 * R.P2
def P4 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L4 * R.P3
def P5 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L5 * R.P4
def P6 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L6 * R.P5
def P7 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L7 * R.P6
def P8 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L8 * R.P7
def P9 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L9 * R.P8
def P10 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L10 * R.P9
def P11 (R : RL m W C₀ C ιE KQ A aR wR sg) := R.L11 * R.P10

lemma circ_eq (R : RL m W C₀ C ιE KQ A aR wR sg) : R.circ = R.L12 * R.P11 := rfl

lemma only_P3 (R : RL m W C₀ C ιE KQ A aR wR sg) :
    Only (Set.range (datE m W C₀ C ιE KQ) ∪ Set.range (omE m W C₀ C ιE KQ)) R.P3 :=
  (R.o3.mono (by rintro _ ⟨u, rfl⟩; exact .inl ⟨(Fin.last m).castSucc, rfl⟩)).mul
    ((R.o2.mono (by rintro _ ⟨u, rfl⟩; exact .inl ⟨u.castSucc.castSucc, rfl⟩)).mul (R.o1.mono (by rintro _ ⟨u, rfl⟩; exact .inr ⟨u, rfl⟩)))

lemma only_P4 (R : RL m W C₀ C ιE KQ A aR wR sg) :
    Only (Set.range (datE m W C₀ C ιE KQ) ∪ Set.range (omE m W C₀ C ιE KQ) ∪ Set.range (olE m W C₀ C ιE KQ)) R.P4 :=
  (R.o4.mono (by rintro _ ⟨u, rfl⟩; exact .inr ⟨u, rfl⟩)).mul (R.only_P3.mono Set.subset_union_left)

lemma only_P8 (R : RL m W C₀ C ιE KQ A aR wR sg) :
    Only (Set.range (datE m W C₀ C ιE KQ) ∪ Set.range (omE m W C₀ C ιE KQ) ∪ Set.range (olE m W C₀ C ιE KQ) ∪
      Set.range (ogE m W C₀ C ιE KQ)) R.P8 :=
  (R.o8.mono (by rintro _ ⟨u, rfl⟩; exact .inl (.inl (.inl ⟨u.castSucc.castSucc, rfl⟩)))).mul
    ((R.o7.mono (by rintro _ ⟨u, rfl⟩; exact .inl (.inl (.inl ⟨u.castSucc, rfl⟩)))).mul
      ((R.o6.mono (by rintro _ ⟨u, rfl⟩; exact .inl (.inr ⟨u, rfl⟩))).mul
        ((R.o5.mono (by rintro _ ⟨u, rfl⟩; exact .inr ⟨u, rfl⟩)).mul (R.only_P4.mono Set.subset_union_left))))

/-! #### One layer at a time, on states by their parts -/

variable (R : RL m W C₀ C ιE KQ A aR wR sg) {z : Bits (Reg m W C₀ C ιE KQ)}
  {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

lemma circ_eq_P11 {y : Bits (Reg m W C₀ C ιE KQ)} (h : sg y = 0) : R.circ y z = R.P11 y z := by
  rw [circ_eq, R.r12, h, pow_zero, one_mul]

lemma P11_eq : R.P11 (mkS i t s a o p g f₀ f₁ c) z =
    R.P10 (mkS i t (s + F10 0 (mkS i t s a o p g f₀ f₁ c)) a o p g f₀ f₁ c) z := by
  rw [P11, R.r11]; simp

lemma P10_pass (h : ∑ x, g x = 0) : R.P10 (mkS i t s a o p g f₀ f₁ c) z = R.P9 (mkS i t s a o p g f₀ f₁ c) z :=
  had_row0 (R.r10 _ _ _) fun _ => by simpa [F9] using h

lemma P10_eq (h : ∑ x, g x = 1) : R.P10 (mkS i t s a o p g f₀ f₁ c) z = ∑ v : Bits (Fin (m + 1)),
    (∏ u, cond A 1 ((Fin.snoc i t : Bits (Fin (m + 1))) u) (v u)) * R.P9 (mkS (fun u => v u.castSucc) (v (Fin.last m)) s a o p g f₀ f₁ c) z := by
  rw [P10, R.r10]; simp [F9, h]

lemma P9_eq : R.P9 (mkS i t s a o p g f₀ f₁ c) z = R.P8 (mkS i t s a o p g (f₀ + F8 0 (mkS i t s a o p g f₀ f₁ c)) f₁ c) z := by
  rw [P9, R.r9]; simp

lemma P8_eq : R.P8 (mkS i t s a o p g f₀ f₁ c) z = ∑ v : Bits (Fin m),
    (∏ u, cond A (F7 u (mkS i t s a o p g f₀ f₁ c)) (i u) (v u)) * R.P7 (mkS v t s a o p g f₀ f₁ c) z := by
  rw [P8, R.r8]; simp

lemma P8_pass (h : ∀ u, F7 u (mkS i t s a o p g f₀ f₁ c) = 0) : R.P8 (mkS i t s a o p g f₀ f₁ c) z = R.P7 (mkS i t s a o p g f₀ f₁ c) z :=
  had_row0 (R.r8 _ _ _) h

lemma P7_eq : R.P7 (mkS i t s a o p g f₀ f₁ c) z = R.P6 (mkS (fun u => i u + F6 u.castSucc (mkS i t s a o p g f₀ f₁ c))
    (t + F6 (Fin.last m) (mkS i t s a o p g f₀ f₁ c)) s a o p g f₀ f₁ c) z := by
  rw [P7, R.r7]; simp

lemma P6_eq : R.P6 (mkS i t s a o p g f₀ f₁ c) z = R.P5 (mkS i t s a o (fun d => p d + F5b d (mkS i t s a o p g f₀ f₁ c)) g f₀ f₁ c) z := by
  rw [P6, R.r6]; simp

lemma P5_eq : R.P5 (mkS i t s a o p g f₀ f₁ c) z = R.P4 (mkS i t s a o p (fun x => g x + F5a x (mkS i t s a o p g f₀ f₁ c)) f₀ f₁ c) z := by
  rw [P5, R.r5]; simp

lemma P4_zero (hz : z ∘ olE m W C₀ C ιE KQ = 0) : R.P4 (mkS i t s a o 0 g f₀ f₁ c) z =
    (√(1 - ∑ d, wR (keyR4 (mkS i t s a o 0 g f₀ f₁ c)) d ^ 2) : ℂ) * R.P3 (mkS i t s a o 0 g f₀ f₁ c) z :=
  oh_row_zero (R.r4 _ _) (fun x hx => by
    have := R.only_P3 x z hx
    funext d
    rw [Function.comp_apply, this _ (by simp [datE, omE, olE, dq, mq, lq]), ← Function.comp_apply (f := z), hz]) (by simp)

lemma P4_ohT (hz : z ∘ olE m W C₀ C ιE KQ = 0) (d : TL C₀ C) : R.P4 (mkS i t s a o (ohT d) g f₀ f₁ c) z =
    (wR (keyR4 (mkS i t s a o (ohT d) g f₀ f₁ c)) d : ℂ) * R.P3 (mkS i t s a o 0 g f₀ f₁ c) z := by
  rw [P4, oh_row_ohT (c₀ := d) (R.r4 _ _) (fun x hx => by
    have := R.only_P3 x z hx
    funext d
    rw [Function.comp_apply, this _ (by simp [datE, omE, olE, dq, mq, lq]), ← Function.comp_apply (f := z), hz]) (by simp)]
  simp

lemma P3_eq : R.P3 (mkS i t s a o p g f₀ f₁ c) z = ∑ v : Bits (Fin 1),
    cond A (F3 0 (mkS i t s a o p g f₀ f₁ c)) t (v 0) * R.P2 (mkS i (v 0) s a o p g f₀ f₁ c) z := by
  rw [P3, R.r3]; simp

lemma P3_pass (h : ctl0 (mkS i t s a o p g f₀ f₁ c) = 0) : R.P3 (mkS i t s a o p g f₀ f₁ c) z = R.P2 (mkS i t s a o p g f₀ f₁ c) z :=
  had_row0 (R.r3 _ _ _) fun _ => h

lemma P2_eq : R.P2 (mkS i t s a o p g f₀ f₁ c) z = R.L1 (mkS (fun u => i u + F2 u (mkS i t s a o p g f₀ f₁ c)) t s a o p g f₀ f₁ c) z := by
  rw [P2, R.r2]; simp

lemma one_col {Z : Type*} [Fintype Z] [DecidableEq Z] {z : Bits Z} {P : Bits Z → Prop} (hz : P z) :
    ∀ x, (1 : Matrix (Bits Z) (Bits Z) ℂ) x z ≠ 0 → P x := fun x hx => by
  rw [Matrix.one_apply] at hx
  by_cases h : x = z
  · exact h ▸ hz
  · exact absurd (ite_eq_right h) hx

lemma L1_zero (hz : z ∘ omE m W C₀ C ιE KQ = 0) : R.L1 (mkS i t s a 0 p g f₀ f₁ c) z =
    (√(1 - ∑ x, aR (keyR1 (mkS i t s a (0 : Bits (TM ιE)) p g f₀ f₁ c)) x ^ 2) : ℂ) * if mkS i t s a 0 p g f₀ f₁ c = z then 1 else 0 := by
  rw [← Matrix.mul_one R.L1, oh_row_zero (R.r1 1 _) (one_col hz) (by simp), Matrix.one_apply]

lemma L1_ohT (hz : z ∘ omE m W C₀ C ιE KQ = 0) (c₀ : TM ιE) : R.L1 (mkS i t s a (ohT c₀) p g f₀ f₁ c) z =
    (aR (keyR1 (mkS i t s a (ohT c₀) p g f₀ f₁ c)) c₀ : ℂ) * if mkS i t s a 0 p g f₀ f₁ c = z then 1 else 0 := by
  rw [← Matrix.mul_one R.L1, oh_row_ohT (c₀ := c₀) (R.r1 1 _) (one_col hz) (by simp), Matrix.one_apply]
  simp

end RL

end Parts

/-! ### The column of the circuit -/

section Cols

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
variable {A : unitaryGroup (Fin 2) ℂ} {aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ}
  {wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ} {sg : Bits (Reg m W C₀ C ιE KQ) → ℕ}
  (R : RL m W C₀ C ιE KQ A aR wR sg) {jl : Bits (Fin m)} {jt : Fin 2} {cz : Bits (Coins m W ∅ ⊕ KQ)}

@[simp] lemma omz_ohT {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {p : Bits (TL C₀ C)} {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2}
    {c : Bits (Coins m W ∅ ⊕ KQ)} (c₀ : TM ιE) : omz (mkS i t s a (ohT c₀) p g f₀ f₁ c) = 0 := prod_one_add_ohT c₀

@[simp] lemma omz_zero {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {p : Bits (TL C₀ C)} {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2}
    {c : Bits (Coins m W ∅ ⊕ KQ)} : omz (mkS i t s a (0 : Bits (TM ιE)) p g f₀ f₁ c) = 1 := prod_one_add_zero

/-- The slot that the main part sets -/
def slotM (c₀ : TM ιE) (c : Bits (Coins m W ∅ ⊕ KQ)) : Fin 2 :=
  ∑ x : ιE, ohT c₀ (some (1, x)) + Fin.ofNat 2 (∑ q, (c (.inr q)).val) * ∑ x : Fin 2 × ιE, ohT c₀ (some x)

lemma F10_ohT {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {p : Bits (TL C₀ C)} {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2}
    {c : Bits (Coins m W ∅ ⊕ KQ)} (c₀ : TM ιE) (u : Fin 1) : F10 u (mkS i t s a (ohT c₀) p g f₀ f₁ c) = slotM c₀ c := rfl

lemma add_eq_zero_iff2 (a b : Fin 2) : a + b = 0 ↔ a = b := by fin_cases a <;> fin_cases b <;> decide

namespace RL

/-- **The main part**: the main one-hot register at the slot `c₀`, with the slot qubit set -/
lemma circ_main (hwR0 : ∀ κ, κ.2.1 = 0 → wR κ = 0) (c₀ : TM ιE) (i : Bits (Fin m)) (t s : Fin 2) (a : Bits (Fin (m + 1)))
    (f₀ f₁ : Fin 2) (c : Bits (Coins m W ∅ ⊕ KQ)) :
    R.circ (mkS i t s a (ohT c₀) 0 0 f₀ f₁ c) (mkS jl jt 0 0 0 0 0 0 0 cz) =
      (-1) ^ sg (mkS i t s a (ohT c₀) 0 0 f₀ f₁ c) *
        if i = jl ∧ t = jt ∧ s = slotM c₀ c ∧ a = 0 ∧ f₀ = 0 ∧ f₁ = 0 ∧ c = cz then
          (aR (cz (.inl (.inl ())), jt, clP C (fun u => jl u + jt)) c₀ : ℂ) else 0 := by
  rw [circ_eq, R.r12]
  congr 1
  rw [P11_eq, P10_pass _ (by simp), P9_eq]
  simp only [F8, omz_ohT, mul_zero, zero_mul, add_zero]
  rw [P8_pass _ (fun u => by simp [F7]), P7_eq]
  simp only [F6, mkS_g, Pi.zero_apply, zero_mul, sum_const_zero, add_zero]
  rw [P6_eq]
  simp only [F5b, mkS_g, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  rw [P5_eq]
  simp only [F5a, mkS_p, Pi.zero_apply, mul_zero, add_zero]
  change R.P4 (mkS i t (s + slotM c₀ c) a (ohT c₀) 0 0 f₀ f₁ c) _ = _
  rw [P4_zero _ (by simp)]
  simp only [keyR4_mkS, omz_ohT]
  rw [hwR0 (_, 0, _, _) rfl]
  simp only [Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero, sub_zero, Real.sqrt_one,
    Complex.ofReal_one, one_mul]
  rw [P3_pass _ (by simp), P2_eq, show (fun u => i u + F2 u (mkS i t (s + slotM c₀ c) a (ohT c₀) 0 0 f₀ f₁ c)) = i from
    funext fun u => by simp [F2], L1_ohT _ (by simp)]
  simp only [mkS_inj, keyR1_mkS, add_eq_zero_iff2, true_and]
  split_ifs with h
  · obtain ⟨rfl, rfl, -, rfl, rfl, rfl, rfl⟩ := h
    simp
  · simp

/-- A part with the flag `1` is not reached. -/
lemma P8_flag {z : Bits (Reg m W C₀ C ιE KQ)} (hz : z (fq 0) = 0) {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)}
    {p : Bits (TL C₀ C)} {g : Bits (TG m C₀ C)} {f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)} : R.P8 (mkS i t s a o p g 1 f₁ c) z = 0 := by
  by_contra h
  have := R.only_P8 _ _ h (fq 0) (by simp [datE, omE, olE, ogE, dq, mq, lq, gq, fq])
  simp [hz] at this

/-- The circuit does not change the ancillas of Theorem 1, the second flag and the coins. -/
lemma circ_ne_zero {i i' : Bits (Fin m)} {t t' s s' : Fin 2} {a a' : Bits (Fin (m + 1))} {o o' : Bits (TM ιE)}
    {p p' : Bits (TL C₀ C)} {g g' : Bits (TG m C₀ C)} {f₀ f₀' f₁ f₁' : Fin 2} {c c' : Bits (Coins m W ∅ ⊕ KQ)}
    (h : R.circ (mkS i t s a o p g f₀ f₁ c) (mkS i' t' s' a' o' p' g' f₀' f₁' c') ≠ 0) : a = a' ∧ f₁ = f₁' ∧ c = c' := by
  have := R.only _ _ h
  refine ⟨funext fun u => ?_, ?_, funext fun q => ?_⟩
  · simpa using this (.inl (.inl (.inr u))) (by simp [SR, datE, omE, olE, ogE, dq, mq, lq, gq, fq])
  · simpa using this (fq 1) (by simp [SR, datE, omE, olE, ogE, dq, mq, lq, gq, fq])
  · simpa using this (.inr q) (by simp [SR, datE, omE, olE, ogE, dq, mq, lq, gq, fq])

/-- **No part without one-hot registers**: with the flag `0`, the circuit gives nothing without a main slot or a triple. -/
lemma circ_none (hsg : ∀ y, mainOf y = 0 → sg y = 0) (hb : cz (.inl (.inl ())) = 0) (i : Bits (Fin m)) (t s : Fin 2)
    (a : Bits (Fin (m + 1))) (f₁ : Fin 2) (c : Bits (Coins m W ∅ ⊕ KQ)) :
    R.circ (mkS i t s a 0 0 0 0 f₁ c) (mkS jl jt 0 0 0 0 0 0 0 cz) = 0 := by
  by_contra h
  obtain ⟨rfl, rfl, rfl⟩ := R.circ_ne_zero h
  apply h
  rw [R.circ_eq_P11 (hsg _ (by simp)), P11_eq, P10_pass _ (by simp), P9_eq]
  simp only [F8, brOf_mkS, hb, omz_zero, ogn_mkS, Pi.zero_apply, sum_const_zero, zero_mul, add_zero, mul_one, zero_add]
  exact R.P8_flag (by simp)

lemma P4_og {g₀ : TG m C₀ C} {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
    {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)} : R.P4 (mkS i t s a o p (ohT g₀) f₀ f₁ c) (mkS jl jt 0 0 0 0 0 0 0 cz) = 0 := by
  by_contra h
  have := R.only_P4 _ _ h (gq g₀) (by simp [datE, omE, olE, dq, mq, lq, gq])
  simp at this

lemma P3_rest (hb : cz (.inl (.inl ())) = 0) (w : Bits (Fin m)) (e s : Fin 2) :
    R.P3 (mkS w e s 0 0 0 0 0 0 cz) (mkS jl jt 0 0 0 0 0 0 0 cz) =
      if w = (fun u => jl u + jt) ∧ s = 0 then cond A 1 e jt * (√(1 - ∑ x, aR (0, jt, clP C (fun u => jl u + jt)) x ^ 2) : ℂ)
      else 0 := by
  rw [P3_eq]
  simp only [F3, ctl0_mkS, hb, omz_zero, add_zero, mul_one]
  simp only [P2_eq, F2, ctl0_mkS, hb, omz_zero, add_zero, mul_one, one_mul, topOf_mkS,
    L1_zero R (z := mkS jl jt 0 0 0 0 0 0 0 cz) (by simp), mkS_inj, keyR1_mkS, and_true]
  rw [Fintype.sum_eq_single (fun _ => jt) fun v hv => ?_]
  · by_cases h : w = (fun u => jl u + jt) ∧ s = 0
    · obtain ⟨rfl, rfl⟩ := h
      simp
    · rw [ite_eq_right h]
      have : ¬((fun u => w u + jt) = jl ∧ s = 0) := fun h' => h ⟨funext fun u => by rw [← h'.1, add_add_self2], h'.2⟩
      simp [this]
  · have : v 0 ≠ jt := fun h => hv (funext fun u => by fin_cases u; exact h)
    simp [this]

lemma patR_last (g : TG m C₀ C) : patR g (Fin.last m) = g.1 := by simp [patR]

lemma keyRg_dRg {g g' : TG m C₀ C} (h1 : keyRg g' = keyRg g) (h2 : dRg g' = dRg g) : g' = g := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := g
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := g'
  simp_all [keyRg, dRg]

lemma P6_rest (hb : cz (.inl (.inl ())) = 0) (w : Bits (Fin m)) (e s : Fin 2) (g : TG m C₀ C) :
    R.P6 (mkS w e s 0 0 0 (ohT g) 0 0 cz) (mkS jl jt 0 0 0 0 0 0 0 cz) =
      if (e, clP C w) = keyRg g then
        (wR (0, 1, e, clP C w) (dRg g) : ℂ) * R.P3 (mkS w e s 0 0 0 0 0 0 cz) (mkS jl jt 0 0 0 0 0 0 0 cz) else 0 := by
  rw [P6_eq]
  have hF : ∀ d, F5b d (mkS w e s 0 (0 : Bits (TM ιE)) 0 (ohT g) 0 0 cz) = if dRg g = d ∧ (e, clP C w) = keyRg g then 1 else 0 := by
    intro d
    simp only [F5b, mkS_g, sum_mul_ohT, mem_filter, mem_univ, true_and, ind, keyRP_mkS]
    split_ifs <;> simp_all
  simp only [hF, Pi.zero_apply, zero_add]
  by_cases hk : (e, clP C w) = keyRg g
  · rw [ite_eq_left hk]
    simp only [hk, and_true]
    have hp : (fun d => if dRg g = d then (1 : Fin 2) else 0) = ohT (dRg g) := funext fun d => by simp [Pi.single_apply, eq_comm]
    rw [hp, P5_eq]
    have hg : (fun x => ohT g x + F5a x (mkS w e s 0 (0 : Bits (TM ιE)) (ohT (dRg g)) (ohT g) 0 0 cz)) = 0 := funext fun x => by
      by_cases hx : x = g
      · subst hx
        simp [F5a, ind, hk]
      · have h1 : F5a x (mkS w e s 0 (0 : Bits (TM ιE)) (ohT (dRg g)) (ohT g) 0 0 cz) = 0 := by
          simp only [F5a, ind, keyRP_mkS, mkS_p, hk, Pi.single_apply]
          split_ifs with h2 h3 <;> first | rfl | exact absurd (keyRg_dRg h2.symm h3) hx
        simp [hx, h1]
    rw [hg, P4_ohT _ (by simp)]
    simp [hb, hk]
  · rw [ite_eq_right hk]
    simp only [hk, and_false, ite_false]
    rw [show (fun _ : TL C₀ C => (0 : Fin 2)) = 0 from rfl, P5_eq]
    have hg : (fun x => ohT g x + F5a x (mkS w e s 0 (0 : Bits (TM ιE)) 0 (ohT g) 0 0 cz)) = ohT g := funext fun x => by simp [F5a]
    rw [hg, P4_og]

lemma P10_rest (hA : IsHad A) (hb : cz (.inl (.inl ())) = 0) (i : Bits (Fin m)) (t s : Fin 2) (g : TG m C₀ C) :
    R.P10 (mkS i t s 0 0 0 (ohT g) 0 0 cz) (mkS jl jt 0 0 0 0 0 0 0 cz) =
      ((1 / √2 : ℝ) : ℂ) ^ (m + 1) * ∑ v : Bits (Fin m), (∏ u : Fin m, cond A (if (u : ℕ) + C < g.2.1 then 1 else 0) 0 (v u)) *
        R.P6 (mkS (fun u => v u + patR g u.castSucc) g.1 s 0 0 0 (ohT g) 0 0 cz) (mkS jl jt 0 0 0 0 0 0 0 cz) := by
  rw [P10_eq _ (sum_ohT g), Finset.sum_eq_single 0]
  · have hc : ∀ a, cond A 1 a 0 = ((1 / √2 : ℝ) : ℂ) := fun a => by rw [hA]; simp
    simp only [Pi.zero_apply, hc, prod_const, card_univ, Fintype.card_fin]
    congr 1
    rw [P9_eq]
    simp only [F8, brOf_mkS, hb, add_zero, omz_zero, mul_one, ogn_mkS, sum_ohT, one_mul, loz_mkS]
    rw [prod_const_one, show (0 : Fin 2) + (1 + 1) = 0 from rfl, P8_eq]
    simp only [P7_eq, F6, mkS_g, sum_ohT_mul', patR_last, F7, Finset.sum_pi_single', mem_filter, mem_univ, true_and, zero_add]
  · intro v _ hv
    rw [P9_eq]
    simp only [F8, brOf_mkS, hb, add_zero, omz_zero, mul_one, ogn_mkS, sum_ohT, one_mul, loz_mkS, loz_snoc, hv, ite_false, zero_add]
    rw [P8_flag _ (by simp), mul_zero]
  · simp

/-- **The rest**: the global one-hot register at the triple `g`, with all digits of the label in a uniform superposition -/
lemma circ_rest (hA : IsHad A) (hsg : ∀ y, mainOf y = 0 → sg y = 0) (hb : cz (.inl (.inl ())) = 0) (g : TG m C₀ C)
    (i : Bits (Fin m)) (t s : Fin 2) (a : Bits (Fin (m + 1))) (f₁ : Fin 2) (c : Bits (Coins m W ∅ ⊕ KQ)) :
    R.circ (mkS i t s a 0 0 (ohT g) 0 f₁ c) (mkS jl jt 0 0 0 0 0 0 0 cz) =
      if s = 0 ∧ a = 0 ∧ f₁ = 0 ∧ c = cz ∧ clP C (fun u => jl u + jt) = (g.2.1, g.2.2.1) then
        ((1 / √2 : ℝ) : ℂ) ^ (m + 1) * (((1 / √2 : ℝ) : ℂ) ^ (univ.filter fun u : Fin m => (u : ℕ) + C < g.2.1).card *
          ((wR (0, 1, g.1, (g.2.1, g.2.2.1)) (dRg g) : ℂ) * (cond A 1 g.1 jt * (√(1 - ∑ x, aR (0, jt, (g.2.1, g.2.2.1)) x ^ 2) : ℂ))))
      else 0 := by
  by_cases hc : a = 0 ∧ f₁ = 0 ∧ c = cz
  swap
  · rw [ite_eq_right (by tauto)]
    by_contra h
    exact hc (R.circ_ne_zero h)
  obtain ⟨rfl, rfl, rfl⟩ := hc
  rw [R.circ_eq_P11 (hsg _ (by simp)), P11_eq]
  have h10 : F10 0 (mkS i t s 0 (0 : Bits (TM ιE)) 0 (ohT g) 0 0 c) = 0 := by simp [F10]
  rw [h10, add_zero, P10_rest R hA hb]
  simp only [P6_rest R hb, P3_rest R hb]
  rw [Fintype.sum_eq_single (fun u => jl u + jt + patR g u.castSucc) fun v hv => ?_]
  · simp only [add_add_self2, keyRg, Prod.mk.injEq]
    by_cases hcl : clP C (fun u => jl u + jt) = (g.2.1, g.2.2.1)
    · by_cases hs : s = 0
      · simp only [hcl, hs, and_self, ite_true]
        congr 1
        congr 1
        rw [← prod_filter_mul_prod_filter_not univ fun u : Fin m => (u : ℕ) + C < g.2.1]
        have h1 : ∀ u ∈ univ.filter fun u : Fin m => (u : ℕ) + C < g.2.1,
            cond A (if (u : ℕ) + C < g.2.1 then 1 else 0) 0 (jl u + jt + patR g u.castSucc) = ((1 / √2 : ℝ) : ℂ) := by
          intro u hu
          rw [ite_eq_left (mem_filter.1 hu).2, hA]
          simp
        have h2 : ∀ u ∈ univ.filter fun u : Fin m => ¬(u : ℕ) + C < g.2.1,
            cond A (if (u : ℕ) + C < g.2.1 then 1 else 0) 0 (jl u + jt + patR g u.castSucc) = 1 := by
          intro u hu
          have hu' := (mem_filter.1 hu).2
          have hbit := bit_clP (C := C) (fun u => jl u + jt) u (by rw [hcl]; dsimp only; omega)
          rw [hcl] at hbit
          dsimp only at hbit
          have hp : patR g u.castSucc = Fin.ofNat 2 (g.2.2.1.val * 2 ^ (g.2.1.val - C) / 2 ^ (u : ℕ)) := by
            have : (u : ℕ) ≠ m := u.isLt.ne
            simp [patR, this]
          rw [ite_eq_right hu', show jl u + jt + patR g u.castSucc = 0 by rw [hp, ← hbit, two_add], cond_zero]
          simp
        rw [prod_congr rfl h1, prod_congr rfl h2, prod_const, prod_const_one, mul_one]
      · simp [hs]
    · simp [hcl]
  · have : ¬((fun u => v u + patR g u.castSucc) = fun u => jl u + jt) := fun h => hv (funext fun u => by
      rw [← add_eq_iff2]; exact congrFun h u)
    simp [this]

/-- **The branch `1`**: the circuit does nothing. -/
lemma circ_br1 (haR1 : ∀ κ, κ.1 = 1 → aR κ = 0) (hwR1 : ∀ κ, κ.1 = 1 → wR κ = 0) (hsg : ∀ y, mainOf y = 0 → sg y = 0)
    (hb : cz (.inl (.inl ())) = 1) (y : Bits (Reg m W C₀ C ιE KQ)) :
    R.circ y (mkS jl jt 0 0 0 0 0 0 0 cz) = if y = mkS jl jt 0 0 0 0 0 0 0 cz then 1 else 0 := by
  set z : Bits (Reg m W C₀ C ιE KQ) := mkS jl jt 0 0 0 0 0 0 0 cz with hz
  have hne {B : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ} (hB : ∀ x, B x z = if x = z then 1 else 0) :
      ∀ x, B x z ≠ 0 → x = z := fun x hx => by_contra fun h => hx (by rw [hB, ite_eq_right h])
  have e1 : ∀ x, R.L1 x z = if x = z then 1 else 0 := fun x => by
    rw [← Matrix.mul_one R.L1, oh_pass hkeyR1 (R.r1 1 z) (fun x hx => by
      obtain rfl := hne (fun x => Matrix.one_apply) x hx
      exact ⟨by simp [hz], haR1 _ (by simp [hz, hb])⟩) x, Matrix.one_apply]
  have e2 : ∀ x, R.P2 x z = if x = z then 1 else 0 := fun x => by
    rw [P2, xor_pass hF2 (R.r2 _) (fun x hx t => by obtain rfl := hne e1 x hx; simp [hz, F2, hb]) x, e1]
  have e3 : ∀ x, R.P3 x z = if x = z then 1 else 0 := fun x => by
    rw [P3, had_pass hF3 (R.r3 _) (fun x hx t => by obtain rfl := hne e2 x hx; simp [hz, F3, hb]) x, e2]
  have e4 : ∀ x, R.P4 x z = if x = z then 1 else 0 := fun x => by
    rw [P4, oh_pass hkeyR4 (R.r4 _ z) (fun x hx => by
      obtain rfl := hne e3 x hx
      exact ⟨by simp [hz], hwR1 _ (by simp [hz, hb])⟩) x, e3]
  have e5 : ∀ x, R.P5 x z = if x = z then 1 else 0 := fun x => by
    rw [P5, xor_pass hF5a (R.r5 _) (fun x hx t => by obtain rfl := hne e4 x hx; simp [hz, F5a]) x, e4]
  have e6 : ∀ x, R.P6 x z = if x = z then 1 else 0 := fun x => by
    rw [P6, xor_pass hF5b (R.r6 _) (fun x hx t => by obtain rfl := hne e5 x hx; simp [hz, F5b]) x, e5]
  have e7 : ∀ x, R.P7 x z = if x = z then 1 else 0 := fun x => by
    rw [P7, xor_pass hF6 (R.r7 _) (fun x hx t => by obtain rfl := hne e6 x hx; simp [hz, F6]) x, e6]
  have e8 : ∀ x, R.P8 x z = if x = z then 1 else 0 := fun x => by
    rw [P8, had_pass hF7 (R.r8 _) (fun x hx t => by obtain rfl := hne e7 x hx; simp [hz, F7]) x, e7]
  have e9 : ∀ x, R.P9 x z = if x = z then 1 else 0 := fun x => by
    rw [P9, xor_pass hF8 (R.r9 _) (fun x hx t => by obtain rfl := hne e8 x hx; simp [hz, F8, hb]) x, e8]
  have e10 : ∀ x, R.P10 x z = if x = z then 1 else 0 := fun x => by
    rw [P10, had_pass hF9 (R.r10 _) (fun x hx t => by obtain rfl := hne e9 x hx; simp [hz, F9]) x, e9]
  have e11 : ∀ x, R.P11 x z = if x = z then 1 else 0 := fun x => by
    rw [P11, xor_pass hF10 (R.r11 _) (fun x hx t => by obtain rfl := hne e10 x hx; simp [hz, F10]) x, e10]
  rw [circ_eq, R.r12, e11]
  by_cases h : y = z
  · rw [ite_eq_left h, h, hsg _ (by simp [hz]), pow_zero, one_mul]
  · rw [ite_eq_right h, mul_zero]

end RL

end Cols

end T6

end Jacobi
