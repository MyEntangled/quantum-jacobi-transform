import Jacobi.Left6

/-!
# The rows of the adjoint of the circuit on the side of the degrees (Theorem 6)

We follow the input with the label `k` and the coins `c` through the layers of `U_L`, through the rows of their adjoints.
In the branch `1` nothing happens. In the branch `0` we obtain the main part, the rest with the global one-hot register
at a triple, and a part in which all one-hot registers are `0`.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

namespace T6

/-! ### States with the whole label -/

section StL

variable {m W C₀ C : ℕ} {ιE KQ : Type}

/-- A state with the whole label `k` in the low digits of the data -/
def mkL (k : Bits (Fin (m + 1))) (s : Fin 2) (a : Bits (Fin (m + 1))) (o : Bits (TM ιE)) (p : Bits (TL C₀ C))
    (g : Bits (TG m C₀ C)) (f₀ f₁ : Fin 2) (c : Bits (Coins m W ∅ ⊕ KQ)) : Bits (Reg m W C₀ C ιE KQ) :=
  mkS (fun u => k u.castSucc) (k (Fin.last m)) s a o p g f₀ f₁ c

variable {k : Bits (Fin (m + 1))} {s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

@[simp] lemma jOf_mkL : jOf (mkL k s a o p g f₀ f₁ c) = k := by
  rw [mkL, jOf_mkS]; exact Fin.snoc_init_self k

@[simp] lemma brOf_mkL : brOf (mkL k s a o p g f₀ f₁ c) = c (.inl (.inl ())) := rfl
@[simp] lemma slotOf_mkL : slotOf (mkL k s a o p g f₀ f₁ c) = s := slotOf_mkS
@[simp] lemma mkL_loE (u : Fin (m + 1)) : mkL k s a o p g f₀ f₁ c (loE m W C₀ C ιE KQ u) = k u := by
  rw [mkL, mkS_loE]; exact congrFun (Fin.snoc_init_self k) u
@[simp] lemma mkL_mq (x : TM ιE) : mkL k s a o p g f₀ f₁ c (mq x) = o x := rfl
@[simp] lemma mkL_lq (x : TL C₀ C) : mkL k s a o p g f₀ f₁ c (lq x) = p x := rfl
@[simp] lemma mkL_gq (x : TG m C₀ C) : mkL k s a o p g f₀ f₁ c (gq x) = g x := rfl
@[simp] lemma mkL_fq1 : mkL k s a o p g f₀ f₁ c (fq 1) = f₁ := rfl
@[simp] lemma mkL_slotQ : mkL k s a o p g f₀ f₁ c slotQ = s := mkS_slotQ
@[simp] lemma mkL_oneE (q : Reg m W C₀ C ιE KQ) (u : Fin 1) : mkL k s a o p g f₀ f₁ c (oneE m W C₀ C ιE KQ q u) =
    mkL k s a o p g f₀ f₁ c q := rfl
@[simp] lemma mkL_omE (x : TM ιE) : mkL k s a o p g f₀ f₁ c (omE m W C₀ C ιE KQ x) = o x := rfl
@[simp] lemma mkL_olE (x : TL C₀ C) : mkL k s a o p g f₀ f₁ c (olE m W C₀ C ιE KQ x) = p x := rfl
@[simp] lemma mkL_ogE (x : TG m C₀ C) : mkL k s a o p g f₀ f₁ c (ogE m W C₀ C ιE KQ x) = g x := rfl
@[simp] lemma mkL_comp_omE : mkL k s a o p g f₀ f₁ c ∘ omE m W C₀ C ιE KQ = o := rfl
@[simp] lemma mkL_comp_olE : mkL k s a o p g f₀ f₁ c ∘ olE m W C₀ C ιE KQ = p := rfl

@[simp] lemma upd_omE_mkL (v : Bits (TM ιE)) : upd (omE m W C₀ C ιE KQ) v (mkL k s a o p g f₀ f₁ c) = mkL k s a v p g f₀ f₁ c :=
  upd_omE_mkS v
@[simp] lemma upd_olE_mkL (v : Bits (TL C₀ C)) : upd (olE m W C₀ C ιE KQ) v (mkL k s a o p g f₀ f₁ c) = mkL k s a o v g f₀ f₁ c :=
  upd_olE_mkS v
@[simp] lemma upd_ogE_mkL (v : Bits (TG m C₀ C)) : upd (ogE m W C₀ C ιE KQ) v (mkL k s a o p g f₀ f₁ c) = mkL k s a o p v f₀ f₁ c :=
  upd_ogE_mkS v
@[simp] lemma upd_loE_mkL (v : Bits (Fin (m + 1))) : upd (loE m W C₀ C ιE KQ) v (mkL k s a o p g f₀ f₁ c) = mkL v s a o p g f₀ f₁ c :=
  upd_loE_mkS v
@[simp] lemma upd_slot_mkL (v : Bits (Fin 1)) : upd (oneE m W C₀ C ιE KQ slotQ) v (mkL k s a o p g f₀ f₁ c) =
    mkL k (v 0) a o p g f₀ f₁ c := upd_slot_mkS v

section Upd

attribute [local simp] upd_ne upd_mk upd_one last_ne_castSucc iE loE omE olE ogE oneE dq mq lq gq fq iOf topOf slotOf topQ slotQ

@[simp] lemma upd_f1_mkL (v : Bits (Fin 1)) : upd (oneE m W C₀ C ιE KQ (fq 1)) v (mkL k s a o p g f₀ f₁ c) =
    mkL k s a o p g f₀ (v 0) c := by
  rw [mkL, mkL]; updS

end Upd

end StL

/-! ### The controls on states with the whole label -/

section ValsL

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
variable {k : Bits (Fin (m + 1))} {s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

lemma omz_mkL : omz (mkL k s a o p g f₀ f₁ c) = ∏ x, (1 + o x) := rfl
@[simp] lemma mainOf_mkL : mainOf (mkL k s a o p g f₀ f₁ c) = ∑ x : Fin 2 × ιE, o (some x) := rfl
@[simp] lemma sOM_mkL : sOM (mkL k s a o p g f₀ f₁ c) = ∑ x : ιE, o (some (1, x)) := rfl
@[simp] lemma loz_mkL : loz (mkL k s a o p g f₀ f₁ c) = ∏ u, (1 + k u) := by
  simp only [loz]; exact Finset.prod_congr rfl fun u _ => by rw [show dq u.castSucc = loE m W C₀ C ιE KQ u from rfl, mkL_loE]
@[simp] lemma w0_mkL : w0 (mkL k s a o p g f₀ f₁ c) = Fin.ofNat 2 (∑ q, (c (.inr q)).val) := rfl
@[simp] lemma keyL1_mkL : keyL1 (mkL k s a o p g f₀ f₁ c) = (c (.inl (.inl ())), clD C k) := by simp [keyL1]
@[simp] lemma keyL2_mkL : keyL2 (mkL k s a o p g f₀ f₁ c) = (c (.inl (.inl ())), omz (mkL k s a o p g f₀ f₁ c), clD C k) := by
  simp [keyL2]
@[simp] lemma keyLP_mkL : keyLP (mkL k s a o p g f₀ f₁ c) = clD C k := by simp [keyLP]

@[simp] lemma G3_mkL (x : TG m C₀ C) : G3 x (mkL k s a o p g f₀ f₁ c) = if validL x then ind keyLP (keyLg x) (mkL k s a o p g f₀ f₁ c) * p (dLg x) else 0 := rfl
@[simp] lemma G4_mkL (d : TL C₀ C) : G4 d (mkL k s a o p g f₀ f₁ c) =
    ∑ x ∈ univ.filter (fun x => validL x ∧ dLg x = d), ind keyLP (keyLg x) (mkL k s a o p g f₀ f₁ c) * g x := rfl
@[simp] lemma G5_mkL (u : Fin (m + 1)) : G5 u (mkL k s a o p g f₀ f₁ c) = ∑ x, g x * patL x u := rfl
@[simp] lemma G6_mkL (u : Fin (m + 1)) : G6 u (mkL k s a o p g f₀ f₁ c) = ∑ x ∈ univ.filter (freeL · u), g x := rfl
@[simp] lemma G8_mkL : G8 0 (mkL k s a o p g f₀ f₁ c) = (∑ x : Fin 2 × ιE, o (some x)) * s * ∏ u, (1 + k u) := by
  simp [G8]
@[simp] lemma F10_mkL : F10 0 (mkL k s a o p g f₀ f₁ c) =
    ∑ x : ιE, o (some (1, x)) + Fin.ofNat 2 (∑ q, (c (.inr q)).val) * ∑ x : Fin 2 × ιE, o (some x) := rfl

/-- A triple is given by its class of degrees and its local index. -/
lemma keyLg_dLg {g g' : TG m C₀ C} (hg : validL g) (hg' : validL g') (h1 : keyLg g' = keyLg g) (h2 : dLg g' = dLg g) : g' = g := by
  have hs : sizeD g' = sizeD g := by
    have := congrArg (fun x => (x.1 : ℕ)) h1
    simp only [keyLg, Fin.val_ofNat] at this
    rwa [Nat.mod_eq_of_lt (by have := hg'.2; omega), Nat.mod_eq_of_lt (by have := hg.2; omega)] at this
  simp only [keyLg, dLg, Prod.mk.injEq] at h1 h2
  obtain ⟨-, h3, h4⟩ := h1
  obtain ⟨h5, h6, h7⟩ := h2
  have h8 : (g'.2.1 : ℕ) = g.2.1 := by
    have := congrArg Fin.val h6
    unfold sizeD at hs; unfold validL at hg hg'; omega
  exact Prod.ext h5 (Prod.ext (Fin.ext h8) (Prod.ext h7 (Prod.ext h6 (Prod.ext h3 h4))))

end ValsL

/-! ### The layers one at a time -/

section Steps

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
variable {A : unitaryGroup (Fin 2) ℂ} {aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ}
  {wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ} {sg : Bits (Reg m W C₀ C ιE KQ) → ℕ}

namespace LL

variable (U : LL m W C₀ C ιE KQ A aL wL sg) (B : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ)

def Q9 := U.L9ᴴ * B
def Q8 := U.L8ᴴ * U.Q9 B
def Q7 := U.L7ᴴ * U.Q8 B
def Q6 := U.L6ᴴ * U.Q7 B
def Q5 := U.L5ᴴ * U.Q6 B
def Q4 := U.L4ᴴ * U.Q5 B
def Q3 := U.L3ᴴ * U.Q4 B
def Q2 := U.L2ᴴ * U.Q3 B

lemma circ_adj : U.circᴴ * B = U.L1ᴴ * U.Q2 B := by
  simp only [circ, conjTranspose_mul, Matrix.mul_assoc, Q2, Q3, Q4, Q5, Q6, Q7, Q8, Q9]

variable {z : Bits (Reg m W C₀ C ιE KQ)}
  {k : Bits (Fin (m + 1))} {s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

lemma Q9_pass {y : Bits (Reg m W C₀ C ιE KQ)} (h : sg y = 0) : U.Q9 B y z = B y z := by
  rw [Q9, U.r9, h, pow_zero, one_mul]

lemma Q8_eq : U.Q8 B (mkL k s a o p g f₀ f₁ c) z =
    U.Q9 B (mkL k s a o p g f₀ (f₁ + (∑ x : Fin 2 × ιE, o (some x)) * s * ∏ u, (1 + k u)) c) z := by
  rw [Q8, U.r8]; simp

lemma Q7_eq : U.Q7 B (mkL k s a o p g f₀ f₁ c) z = U.Q8 B (mkL k (s + (∑ x : ιE, o (some (1, x)) +
    Fin.ofNat 2 (∑ q, (c (.inr q)).val) * ∑ x : Fin 2 × ιE, o (some x))) a o p g f₀ f₁ c) z := by
  rw [Q7, U.r7]; simp

lemma Q6_eq : U.Q6 B (mkL k s a o p g f₀ f₁ c) z = ∑ v : Bits (Fin (m + 1)),
    (∏ u, cond A (∑ x ∈ univ.filter (freeL · u), g x) (k u) (v u)) * U.Q7 B (mkL v s a o p g f₀ f₁ c) z := by
  rw [Q6, U.r6]; simp

lemma Q6_pass (h : g = 0) : U.Q6 B (mkL k s a o p g f₀ f₁ c) z = U.Q7 B (mkL k s a o p g f₀ f₁ c) z :=
  had_row0 (U.r6 _ _ _) fun _ => by simp [h]

lemma Q5_eq : U.Q5 B (mkL k s a o p g f₀ f₁ c) z = U.Q6 B (mkL (fun u => k u + ∑ x, g x * patL x u) s a o p g f₀ f₁ c) z := by
  rw [Q5, U.r5]; simp

lemma Q4_eq : U.Q4 B (mkL k s a o p g f₀ f₁ c) z = U.Q5 B (mkL k s a o (fun d => p d +
    ∑ x ∈ univ.filter (fun x => validL x ∧ dLg x = d), ind keyLP (keyLg x) (mkL k s a o p g f₀ f₁ c) * g x) g f₀ f₁ c) z := by
  rw [Q4, U.r4]; simp

lemma Q3_eq : U.Q3 B (mkL k s a o p g f₀ f₁ c) z = U.Q4 B (mkL k s a o p (fun x => g x +
    if validL x then ind keyLP (keyLg x) (mkL k s a o p g f₀ f₁ c) * p (dLg x) else 0) f₀ f₁ c) z := by
  rw [Q3, U.r3]; simp

lemma Q2_eq : U.Q2 B (mkL k s a o (0 : Bits (TL C₀ C)) g f₀ f₁ c) z =
    (∑ d, (wL (keyL2 (mkL k s a o (0 : Bits (TL C₀ C)) g f₀ f₁ c)) d : ℂ) * U.Q3 B (mkL k s a o (ohT d) g f₀ f₁ c) z) +
      (√(1 - ∑ d, wL (keyL2 (mkL k s a o (0 : Bits (TL C₀ C)) g f₀ f₁ c)) d ^ 2) : ℂ) * U.Q3 B (mkL k s a o 0 g f₀ f₁ c) z := by
  rw [Q2, U.r2 _ _ _ (by simp)]; simp

lemma Q3_pass (hp : p = 0) : U.Q3 B (mkL k s a o p g f₀ f₁ c) z = U.Q4 B (mkL k s a o p g f₀ f₁ c) z :=
  xor_row0 (U.r3 _ _ _) fun x => by simp [G3, hp]

lemma Q4_pass (hg : g = 0) : U.Q4 B (mkL k s a o p g f₀ f₁ c) z = U.Q5 B (mkL k s a o p g f₀ f₁ c) z :=
  xor_row0 (U.r4 _ _ _) fun x => by simp [G4, hg]

lemma Q5_pass (hg : g = 0) : U.Q5 B (mkL k s a o p g f₀ f₁ c) z = U.Q6 B (mkL k s a o p g f₀ f₁ c) z :=
  xor_row0 (U.r5 _ _ _) fun x => by simp [G5, hg]

lemma Q7_pass (ho : o = 0) : U.Q7 B (mkL k s a o p g f₀ f₁ c) z = U.Q8 B (mkL k s a o p g f₀ f₁ c) z :=
  xor_row0 (U.r7 _ _ _) fun x => by simp [F10, sOM, mainOf, ho]

lemma Q8_pass (ho : o = 0) : U.Q8 B (mkL k s a o p g f₀ f₁ c) z = U.Q9 B (mkL k s a o p g f₀ f₁ c) z :=
  xor_row0 (U.r8 _ _ _) fun x => by simp [G8, mainOf, ho]

lemma circ_row : (U.circᴴ * B) (mkL k s a (0 : Bits (TM ιE)) p g f₀ f₁ c) z =
    (∑ x, (aL (keyL1 (mkL k s a (0 : Bits (TM ιE)) p g f₀ f₁ c)) x : ℂ) * U.Q2 B (mkL k s a (ohT x) p g f₀ f₁ c) z) +
      (√(1 - ∑ x, aL (keyL1 (mkL k s a (0 : Bits (TM ιE)) p g f₀ f₁ c)) x ^ 2) : ℂ) * U.Q2 B (mkL k s a 0 p g f₀ f₁ c) z := by
  rw [circ_adj, U.r1 _ _ _ (by simp)]; simp

/-! ### The three parts in the branch `0` -/

/-- The flag of the main part: the cosine part only for the degree `0` -/
def flagM (c₀ : TM ιE) (c : Bits (Coins m W ∅ ⊕ KQ)) (k : Bits (Fin (m + 1))) : Fin 2 :=
  (∑ x : Fin 2 × ιE, ohT c₀ (some x)) * slotM c₀ c * ∏ u, (1 + k u)

lemma main_part (hw0 : ∀ κ, κ.2.1 = 0 → wL κ = 0) (c₀ : TM ιE) :
    U.Q2 B (mkL k 0 0 (ohT c₀) 0 0 0 0 c) z = (-1) ^ sg (mkL k (slotM c₀ c) 0 (ohT c₀) 0 0 0 (flagM c₀ c k) c) *
      B (mkL k (slotM c₀ c) 0 (ohT c₀) 0 0 0 (flagM c₀ c k) c) z := by
  rw [Q2_eq, keyL2_mkL, omz_mkL, prod_one_add_ohT, hw0 _ rfl]
  simp only [Pi.zero_apply, Complex.ofReal_zero, zero_mul, sum_const_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, sub_zero, Real.sqrt_one, Complex.ofReal_one, one_mul]
  rw [U.Q3_pass B rfl, U.Q4_pass B rfl, U.Q5_pass B rfl, U.Q6_pass B rfl, Q7_eq, Q8_eq, Q9, U.r9]
  simp only [zero_add]
  rfl

lemma none_part (hsg : ∀ y, mainOf y = 0 → sg y = 0) :
    U.Q3 B (mkL k 0 0 0 0 0 0 0 c) z = B (mkL k 0 0 0 0 0 0 0 c) z := by
  rw [U.Q3_pass B rfl, U.Q4_pass B rfl, U.Q5_pass B rfl, U.Q6_pass B rfl, U.Q7_pass B rfl, U.Q8_pass B rfl,
    U.Q9_pass B (hsg _ (by simp))]

lemma rest_part (hsg : ∀ y, mainOf y = 0 → sg y = 0) {g₀ : TG m C₀ C} (hv : validL g₀) (hk : keyLg g₀ = clD C k) :
    U.Q3 B (mkL k 0 0 0 (ohT (dLg g₀)) 0 0 0 c) z = ∑ v : Bits (Fin (m + 1)),
      (∏ u, cond A (if freeL g₀ u then 1 else 0) (k u + patL g₀ u) (v u)) * B (mkL v 0 0 0 0 (ohT g₀) 0 0 c) z := by
  have e3 : (fun x => (0 : Bits (TG m C₀ C)) x + if validL x then ind keyLP (keyLg x)
      (mkL k 0 0 (0 : Bits (TM ιE)) (ohT (dLg g₀)) 0 0 0 c) * ohT (dLg g₀) (dLg x) else 0) = ohT g₀ := by
    funext x
    simp only [Pi.zero_apply, zero_add, ind, keyLP_mkL]
    by_cases hx : x = g₀
    · subst hx; simp [hv, hk]
    · rw [show ohT g₀ x = 0 from Pi.single_eq_of_ne hx 1]
      by_cases h1 : validL x
      · by_cases h2 : clD C k = keyLg x
        · have h3 : dLg x ≠ dLg g₀ := fun h4 => hx (keyLg_dLg hv h1 (h2.symm.trans hk.symm) h4)
          simp [h1, h2, h3]
        · simp [h1, h2]
      · simp [h1]
  have e4 : (fun d => ohT (dLg g₀) d + ∑ x ∈ univ.filter (fun x => validL x ∧ dLg x = d), ind keyLP (keyLg x)
      (mkL k 0 0 (0 : Bits (TM ιE)) (ohT (dLg g₀)) (ohT g₀) 0 0 c) * ohT g₀ x) = 0 := by
    funext d
    rw [sum_mul_ohT]
    simp only [mem_filter, mem_univ, true_and, ind, keyLP_mkL, hk, ite_true, hv, Pi.zero_apply]
    by_cases hd : dLg g₀ = d
    · subst hd; simp
    · rw [ite_eq_right hd, show ohT (dLg g₀) d = 0 from Pi.single_eq_of_ne (Ne.symm hd) 1, add_zero]
  rw [Q3_eq, e3, Q4_eq, e4, Q5_eq, Q6_eq]
  refine sum_congr rfl fun v _ => ?_
  simp only [sum_ohT_mul', sum_pi_single', mem_filter, mem_univ, true_and]
  rw [U.Q7_pass B rfl, U.Q8_pass B rfl, U.Q9_pass B (hsg _ (by simp))]

/-- **The state of the circuit on the side of the degrees in the branch `0`**, through the row of the adjoint -/
lemma circ_row0 (hw0 : ∀ κ, κ.2.1 = 0 → wL κ = 0)
    (hwJ : ∀ κ d, (∀ g, validL g → keyLg g = κ.2.2 → dLg g ≠ d) → wL κ d = 0) (hsg : ∀ y, mainOf y = 0 → sg y = 0)
    (hb : c (.inl (.inl ())) = 0) :
    (U.circᴴ * B) (mkL k 0 0 0 0 0 0 0 c) z =
      (∑ c₀, (aL (0, clD C k) c₀ : ℂ) * ((-1) ^ sg (mkL k (slotM c₀ c) 0 (ohT c₀) 0 0 0 (flagM c₀ c k) c) *
        B (mkL k (slotM c₀ c) 0 (ohT c₀) 0 0 0 (flagM c₀ c k) c) z)) +
      (√(1 - ∑ c₀, aL (0, clD C k) c₀ ^ 2) : ℂ) * ((∑ g ∈ univ.filter (fun g => validL g ∧ keyLg g = clD C k),
        (wL (0, 1, clD C k) (dLg g) : ℂ) * ∑ v : Bits (Fin (m + 1)),
          (∏ u, cond A (if freeL g u then 1 else 0) (k u + patL g u) (v u)) * B (mkL v 0 0 0 0 (ohT g) 0 0 c) z) +
        (√(1 - ∑ d, wL (0, 1, clD C k) d ^ 2) : ℂ) * B (mkL k 0 0 0 0 0 0 0 c) z) := by
  rw [circ_row, keyL1_mkL, hb]
  simp only [U.main_part B hw0]
  congr 2
  rw [Q2_eq, keyL2_mkL, omz_mkL, hb, prod_one_add_zero, U.none_part B hsg]
  congr 1
  set S := univ.filter (fun g : TG m C₀ C => validL g ∧ keyLg g = clD C k)
  have hinj : Set.InjOn dLg (S : Set (TG m C₀ C)) := fun g hg g' hg' h => by
    simp only [S, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg hg'
    exact keyLg_dLg hg'.1 hg.1 (hg.2.trans hg'.2.symm) h
  have e1 : ∑ g ∈ S, (wL (0, 1, clD C k) (dLg g) : ℂ) * U.Q3 B (mkL k 0 0 0 (ohT (dLg g)) 0 0 0 c) z =
      ∑ d, (wL (0, 1, clD C k) d : ℂ) * U.Q3 B (mkL k 0 0 0 (ohT d) 0 0 0 c) z := by
    rw [← sum_image (f := fun d => (wL (0, 1, clD C k) d : ℂ) * U.Q3 B (mkL k 0 0 0 (ohT d) 0 0 0 c) z) hinj]
    refine sum_subset (subset_univ _) fun d _ hd => ?_
    rw [hwJ _ d fun g hg hk hd' => hd (mem_image.2 ⟨g, by simp [S, hg, hk], hd'⟩), Complex.ofReal_zero, zero_mul]
  rw [← e1]
  refine sum_congr rfl fun g hg => ?_
  simp only [S, mem_filter, mem_univ, true_and] at hg
  rw [U.rest_part B hsg hg.1 hg.2]

/-- In the branch `1`, the circuit on the side of the degrees does nothing. -/
lemma circ_row1 (haL1 : ∀ κ, κ.1 = 1 → aL κ = 0) (hwL1 : ∀ κ, κ.1 = 1 → wL κ = 0) (hsg : ∀ y, mainOf y = 0 → sg y = 0)
    (hb : c (.inl (.inl ())) = 1) : (U.circᴴ * B) (mkL k 0 0 0 0 0 0 0 c) z = B (mkL k 0 0 0 0 0 0 0 c) z := by
  rw [circ_row, keyL1_mkL, hb, haL1 _ rfl, Q2_eq, keyL2_mkL, hb, hwL1 _ rfl, U.none_part B hsg]
  simp

end LL

end Steps

end T6

end Jacobi
