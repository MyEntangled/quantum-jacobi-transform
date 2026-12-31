import Jacobi.LRow6

/-!
# The block of one step of Theorem 6 for given coins

The step is `U_Lᴴ · M · U_R`, where `M` is the cosine-sine transform in the branch `0` and the step of Theorem 1 in the
branch `1`. In the branch `0`, the block is the sum of the main part (the products of the weights of the main slots, with
signs and one entry of the cosine-sine transform) and the rest (the products of the weights of the triples). In the
branch `1`, the block is the step of Theorem 1.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

/-! ### A cosine wave sums to zero over all nodes -/

lemma sum_cos_half {N κ : ℕ} (hκ : 0 < κ) (hκN : κ < 2 * N) :
    ∑ j ∈ range N, Real.cos (Real.pi * κ * (j + 1 / 2) / N) = 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set θ : ℝ := Real.pi * κ / N with hθ
  have hs : Real.sin (θ / 2) ≠ 0 := by
    have h1 : (0 : ℝ) < κ := by exact_mod_cast hκ
    have h2 : (κ : ℝ) < 2 * N := by exact_mod_cast hκN
    refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
    rw [hθ, div_div, div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h1 (j : ℕ) : 2 * Real.sin (θ / 2) * Real.cos (Real.pi * κ * (j + 1 / 2) / N) =
      Real.sin (θ * ((j + 1 : ℕ) : ℝ)) - Real.sin (θ * j) := by
    rw [Real.sin_sub_sin, show (θ * ((j + 1 : ℕ) : ℝ) - θ * j) / 2 = θ / 2 by push_cast; ring,
      show (θ * ((j + 1 : ℕ) : ℝ) + θ * j) / 2 = Real.pi * κ * (j + 1 / 2) / N by rw [hθ]; push_cast; ring]
  have h2 : 2 * Real.sin (θ / 2) * ∑ j ∈ range N, Real.cos (Real.pi * κ * (j + 1 / 2) / N) = 0 := by
    rw [mul_sum]
    simp only [h1]
    rw [sum_range_sub (fun j : ℕ => Real.sin (θ * j)) N]
    simp only [Nat.cast_zero, mul_zero, Real.sin_zero, sub_zero]
    rw [hθ, div_mul_cancel₀ _ hN.ne', mul_comm]
    exact Real.sin_nat_mul_pi κ
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h (mul_ne_zero two_ne_zero hs)
  · exact h

lemma sum_label {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ x : Bits (Fin n), f (label x) = ∑ j ∈ range (2 ^ n), f j := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ fun x => rfl

/-- The row of the cosine transform sums to `√N` for the degree `0`, and to `0` otherwise. -/
lemma sum_cs_zero {n : ℕ} (v : Bits (Fin n)) : ∑ x : Bits (Fin n), cs n 0 (label v) (label x) = if v = 0 then √(2 ^ n) else 0 := by
  rw [sum_label (fun j => cs n 0 (label v) j)]
  split_ifs with hv
  · subst hv
    have h0 : label (0 : Bits (Fin n)) = 0 := (label_eq_zero_iff _).2 rfl
    simp only [cs, h0, ite_true, sum_const, card_range, nsmul_eq_mul]
    push_cast
    rw [mul_one_div, Real.div_sqrt]
  · have h1 : label v ≠ 0 := fun h => hv ((label_eq_zero_iff v).1 h)
    simp only [cs, h1, ite_false, ite_true, ang]
    rw [← mul_sum]
    have h2 := sum_cos_half (N := 2 ^ n) (Nat.pos_of_ne_zero h1) (by have := label_lt v; omega)
    push_cast at h2
    rw [h2, mul_zero]

lemma onQubits_inl_elim {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] (M : Matrix (Bits ι) (Bits ι) ℂ)
    (u w : Bits ι) (e e' : Bits ι') :
    onQubits (Function.Embedding.inl : ι ↪ ι ⊕ ι') M (Sum.elim u e) (Sum.elim w e') = if e = e' then M u w else 0 := by
  simp only [onQubits, of_apply]
  refine if_congr ⟨fun h => funext fun q => h (.inr q) fun _ => Sum.inl_ne_inr, fun h q hq => ?_⟩ rfl rfl
  rcases q with q | q
  · exact absurd rfl (hq q)
  · exact congrFun h q

namespace T6

/-! ### The middle part on all qubits -/

section Mid

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

/-- The qubits besides those of Theorem 1 and the coins -/
abbrev Ext (m C₀ C : ℕ) (ιE : Type) := TM ιE ⊕ (TL C₀ C ⊕ (TG m C₀ C ⊕ Fin 2))

instance decExt : DecidableEq (Ext m C₀ C ιE) := @instDecidableEqSum _ _ inferInstance inferInstance

instance decTh : DecidableEq ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Ext m C₀ C ιE) := @instDecidableEqSum _ _ inferInstance decExt

/-- The middle part on all qubits: the step `mid1` on the qubits of Theorem 1, for the coins of Theorem 1 -/
def midR (A : unitaryGroup (Fin 2) ℂ) (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2) :
    Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ :=
  blocks fun c : Bits (Coins m W ∅ ⊕ KQ) =>
    onQubits (.inl : (Fin (m + 2) ⊕ Fin (m + 1)) ↪ (Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Ext m C₀ C ιE) (mid1 A ζ δ (c ∘ .inl))

variable {A : unitaryGroup (Fin 2) ℂ} {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2}

lemma midR_mul_apply (K : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (u : Bits (Fin (m + 2) ⊕ Fin (m + 1)))
    (e : Bits (Ext m C₀ C ιE)) (c : Bits (Coins m W ∅ ⊕ KQ)) (z : Bits (Reg m W C₀ C ιE KQ)) :
    (midR A ζ δ * K : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (Sum.elim (Sum.elim u e) c) z = ∑ w, mid1 A ζ δ (c ∘ .inl) u w * K (Sum.elim (Sum.elim w e) c) z := by
  rw [Matrix.mul_apply, sum_bits, Finset.sum_eq_single c]
  · rw [sum_bits, Finset.sum_eq_single e]
    · refine sum_congr rfl fun w _ => ?_
      rw [midR, blocks, of_apply, Sum.elim_comp_inr, Sum.elim_comp_inr, ite_eq_left rfl, Sum.elim_comp_inl, Sum.elim_comp_inl,
        onQubits_inl_elim, ite_eq_left rfl]
    · intro e' _ he'
      refine sum_eq_zero fun w _ => ?_
      rw [midR, blocks, of_apply, Sum.elim_comp_inr, Sum.elim_comp_inr, ite_eq_left rfl, Sum.elim_comp_inl, Sum.elim_comp_inl,
        onQubits_inl_elim, ite_eq_right fun h => he' h.symm, zero_mul]
    · simp
  · intro c' _ hc'
    refine sum_eq_zero fun y _ => ?_
    rw [midR, blocks, of_apply, Sum.elim_comp_inr, Sum.elim_comp_inr, ite_eq_right fun h => hc' h.symm, zero_mul]
  · simp

variable {i : Bits (Fin m)} {t s : Fin 2} {a : Bits (Fin (m + 1))} {o : Bits (TM ιE)} {p : Bits (TL C₀ C)}
  {g : Bits (TG m C₀ C)} {f₀ f₁ : Fin 2} {c : Bits (Coins m W ∅ ⊕ KQ)}

/-- In the branch `0`, the middle part is the cosine-sine transform on the data. -/
lemma midR_mul_mkS (hA : IsHad A) (hb : Coins.branch (c ∘ .inl) = 0) (hr : Coins.refl (c ∘ .inl) = 0)
    (K : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (z : Bits (Reg m W C₀ C ιE KQ)) :
    (midR A ζ δ * K : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (mkS i t s a o p g f₀ f₁ c) z = ∑ x : Bits (Fin (m + 2)), cosSin (m + 1) (Fin.snoc (Fin.snoc i t) s) x *
      K (mkS (fun u => x u.castSucc.castSucc) (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) a o p g f₀ f₁ c) z := by
  rw [show mkS i t s a o p g f₀ f₁ c = Sum.elim (Sum.elim (Sum.elim (Fin.snoc (Fin.snoc i t) s) a)
    (Sum.elim o (Sum.elim p (Sum.elim g ![f₀, f₁])))) c from rfl, midR_mul_apply, mid1_wave hA ζ δ hb hr, sum_bits,
    Finset.sum_eq_single a]
  · refine sum_congr rfl fun x _ => ?_
    rw [onQubits_inl_elim, ite_eq_left rfl]
    congr 2
    have e1 : (Fin.snoc (Fin.snoc (fun u : Fin m => x u.castSucc.castSucc) (x (Fin.last m).castSucc)) (x (Fin.last (m + 1))) :
        Bits (Fin (m + 2))) = x := by
      rw [show (Fin.snoc (fun u : Fin m => x u.castSucc.castSucc) (x (Fin.last m).castSucc) : Bits (Fin (m + 1))) =
        fun u => x u.castSucc from Fin.snoc_init_self (α := fun _ => Fin 2) (fun u : Fin (m + 1) => x u.castSucc)]
      exact Fin.snoc_init_self (α := fun _ => Fin 2) x
    simp only [mkS, e1]
  · intro a' _ ha'
    refine sum_eq_zero fun x _ => ?_
    rw [onQubits_inl_elim, ite_eq_right fun h => ha' h.symm, zero_mul]
  · simp

end Mid

/-! ### The block in each branch -/

section Block

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
variable {A : unitaryGroup (Fin 2) ℂ} {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2}
  {aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ}
  {wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ} {sgR : Bits (Reg m W C₀ C ιE KQ) → ℕ}
  {aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ}
  {wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ} {sgL : Bits (Reg m W C₀ C ιE KQ) → ℕ}
  {c : Bits (Coins m W ∅ ⊕ KQ)}

lemma zst_eq_mkS (j : Bits (Fin (m + 1))) :
    zst (C₀ := C₀) (C := C) (ιE := ιE) j c = mkS (fun u => j u.castSucc) (j (Fin.last m)) 0 0 0 0 0 0 0 c := by
  have e1 : (Fin.snoc (fun u : Fin m => j u.castSucc) (j (Fin.last m)) : Bits (Fin (m + 1))) = j :=
    Fin.snoc_init_self (α := fun _ => Fin 2) j
  rw [zst, mkS, e1]
  congr 2
  funext q
  rcases q with x | x | x | f
  · rfl
  · rfl
  · rfl
  · fin_cases f <;> rfl

lemma zst_eq_mkL (k : Bits (Fin (m + 1))) : zst (C₀ := C₀) (C := C) (ιE := ιE) k c = mkL k 0 0 0 0 0 0 0 c := zst_eq_mkS k

lemma sum_snoc {n : ℕ} {M : Type*} [AddCommMonoid M] (f : Bits (Fin (n + 1)) → M) :
    ∑ x, f x = ∑ s : Fin 2, ∑ l : Bits (Fin n), f (Fin.snoc l s) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.snocEquiv fun _ => Fin 2) _ _ fun p => rfl).symm

lemma snoc_iff (x : Bits (Fin (m + 2))) (j : Bits (Fin (m + 1))) (s : Fin 2) :
    ((fun u : Fin m => x u.castSucc.castSucc) = (fun u => j u.castSucc) ∧ x (Fin.last m).castSucc = j (Fin.last m) ∧
      x (Fin.last (m + 1)) = s) ↔ x = Fin.snoc j s := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    funext q
    induction q using Fin.lastCases with
    | last => rw [h3, Fin.snoc_last]
    | cast q =>
      rw [Fin.snoc_castSucc]
      induction q using Fin.lastCases with
      | last => exact h2
      | cast u => exact congrFun h1 u
  · rintro rfl
    simp

lemma cosSin_snoc {n : ℕ} (k j : Bits (Fin n)) (s s' : Fin 2) :
    cosSin n (Fin.snoc k s) (Fin.snoc j s') = if s = s' then (cs n s' (label k) (label j) : ℂ) else 0 := by
  have h1 := hi_mk s k
  have h2 := hi_mk s' j
  have h3 := lo_mk s k
  have h4 := lo_mk s' j
  simp only [mk] at h1 h2 h3 h4
  simp only [cosSin, of_apply, h1, h2, h3, h4]

lemma inv_sqrt_two_pow_mul (n : ℕ) : (1 / √2 : ℝ) ^ n * √(2 ^ n) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : √(2 : ℝ) ≠ 0 := by positivity
    rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), show (1 / √2 : ℝ) ^ n * (1 / √2) * (√(2 ^ n) * √2) =
      ((1 / √2) ^ n * √(2 ^ n)) * (1 / √2 * √2) by ring, ih, one_div_mul_cancel h2, one_mul]

/-- **The main part after the middle part**: one entry of the cosine-sine transform, if the flag is `0` -/
lemma mid_main (R : RL m W C₀ C ιE KQ A aR wR sgR) (hA : IsHad A) (hwR0 : ∀ κ, κ.2.1 = 0 → wR κ = 0)
    (hb : Coins.branch (c ∘ .inl) = 0) (hr : Coins.refl (c ∘ .inl) = 0) (c₀ : TM ιE) (k j : Bits (Fin (m + 1))) (f : Fin 2) :
    (midR A ζ δ * R.circ : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (mkL k (slotM c₀ c) 0 (ohT c₀) 0 0 0 f c)
      (zst j c) = if f = 0 then (cs (m + 1) (slotM c₀ c) (label k) (label j) : ℂ) *
        ((-1) ^ sgR (mkS (fun u => j u.castSucc) (j (Fin.last m)) (slotM c₀ c) 0 (ohT c₀) 0 0 0 0 c) *
          (aR (0, j (Fin.last m), clP C (unf j)) c₀ : ℂ)) else 0 := by
  have e1 : (Fin.snoc (fun u : Fin m => k u.castSucc) (k (Fin.last m)) : Bits (Fin (m + 1))) = k :=
    Fin.snoc_init_self (α := fun _ => Fin 2) k
  rw [mkL, midR_mul_mkS hA hb hr, zst_eq_mkS, e1]
  simp only [R.circ_main hwR0]
  rw [Fintype.sum_eq_single (Fin.snoc j (slotM c₀ c))]
  · have e2 := (snoc_iff (Fin.snoc j (slotM c₀ c)) j (slotM c₀ c)).2 rfl
    obtain ⟨e3, e4, e5⟩ := e2
    rw [cosSin_snoc, ite_eq_left rfl]
    simp only [e3, e4, e5, true_and, and_true]
    split_ifs with h
    · rw [h]
      have hb' : c (.inl (.inl ())) = 0 := hb
      rw [hb']
      rfl
    · simp
  · intro x hx
    rw [ite_eq_right fun h => hx ((snoc_iff x j (slotM c₀ c)).1 ⟨h.1, h.2.1, h.2.2.1⟩), mul_zero, mul_zero]

/-- **The rest after the middle part**: only the label `0` remains, because the rows of the cosine transform for the
degrees `k ≥ 1` sum to `0`. -/
lemma mid_rest (R : RL m W C₀ C ιE KQ A aR wR sgR) (hA : IsHad A) (hsgR : ∀ y, mainOf y = 0 → sgR y = 0)
    (hb : Coins.branch (c ∘ .inl) = 0) (hr : Coins.refl (c ∘ .inl) = 0) (g : TG m C₀ C) (v j : Bits (Fin (m + 1))) :
    (midR A ζ δ * R.circ : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (mkL v 0 0 0 0 (ohT g) 0 0 c)
      (zst j c) = if v = 0 ∧ clP C (unf j) = (g.2.1, g.2.2.1) then
        ((1 / √2 : ℝ) : ℂ) ^ (univ.filter fun u : Fin m => (u : ℕ) + C < g.2.1).card *
          ((wR (0, 1, g.1, (g.2.1, g.2.2.1)) (dRg g) : ℂ) * (cond A 1 g.1 (j (Fin.last m)) *
            (√(1 - ∑ x, aR (0, j (Fin.last m), (g.2.1, g.2.2.1)) x ^ 2) : ℂ))) else 0 := by
  have e1 : (Fin.snoc (fun u : Fin m => v u.castSucc) (v (Fin.last m)) : Bits (Fin (m + 1))) = v :=
    Fin.snoc_init_self (α := fun _ => Fin 2) v
  rw [mkL, midR_mul_mkS hA hb hr, zst_eq_mkS, e1]
  simp only [R.circ_rest hA hsgR hb, true_and, show (fun u => j u.castSucc + j (Fin.last m)) = unf j from rfl]
  rw [sum_snoc, Fin.sum_univ_two]
  have h1 (l : Bits (Fin (m + 1))) : cosSin (m + 1) (Fin.snoc v 0) (Fin.snoc l 1) = 0 := by
    rw [cosSin_snoc, ite_eq_right (by decide)]
  have h2 (l : Bits (Fin (m + 1))) (b : Fin 2) : (Fin.snoc l b : Bits (Fin (m + 2))) (Fin.last (m + 1)) = b :=
    Fin.snoc_last (α := fun _ => Fin 2) _ _
  have h3 (l : Bits (Fin (m + 1))) : cosSin (m + 1) (Fin.snoc v 0) (Fin.snoc l 0) = (cs (m + 1) 0 (label v) (label l) : ℂ) := by
    rw [cosSin_snoc, ite_eq_left rfl]
  simp only [h1, h2, h3, zero_mul, sum_const_zero, add_zero, true_and]
  rw [← sum_mul, ← Complex.ofReal_sum, sum_cs_zero]
  have h4 : (√(2 ^ (m + 1)) : ℝ) * (1 / √2) ^ (m + 1) = 1 := by rw [mul_comm]; exact inv_sqrt_two_pow_mul _
  by_cases hv : v = 0
  · by_cases hP : clP C (unf j) = (g.2.1, g.2.2.1)
    · rw [ite_eq_left hv, ite_eq_left hP, ite_eq_left ⟨hv, hP⟩, ← mul_assoc, ← Complex.ofReal_pow, ← Complex.ofReal_mul, h4,
        Complex.ofReal_one, one_mul]
    · rw [ite_eq_right hP, ite_eq_right (show ¬(v = 0 ∧ clP C (unf j) = (g.2.1, g.2.2.1)) from fun h => hP h.2), mul_zero]
  · rw [ite_eq_right hv, ite_eq_right (show ¬(v = 0 ∧ clP C (unf j) = (g.2.1, g.2.2.1)) from fun h => hv h.1),
      Complex.ofReal_zero, zero_mul]

/-- Without a main slot and a triple, nothing remains after the middle part. -/
lemma mid_none (R : RL m W C₀ C ιE KQ A aR wR sgR) (hA : IsHad A) (hsgR : ∀ y, mainOf y = 0 → sgR y = 0)
    (hb : Coins.branch (c ∘ .inl) = 0) (hr : Coins.refl (c ∘ .inl) = 0) (k j : Bits (Fin (m + 1))) :
    (midR A ζ δ * R.circ : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (mkL k 0 0 0 0 0 0 0 c) (zst j c) = 0 := by
  rw [mkL, midR_mul_mkS hA hb hr, zst_eq_mkS]
  exact sum_eq_zero fun x _ => by rw [R.circ_none hsgR hb, mul_zero]

/-- The digits of a degree outside its free digits are those of the smallest label of its class. -/
lemma bit_canD {M : ℕ} (x : Bits (Fin M)) (u : Fin M) (hu : (u : ℕ) = 0 ∨ (label x).size ≤ u + C) :
    x u = Fin.ofNat 2 (canD C (keyD C (label x)) / 2 ^ (u : ℕ)) := by
  apply Fin.ext
  rw [Fin.val_ofNat, digit_label x u]
  set n := label x
  set a := n.size - C
  have hc : canD C (keyD C n) = if n.size ≤ C then n / 2 ^ a else n / 2 ^ a * 2 ^ a + n % 2 := rfl
  rw [hc]
  by_cases h : n.size ≤ C
  · rw [ite_eq_left h, show a = 0 by omega, pow_zero, Nat.div_one]
  · rw [ite_eq_right h]
    have ha : 1 ≤ a := by omega
    have h2 : n % 2 < 2 ^ a := (Nat.mod_lt _ two_pos).trans_le (by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ a := Nat.pow_le_pow_right two_pos ha)
    rcases hu with hu | hu
    · have e : n / 2 ^ a * 2 ^ a + n % 2 = n % 2 + 2 * (n / 2 ^ a * 2 ^ (a - 1)) := by
        rw [show 2 ^ a = 2 * 2 ^ (a - 1) by rw [← pow_succ']; congr 1; omega]; ring
      rw [hu, pow_zero, Nat.div_one, Nat.div_one, e, Nat.add_mul_mod_self_left, Nat.mod_mod]
    · have hau : a ≤ u := by omega
      rw [show (2 : ℕ) ^ (u : ℕ) = 2 ^ a * 2 ^ ((u : ℕ) - a) by rw [← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
        ← Nat.div_div_eq_div_mul, Nat.mul_comm (n / 2 ^ a), Nat.mul_add_div (by positivity), Nat.div_eq_of_lt h2, add_zero]

/-- The left factor of a triple: `1/√2` for each free digit, and `1` for the other digits, which are given by the class -/
lemma left_factor (hA : IsHad A) {g : TG m C₀ C} {k : Bits (Fin (m + 1))} (hg : validL g) (hk : keyLg g = clD C k) :
    ∏ u, cond A (if freeL g u then 1 else 0) (k u + patL g u) 0 = ((1 / √2 : ℝ) : ℂ) ^ (univ.filter (freeL g)).card := by
  have hs : (label k).size = sizeD g := by
    have := congrArg (fun x => (x.1 : ℕ)) hk
    simp only [keyLg, clD, Fin.val_ofNat] at this
    rw [← this, Nat.mod_eq_of_lt (by have := hg.2; omega)]
  have hkey : canD C (sizeD g, g.2.2.2.2.1.val, g.2.2.2.2.2.val) = canD C (keyD C (label k)) := by
    have h1 := congrArg (fun x => (x.2.1 : ℕ)) hk
    have h2 := congrArg (fun x => (x.2.2 : ℕ)) hk
    simp only [keyLg, clD] at h1 h2
    simp only [keyD, h1, h2, hs]
  rw [← prod_filter_mul_prod_filter_not univ (freeL g)]
  have e1 : ∀ u ∈ univ.filter (freeL g), cond A (if freeL g u then 1 else 0) (k u + patL g u) 0 = ((1 / √2 : ℝ) : ℂ) := by
    intro u hu
    rw [ite_eq_left (mem_filter.1 hu).2, hA, ite_eq_right fun h => absurd h.2 (by decide)]
  have e2 : ∀ u ∈ univ.filter (fun u => ¬freeL g u), cond A (if freeL g u then 1 else 0) (k u + patL g u) 0 = 1 := by
    intro u hu
    have hu' := (mem_filter.1 hu).2
    have h3 : k u = patL g u := by
      rw [bit_canD (C := C) k u (by rw [hs]; simp only [freeL] at hu'; omega), patL, hkey]
    rw [ite_eq_right hu', cond_zero, h3, two_add, ite_eq_left rfl]
  rw [prod_congr rfl e1, prod_congr rfl e2, prod_const, prod_const_one, mul_one]

/-- **The block in the branch `0`**: the main part and the rest -/
lemma block0 (U : LL m W C₀ C ιE KQ A aL wL sgL) (R : RL m W C₀ C ιE KQ A aR wR sgR) (hA : IsHad A)
    (hw0 : ∀ κ, κ.2.1 = 0 → wL κ = 0) (hwJ : ∀ κ d, (∀ g, validL g → keyLg g = κ.2.2 → dLg g ≠ d) → wL κ d = 0)
    (hsgL : ∀ y, mainOf y = 0 → sgL y = 0) (hwR0 : ∀ κ, κ.2.1 = 0 → wR κ = 0) (hsgR : ∀ y, mainOf y = 0 → sgR y = 0)
    (hb : Coins.branch (c ∘ .inl) = 0) (hr : Coins.refl (c ∘ .inl) = 0) (k j : Bits (Fin (m + 1))) :
    (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (zst k c) (zst j c) =
      (∑ c₀, (aL (0, clD C k) c₀ : ℂ) * (aR (0, j (Fin.last m), clP C (unf j)) c₀ : ℂ) *
        if LL.flagM c₀ c k = 0 then (-1) ^ (sgL (mkL k (slotM c₀ c) 0 (ohT c₀) 0 0 0 0 c) +
          sgR (mkS (fun u => j u.castSucc) (j (Fin.last m)) (slotM c₀ c) 0 (ohT c₀) 0 0 0 0 c)) *
            (cs (m + 1) (slotM c₀ c) (label k) (label j) : ℂ) else 0) +
      (√(1 - ∑ c₀, aL (0, clD C k) c₀ ^ 2) : ℂ) *
        ∑ g ∈ univ.filter (fun g => validL g ∧ keyLg g = clD C k ∧ clP C (unf j) = (g.2.1, g.2.2.1)),
          (wL (0, 1, clD C k) (dLg g) : ℂ) * (((1 / √2 : ℝ) : ℂ) ^ (univ.filter (freeL g)).card *
            (((1 / √2 : ℝ) : ℂ) ^ (univ.filter fun u : Fin m => (u : ℕ) + C < g.2.1).card *
              ((wR (0, 1, g.1, (g.2.1, g.2.2.1)) (dRg g) : ℂ) * (cond A 1 g.1 (j (Fin.last m)) *
                (√(1 - ∑ x, aR (0, j (Fin.last m), (g.2.1, g.2.2.1)) x ^ 2) : ℂ))))) := by
  rw [zst_eq_mkL k, U.circ_row0 _ hw0 hwJ hsgL hb]
  simp only [mid_main R hA hwR0 hb hr, mid_rest R hA hsgR hb hr, mid_none R hA hsgR hb hr, mul_zero, add_zero]
  congr 1
  · refine sum_congr rfl fun c₀ _ => ?_
    by_cases h : LL.flagM c₀ c k = 0
    · rw [ite_eq_left h, ite_eq_left h, h, pow_add]; ring
    · rw [ite_eq_right h, ite_eq_right h]; ring
  · congr 1
    have hf : univ.filter (fun g : TG m C₀ C => validL g ∧ keyLg g = clD C k ∧ clP C (unf j) = (g.2.1, g.2.2.1)) =
        (univ.filter fun g : TG m C₀ C => validL g ∧ keyLg g = clD C k).filter fun g => clP C (unf j) = (g.2.1, g.2.2.1) := by
      rw [filter_filter]; simp only [and_assoc]
    rw [hf]
    conv_rhs => rw [sum_filter]
    refine sum_congr rfl fun g hg => ?_
    have hg' := (mem_filter.1 hg).2
    rw [Fintype.sum_eq_single 0 fun v hv => by rw [ite_eq_right fun h => hv h.1, mul_zero]]
    simp only [true_and, Pi.zero_apply]
    rw [left_factor hA hg'.1 hg'.2]
    split_ifs with h
    · rfl
    · rw [mul_zero, mul_zero]

/-- **The block in the branch `1`**: the step of Theorem 1 -/
lemma block1 (U : LL m W C₀ C ιE KQ A aL wL sgL) (R : RL m W C₀ C ιE KQ A aR wR sgR)
    (haL1 : ∀ κ, κ.1 = 1 → aL κ = 0) (hwL1 : ∀ κ, κ.1 = 1 → wL κ = 0) (hsgL : ∀ y, mainOf y = 0 → sgL y = 0)
    (haR1 : ∀ κ, κ.1 = 1 → aR κ = 0) (hwR1 : ∀ κ, κ.1 = 1 → wR κ = 0) (hsgR : ∀ y, mainOf y = 0 → sgR y = 0)
    (hb : Coins.branch (c ∘ .inl) = 1) (k j : Bits (Fin (m + 1))) :
    (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ) (zst k c) (zst j c) = step0 A ζ δ (c ∘ .inl) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) := by
  rw [zst_eq_mkL k, U.circ_row1 _ haL1 hwL1 hsgL hb, ← zst_eq_mkL k, Matrix.mul_apply, Fintype.sum_eq_single (zst j c)]
  · rw [zst_eq_mkS j, R.circ_br1 haR1 hwR1 hsgR hb, ite_eq_left rfl, mul_one, ← zst_eq_mkS j,
      show zst (C₀ := C₀) (C := C) (ιE := ιE) k c = Sum.elim (Sum.elim (Sum.elim (snoc k) 0) 0) c from rfl,
      show zst (C₀ := C₀) (C := C) (ιE := ιE) j c = Sum.elim (Sum.elim (Sum.elim (snoc j) 0) 0) c from rfl,
      midR, blocks, of_apply, Sum.elim_comp_inr, Sum.elim_comp_inr, ite_eq_left rfl, Sum.elim_comp_inl, Sum.elim_comp_inl,
      onQubits_inl_elim, ite_eq_left rfl, mid1_ends ζ δ hb k j]
  · intro x hx
    rw [zst_eq_mkS j, R.circ_br1 haR1 hwR1 hsgR hb, ite_eq_right (by rwa [← zst_eq_mkS j]), mul_zero]

end Block

end T6

end Jacobi
