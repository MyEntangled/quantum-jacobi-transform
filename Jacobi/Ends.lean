import Jacobi.Target
import Jacobi.Waves
import Jacobi.Coins

open Finset

noncomputable section

namespace Jacobi

/-! ### Mean values over independent coins -/

section

set_option linter.unusedSectionVars false

variable {Γ Γ' : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype Γ'] [DecidableEq Γ']

/-- The mean value of a product of functions of single coins -/
lemma sum_weight_prod (q : Γ → ℝ) (f : Γ → Fin 2 → ℂ) :
    ∑ c, (weight q c : ℂ) * ∏ t, f t (c t) = ∏ t, ((1 - q t) * f t 0 + q t * f t 1) := by
  have h1 (t : Γ) : ((1 - q t) * f t 0 + q t * f t 1 : ℂ) = ∑ b : Fin 2, ((if b = 1 then q t else 1 - q t : ℝ) : ℂ) * f t b := by
    rw [Fin.sum_univ_two]; simp
  simp only [h1]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine sum_congr rfl fun c _ => ?_
  rw [weight, Complex.ofReal_prod, ← prod_mul_distrib]

lemma sum_weight (q : Γ → ℝ) : ∑ c, weight q c = 1 := by
  have := sum_weight_prod q fun _ _ => 1
  simp only [prod_const_one, mul_one, sub_add_cancel] at this
  exact_mod_cast this

lemma weight_sum (q : Γ → ℝ) (q' : Γ' → ℝ) (c : Bits Γ) (c' : Bits Γ') : weight (Sum.elim q q') (Sum.elim c c') = weight q c * weight q' c' := by
  rw [weight, Fintype.prod_sum_type]; rfl

end

/-! ### Chains of coins -/

/-- The indicator of the numbers up to `s` -/
def th (s i : ℕ) : Fin 2 := if i ≤ s then 1 else 0

/-- From the indicator `g` of the numbers up to `s`, we go up as long as the coins show `1`. -/
def up (g c : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => 1
  | i + 1 => g (i + 1) + (1 + g (i + 1)) * (c (i + 1) * up g c i)

/-- We go down as long as the coins show `1`. The value for `j` belongs to the number `n + 1 - j`. -/
def dn (n : ℕ) (g c : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => 0
  | j + 1 => g (n - j) * (1 + c (n - j) * (1 + dn n g c j))

variable {lo hi n : ℕ} {c : ℕ → Fin 2}

lemma th_of_le {s i : ℕ} (h : i ≤ s) : th s i = 1 := ite_eq_left h

lemma th_of_lt {s i : ℕ} (h : s < i) : th s i = 0 := ite_eq_right (not_le.2 h)

lemma up_th (h : lo ≤ hi) (h1 : ∀ i, lo < i → i ≤ hi → c i = 1) (h2 : c (hi + 1) = 0) : ∀ i, up (th lo) c i = th hi i
  | 0 => (th_of_le (Nat.zero_le _)).symm
  | i + 1 => by
    rw [up, up_th h h1 h2 i]
    rcases lt_or_ge lo (i + 1) with h3 | h3
    · rw [th_of_lt h3]
      rcases Nat.lt_trichotomy (i + 1) (hi + 1) with h4 | h4 | h4
      · rw [h1 _ h3 (by omega), th_of_le (by omega : i ≤ hi), th_of_le (by omega : i + 1 ≤ hi)]; rfl
      · rw [h4, h2, th_of_lt (Nat.lt_succ_self hi)]; simp
      · rw [th_of_lt (by omega : hi < i), th_of_lt (by omega : hi < i + 1)]; simp
    · rw [th_of_le h3, th_of_le (by omega : i + 1 ≤ hi)]
      generalize c (i + 1) * th hi i = a; revert a; decide

lemma dn_th (h : lo ≤ hi) (hn : hi ≤ n) (h1 : ∀ i, lo < i → i ≤ hi → c i = 1) (h2 : c lo = 0) : ∀ j ≤ n, dn n (th hi) c j = th lo (n + 1 - j)
  | 0, _ => (th_of_lt (by omega)).symm
  | j + 1, hj => by
    have h5 := dn_th h hn h1 h2 j (by omega)
    obtain ⟨i, hi'⟩ : ∃ i, n = i + j := ⟨n - j, by omega⟩
    rw [dn, h5, show n - j = i by omega, show n + 1 - j = i + 1 by omega, show n + 1 - (j + 1) = i by omega]
    rcases lt_or_ge hi i with h3 | h3
    · rw [th_of_lt h3, th_of_lt (by omega : lo < i), zero_mul]
    · rw [th_of_le h3, one_mul]
      rcases Nat.lt_trichotomy lo i with h4 | h4 | h4
      · rw [h1 _ h4 h3, th_of_lt h4, th_of_lt (by omega : lo < i + 1)]; rfl
      · rw [← h4, h2, th_of_le le_rfl]; simp
      · rw [th_of_le (by omega : i + 1 ≤ lo), th_of_le (by omega : i ≤ lo)]
        generalize c i = a; revert a; decide

/-! ### The coins that connect two positions -/

/-- The coins `c` connect the positions `s` and `v`, and no other positions. -/
def Joined (n s v : ℕ) (c : ℕ → Fin 2) : Prop :=
  ∀ i < n + 2, min s v ≤ i → i ≤ max s v + 1 → c i = if min s v < i ∧ i ≤ max s v then 1 else 0

lemma Joined.symm {s v : ℕ} (h : Joined n s v c) : Joined n v s c := by unfold Joined at *; simpa only [min_comm v, max_comm v] using h

lemma Joined.up {s v : ℕ} (h : Joined n s v c) (hs : s ≤ n) (hv : v ≤ s) (i : ℕ) : up (th v) c i = th s i :=
  up_th hv (fun i h1 h2 => by rw [h i (by omega) (by omega) (by omega), ite_eq_left (by omega)]) (by
    rw [h _ (by omega) (by omega) (by omega), ite_eq_right (by omega)]) i

lemma Joined.dn {s v : ℕ} (h : Joined n s v c) (hs : s ≤ v) (hv : v ≤ n) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) : dn n (th v) c (n + 1 - i) = th s i := by
  rw [dn_th hs hv (fun i h1 h2 => by rw [h i (by omega) (by omega) (by omega), ite_eq_left (by omega)]) (by
    rw [h _ (by omega) (by omega) (by omega), ite_eq_right (by omega)]) _ (by omega), show n + 1 - (n + 1 - i) = i by omega]

/-- The coins connect the positions, and the coin `d` shows the direction. -/
def Link (n s v : ℕ) (c : ℕ → Fin 2) (d : Fin 2) : Prop := Joined n s v c ∧ (s < v → d = 1) ∧ (v < s → d = 0)

lemma ite_dir (d a : Fin 2) : (1 + d) * a + d * a = a := by revert d a; decide

/-- If the positions are connected, we get the indicator of `s` from the indicator of `v`. -/
lemma Link.fst {s v : ℕ} {d : Fin 2} (h : Link n s v c d) (hs : s ≤ n) (hv : v ≤ n) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    (1 + d) * up (th v) c i + d * dn n (th v) c (n + 1 - i) = th s i := by
  obtain ⟨h2, h3, h4⟩ := h
  rcases Nat.lt_trichotomy s v with h | h | h
  · rw [h3 h, h2.dn h.le hv h1 hi, show (1 + 1 : Fin 2) = 0 from rfl, zero_mul, zero_add, one_mul]
  · rw [h2.dn h.le hv h1 hi, h2.up hs h.ge, ite_dir]
  · rw [h4 h, h2.up hs h.le]; simp

/-- And we get the indicator of `v` from the indicator of `s`. -/
lemma Link.snd {s v : ℕ} {d : Fin 2} (h : Link n s v c d) (hs : s ≤ n) (hv : v ≤ n) {i : ℕ} (h1 : 1 ≤ i) (hi : i ≤ n) :
    (1 + d) * dn n (th s) c (n + 1 - i) + d * up (th s) c i = th v i := by
  obtain ⟨h2, h3, h4⟩ := h
  rcases Nat.lt_trichotomy s v with h | h | h
  · rw [h3 h, h2.symm.up hv h.le, show (1 + 1 : Fin 2) = 0 from rfl, zero_mul, zero_add, one_mul]
  · rw [h2.symm.dn h.ge hs h1 hi, h2.symm.up hv h.le, ite_dir]
  · rw [h4 h, h2.symm.dn h.le hs h1 hi]; simp

/-- The indicator of connected positions as a product of functions of single coins -/
def link (n s v : ℕ) (c : ℕ → Fin 2) (d : Fin 2) : Fin 2 := ∏ i ∈ range (n + 2),
  (1 + (1 + th s (i + 1) * th v (i + 1)) * (th s (i - 1) + (1 + th s (i - 1)) * th v (i - 1)) * (c i + (th s i + th v i))) *
    (1 + (th s i + th v i) * (d + th v i))

lemma link_factor (s v i : ℕ) (a : Fin 2) :
    1 + (1 + th s (i + 1) * th v (i + 1)) * (th s (i - 1) + (1 + th s (i - 1)) * th v (i - 1)) * (a + (th s i + th v i)) =
      if min s v ≤ i → i ≤ max s v + 1 → a = if min s v < i ∧ i ≤ max s v then 1 else 0 then 1 else 0 := by
  have h1 : 1 + th s (i + 1) * th v (i + 1) = if min s v ≤ i then 1 else 0 := by unfold th; split_ifs <;> first | rfl | omega
  have h2 : th s (i - 1) + (1 + th s (i - 1)) * th v (i - 1) = if i ≤ max s v + 1 then 1 else 0 := by unfold th; split_ifs <;> first | rfl | omega
  have h3 : th s i + th v i = if min s v < i ∧ i ≤ max s v then 1 else 0 := by unfold th; split_ifs <;> first | rfl | omega
  rw [h1, h2, h3]
  generalize (if min s v < i ∧ i ≤ max s v then 1 else 0 : Fin 2) = b
  by_cases h4 : min s v ≤ i <;> by_cases h5 : i ≤ max s v + 1 <;> simp only [h4, h5, ite_true, ite_false, true_imp_iff, false_imp_iff] <;> revert a b <;> decide

lemma dir_factor (s v i : ℕ) (d : Fin 2) :
    1 + (th s i + th v i) * (d + th v i) = if min s v < i ∧ i ≤ max s v → d = th v i then 1 else 0 := by
  have h3 : th s i + th v i = if min s v < i ∧ i ≤ max s v then 1 else 0 := by unfold th; split_ifs <;> first | rfl | omega
  rw [h3]
  generalize th v i = b
  by_cases h4 : min s v < i ∧ i ≤ max s v <;> simp only [h4, ite_true, ite_false, false_imp_iff] <;> revert d b <;> decide

lemma prod_ind (P : ℕ → Prop) [DecidablePred P] : ∀ M : ℕ, (∏ i ∈ range M, if P i then 1 else 0 : Fin 2) = if ∀ i < M, P i then 1 else 0
  | 0 => by simp
  | M + 1 => by
    rw [prod_range_succ, prod_ind P M, mul_ite, mul_one, mul_zero, ← ite_and]
    exact if_congr ⟨fun ⟨h1, h2⟩ i hi => (Nat.lt_succ_iff_lt_or_eq.1 hi).elim (h2 i) fun h => h ▸ h1, fun h => ⟨h M (by omega), fun i hi => h i (by omega)⟩⟩ rfl rfl

lemma link_eq {s v : ℕ} (hs : s ≤ n) (hv : v ≤ n) (d : Fin 2) [Decidable (Link n s v c d)] : link n s v c d = if Link n s v c d then 1 else 0 := by
  classical
  simp only [link, link_factor, dir_factor]
  rw [prod_mul_distrib, prod_ind, prod_ind, mul_ite, mul_one, mul_zero, ← ite_and]
  refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨h2, fun h => ?_, fun h => ?_⟩, fun ⟨h1, h2, h3⟩ => ⟨fun i hi h => ?_, h1⟩⟩ rfl rfl
  · rw [h1 v (by omega) (by omega), th_of_le le_rfl]
  · rw [h1 s (by omega) (by omega), th_of_lt h]
  · rcases Nat.lt_trichotomy s v with h' | h' | h'
    · rw [h2 h', th_of_le (by omega)]
    · omega
    · rw [h3 h', th_of_lt (by omega)]

/-- The state of the coins as a function on all natural numbers -/
def ext {M : ℕ} (c : Bits (Fin M)) (i : ℕ) : Fin 2 := if h : i < M then c ⟨i, h⟩ else 0

/-- The probabilities of the coins: `2^(-γ)` for the coins that connect positions, and `1/2` for the direction -/
def linkCoins (n : ℕ) (γ : ℝ) : Fin (n + 2) ⊕ Unit → ℝ := Sum.elim (fun _ => 2 ^ (-γ)) fun _ => 1 / 2

lemma prod_segment (lo e f : ℕ) (r : ℝ) : ∏ i ∈ range (lo + 1 + e + 1 + f),
    (if i = lo ∨ i = lo + e + 1 then 1 - r else if lo < i ∧ i ≤ lo + e then r else 1) = (1 - r) ^ 2 * r ^ e := by
  rw [prod_range_add, prod_range_succ, prod_range_add, prod_range_succ]
  have h1 : ∏ i ∈ range lo, (if i = lo ∨ i = lo + e + 1 then 1 - r else if lo < i ∧ i ≤ lo + e then r else 1) = 1 :=
    prod_eq_one fun i hi => by have := mem_range.1 hi; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have h2 : ∏ i ∈ range e, (if lo + 1 + i = lo ∨ lo + 1 + i = lo + e + 1 then 1 - r else if lo < lo + 1 + i ∧ lo + 1 + i ≤ lo + e then r else 1) = r ^ e := by
    rw [prod_congr rfl fun i hi => by have := mem_range.1 hi; rw [ite_eq_right (by omega), ite_eq_left (by omega)], prod_const, card_range]
  have h3 : ∏ i ∈ range f, (if lo + 1 + e + 1 + i = lo ∨ lo + 1 + e + 1 + i = lo + e + 1 then 1 - r else
      if lo < lo + 1 + e + 1 + i ∧ lo + 1 + e + 1 + i ≤ lo + e then r else 1) = 1 :=
    prod_eq_one fun i hi => by rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [h1, h2, h3, ite_eq_left (by omega), ite_eq_left (by omega)]; ring

/-- The probability that the coins connect two positions -/
lemma prob_link {s v : ℕ} (hs : s ≤ n) (hv : v ≤ n) (γ : ℝ) :
    ∑ c : Bits (Fin (n + 2) ⊕ Unit), (weight (linkCoins n γ) c : ℂ) * ((link n s v (ext (c ∘ .inl)) (c (.inr ()))).val : ℂ) = wq γ (s - v) := by
  classical
  let f : Fin (n + 2) ⊕ Unit → Fin 2 → ℂ := Sum.elim
    (fun i a => if min s v ≤ i → (i : ℕ) ≤ max s v + 1 → a = if min s v < i ∧ (i : ℕ) ≤ max s v then 1 else 0 then 1 else 0)
    fun _ a => if (s < v → a = 1) ∧ (v < s → a = 0) then 1 else 0
  have h1 (c : Bits (Fin (n + 2) ⊕ Unit)) : ((link n s v (ext (c ∘ .inl)) (c (.inr ()))).val : ℂ) = ∏ t, f t (c t) := by
    rw [link_eq hs hv, Fintype.prod_sum_type]
    simp only [f, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique, prod_singleton]
    rw [Fintype.prod_boole, mul_ite, mul_one, mul_zero, ← ite_and]
    have h2 : Link n s v (ext (c ∘ .inl)) (c (.inr ())) ↔ ((s < v → c (.inr ()) = 1) ∧ (v < s → c (.inr ()) = 0)) ∧
        ∀ i : Fin (n + 2), min s v ≤ i → (i : ℕ) ≤ max s v + 1 → c (.inl i) = if min s v < i ∧ (i : ℕ) ≤ max s v then 1 else 0 := by
      rw [Link, and_comm]
      refine and_congr_right fun _ => ⟨fun h i h3 h4 => (dite_eq_left i.2).symm.trans (h i i.2 h3 h4), fun h i hi h3 h4 => (dite_eq_left hi).trans (h ⟨i, hi⟩ h3 h4)⟩
    split_ifs with h3 h4 h4
    · rfl
    · exact absurd (h2.1 h3) h4
    · exact absurd (h2.2 h4) h3
    · rfl
  simp only [h1]
  rw [sum_weight_prod, Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit)]
  set r := (2 : ℝ) ^ (-γ) with hr
  obtain ⟨e, he⟩ : ∃ e, max s v = min s v + e := Nat.exists_eq_add_of_le (min_le_max)
  obtain ⟨f, hf⟩ : ∃ f, n + 2 = min s v + 1 + e + 1 + f := Nat.exists_eq_add_of_le (by omega)
  have h2 (i : ℕ) : ((1 - (r : ℂ)) * (if min s v ≤ i → i ≤ max s v + 1 → (0 : Fin 2) = if min s v < i ∧ i ≤ max s v then 1 else 0 then 1 else 0) +
      (r : ℝ) * (if min s v ≤ i → i ≤ max s v + 1 → (1 : Fin 2) = if min s v < i ∧ i ≤ max s v then 1 else 0 then 1 else 0) : ℂ) =
      ((if i = min s v ∨ i = min s v + e + 1 then 1 - r else if min s v < i ∧ i ≤ min s v + e then r else 1 : ℝ) : ℂ) := by
    rw [he]
    by_cases h3 : i = min s v ∨ i = min s v + e + 1
    · have h5 : ¬(min s v < i ∧ i ≤ min s v + e) := by omega
      rw [ite_eq_left h3, ite_eq_left fun _ _ => (ite_eq_right h5).symm, ite_eq_right fun h => absurd ((h (by omega) (by omega)).trans (ite_eq_right h5)) (by decide)]
      push_cast; ring
    · rw [ite_eq_right h3]
      by_cases h4 : min s v < i ∧ i ≤ min s v + e
      · rw [ite_eq_left (c := min s v < i ∧ i ≤ min s v + e) (t := r) h4, ite_eq_right fun h => absurd ((h (by omega) (by omega)).trans (ite_eq_left h4)) (by decide),
          ite_eq_left fun _ _ => (ite_eq_left h4).symm]
        ring
      · rw [ite_eq_right (c := min s v < i ∧ i ≤ min s v + e) (t := r) h4, ite_eq_left fun _ _ => by omega, ite_eq_left fun _ _ => by omega]; push_cast; ring
  have h3 : ((1 - ((1 / 2 : ℝ) : ℂ)) * (if (s < v → (0 : Fin 2) = 1) ∧ (v < s → (0 : Fin 2) = 0) then 1 else 0) +
      ((1 / 2 : ℝ) : ℝ) * (if (s < v → (1 : Fin 2) = 1) ∧ (v < s → (1 : Fin 2) = 0) then 1 else 0) : ℂ) = ((if (s : ℤ) - v = 0 then 1 else 1 / 2 : ℝ) : ℂ) := by
    rcases Nat.lt_trichotomy s v with h | h | h
    · rw [ite_eq_right fun h' => absurd (h'.1 h) (by decide), ite_eq_left ⟨fun _ => rfl, fun h' => by omega⟩, ite_eq_right (by omega)]; push_cast; ring
    · rw [ite_eq_left ⟨fun h' => by omega, fun h' => by omega⟩, ite_eq_left ⟨fun h' => by omega, fun h' => by omega⟩, ite_eq_left (by omega)]; push_cast; ring
    · rw [ite_eq_left ⟨fun h' => by omega, fun h' => rfl⟩, ite_eq_right fun h' => absurd (h'.2 h) (by decide), ite_eq_right (by omega)]; push_cast; ring
  refine (congr_arg₂ (· * ·) (prod_congr rfl fun (i : Fin (n + 2)) _ => h2 i) h3).trans ?_
  rw [Fin.prod_univ_eq_prod_range (fun i => ((if i = min s v ∨ i = min s v + e + 1 then 1 - r else if min s v < i ∧ i ≤ min s v + e then r else 1 : ℝ) : ℂ)) (n + 2),
    hf, ← Complex.ofReal_prod, prod_segment]
  have h4 : r ^ e = 2 ^ (-(γ * |(((s : ℤ) - v : ℤ) : ℝ)|)) := by
    rw [show |(((s : ℤ) - v : ℤ) : ℝ)| = e by
      rw [← Int.cast_abs, show |(s : ℤ) - v| = e by rw [abs_eq_max_neg]; omega]; norm_cast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [wq, ← h4]
  push_cast; ring

end Jacobi
