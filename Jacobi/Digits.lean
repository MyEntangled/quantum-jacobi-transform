import Jacobi.Boolean

noncomputable section

namespace Jacobi

variable {X : Type*} {F F' G : Set (X → Fin 2)} {W w v k : ℕ}

/-! ### The binary digits of integers -/

/-- The digit `i` of the integer `z`. Negative integers have infinitely many digits `1`. -/
def digit (z : ℤ) (i : ℕ) : Fin 2 := ((z / 2 ^ i : ℤ) : ZMod 2)

/-- All digits of the function `z` are in the set `F`. -/
def Has (F : Set (X → Fin 2)) (z : X → ℤ) : Prop := ∀ i, (fun x => digit (z x) i) ∈ F

/-- The values of `z` are in the interval `[-2^W, 2^W)`. -/
def Small (W : ℕ) (z : X → ℤ) : Prop := ∀ x, -2 ^ W ≤ z x ∧ z x < 2 ^ W

/-- The set contains the constants `0` and `1`. -/
def HasConst (F : Set (X → Fin 2)) : Prop := (fun _ => 0) ∈ F ∧ (fun _ => 1) ∈ F

lemma digit_succ (z : ℤ) (i : ℕ) : digit z (i + 1) = digit (z / 2) i := by
  rw [digit, digit, Int.ediv_ediv_of_nonneg (by norm_num), pow_succ']

lemma digit_shift (z : ℤ) (s i : ℕ) : digit (z / 2 ^ s) i = digit z (s + i) := by
  rw [digit, digit, Int.ediv_ediv_of_nonneg (by positivity), pow_add]

lemma digit_zero_add (z : ℤ) (y : ℤ) : digit (2 * z + y) 0 = digit y 0 := by
  simp only [digit, pow_zero, Int.ediv_one]
  push_cast
  rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]

lemma two_mul_div_add (z : ℤ) (b : Fin 2) : (2 * z + (b.val : ℤ)) / 2 = z := by omega

lemma digit_val (b : Fin 2) : digit (b.val : ℤ) 0 = b := by revert b; decide

lemma eq_two_mul_add (z : ℤ) : z = 2 * (z / 2) + ((digit z 0).val : ℤ) := by
  have h : ((digit z 0).val : ℤ) = z % 2 := by
    rw [digit, pow_zero, Int.ediv_one]
    exact ZMod.val_intCast (n := 2) z
  omega

lemma digit_of_small {z : ℤ} (h1 : -1 ≤ z) (h2 : z < 1) (i : ℕ) : digit z i = digit z 0 := by
  obtain rfl | rfl : z = 0 ∨ z = -1 := by omega
  · simp [digit]
  · have h3 : (0 : ℤ) < 2 ^ i := by positivity
    have h4 : (-1 : ℤ) / 2 ^ i = -1 := ((Int.ediv_emod_unique (r := 2 ^ i - 1) h3).2 ⟨by ring, by omega, by omega⟩).1
    simp [digit, h4]

lemma Small.div (h : Small (w + 1) z) : Small w fun x => z x / 2 := fun x => by
  have := h x; rw [pow_succ] at this; show -2 ^ w ≤ z x / 2 ∧ z x / 2 < 2 ^ w; omega

lemma Small.mono {z : X → ℤ} (h : Small w z) (hw : w ≤ v) : Small v z := fun x => by
  have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 2 by norm_num) hw; have := h x; omega

lemma Has.mono {z : X → ℤ} (h : Has F z) (hF : F ⊆ G) : Has G z := fun i => hF (h i)

lemma Has.div {z : X → ℤ} (h : Has F z) (s : ℕ) : Has F fun x => z x / 2 ^ s := fun i => by
  simpa only [digit_shift] using h (s + i)

lemma Has.div_two {z : X → ℤ} (h : Has F z) : Has F fun x => z x / 2 := by simpa using h.div 1

lemma HasConst.mono (h : HasConst F) (hF : F ⊆ G) : HasConst G := ⟨hF h.1, hF h.2⟩

lemma Has.const (h : HasConst F) (c : ℤ) : Has F fun _ => c := fun i => by
  have key : ∀ b : Fin 2, (fun _ : X => b) ∈ F := fun b => by
    obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
    exacts [h.1, h.2]
  exact key _

lemma Has.two_mul_add {z : X → ℤ} {b : X → Fin 2} (h : Has F z) (hb : b ∈ F) : Has F fun x => 2 * z x + ((b x).val : ℤ)
  | 0 => by simpa only [digit_zero_add, digit_val] using hb
  | i + 1 => by simpa only [digit_succ, two_mul_div_add] using h i

/-- The digits of a small integer are the digits up to `W`. -/
lemma Has.of_digits {z : X → ℤ} (hz : Small W z) (h : ∀ i ≤ W, (fun x => digit (z x) i) ∈ F) : Has F z := fun i => by
  by_cases hi : i ≤ W
  · exact h i hi
  · have h1 (x : X) : digit (z x) i = digit (z x) W := by
      obtain ⟨j, rfl⟩ : ∃ j, i = W + j := ⟨i - W, by omega⟩
      have h2 : (0 : ℤ) < 2 ^ W := by positivity
      have h3 : z x / 2 ^ W < 1 := Int.ediv_lt_of_lt_mul h2 (by simpa using (hz x).2)
      have h4 : -1 ≤ z x / 2 ^ W := Int.le_ediv_of_mul_le h2 (by simpa using (hz x).1)
      rw [← digit_shift, digit_of_small h4 h3, digit_shift, add_zero]
    simp only [h1]; exact h W le_rfl

lemma step_add {u v : X → Fin 2} (h : HasConst F) (hu : u ∈ F) (hv : v ∈ F) : Comp F 1 {fun x => u x + v x} := by
  simpa using Comp.step hu hv h.2

lemma step_mul {u v : X → Fin 2} (h : HasConst F) (hu : u ∈ F) (hv : v ∈ F) : Comp F 1 {fun x => u x * v x} := by
  simpa using Comp.step h.1 hu hv

/-- One step of the addition with carry -/
lemma add_step (h : HasConst F) {a b c : X → Fin 2} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) :
    Comp F 4 {fun x => c x + (a x + c x) * (b x + c x), fun x => a x + c x + b x} := by
  have h1 := (step_add h ha hc).union (step_add h hb hc)
  have h2 := h.mono (Set.subset_union_left (s := F) (t := {fun x => a x + c x} ∪ {fun x => b x + c x}))
  refine (h1.trans (Comp.union (Comp.step (.inl hc) (.inr (.inl rfl)) (.inr (.inr rfl)))
    (step_add h2 (.inr (.inl rfl)) (.inl hb)))).mono subset_rfl le_rfl ?_
  rintro f (rfl | rfl)
  exacts [.inr (.inl rfl), .inr (.inr rfl)]

lemma add_carry (a b : ℤ) (c : Fin 2) : a + b + (c.val : ℤ) = 2 * (a / 2 + b / 2 +
    ((c + (digit a 0 + c) * (digit b 0 + c) : Fin 2).val : ℤ)) + ((digit a 0 + c + digit b 0 : Fin 2).val : ℤ) := by
  have key : ∀ a₀ b₀ c : Fin 2, (a₀.val : ℤ) + b₀.val + c.val =
      2 * ((c + (a₀ + c) * (b₀ + c) : Fin 2).val : ℤ) + ((a₀ + c + b₀ : Fin 2).val : ℤ) := by decide
  linarith [eq_two_mul_add a, eq_two_mul_add b, key (digit a 0) (digit b 0) c]

lemma digit_carry {a b : ℤ} (ha : -1 ≤ a ∧ a < 1) (hb : -1 ≤ b ∧ b < 1) (c : Fin 2) (i : ℕ) :
    digit (a / 2 + b / 2 + ((c + (digit a 0 + c) * (digit b 0 + c) : Fin 2).val : ℤ)) i =
      digit a 0 + digit b 0 + (c + (digit a 0 + c) * (digit b 0 + c)) := by
  have key : ∀ a ∈ ({0, -1} : Finset ℤ), ∀ b ∈ ({0, -1} : Finset ℤ), ∀ c : Fin 2,
      -1 ≤ a / 2 + b / 2 + ((c + (digit a 0 + c) * (digit b 0 + c) : Fin 2).val : ℤ) ∧
      a / 2 + b / 2 + ((c + (digit a 0 + c) * (digit b 0 + c) : Fin 2).val : ℤ) < 1 ∧
      digit (a / 2 + b / 2 + ((c + (digit a 0 + c) * (digit b 0 + c) : Fin 2).val : ℤ)) 0 =
        digit a 0 + digit b 0 + (c + (digit a 0 + c) * (digit b 0 + c)) := by decide
  obtain ⟨h1, h2, h3⟩ := key a (by simp; omega) b (by simp; omega) c
  rw [digit_of_small h1 h2, h3]

/-- The digits of `z` can be computed from the functions in `F` with at most `k` steps. -/
def Calc (F : Set (X → Fin 2)) (k : ℕ) (z : X → ℤ) : Prop := ∃ G, Comp F k G ∧ Has (F ∪ G) z

variable {a b z : X → ℤ} {c : X → Fin 2}

lemma Calc.bind (h : Calc F k a) (h' : ∀ F', F ⊆ F' → Has F' a → Calc F' v z) : Calc F (k + v) z := by
  obtain ⟨G, h1, h2⟩ := h
  obtain ⟨G', h3, h4⟩ := h' _ Set.subset_union_left h2
  exact ⟨G ∪ G', h1.trans h3, by rwa [← Set.union_assoc]⟩

lemma Calc.mono (h : Calc F k z) (hk : k ≤ v) : Calc F v z :=
  let ⟨G, h1, h2⟩ := h; ⟨G, h1.mono subset_rfl hk subset_rfl, h2⟩

lemma Calc.congr (h : Calc F k a) (h' : ∀ x, a x = z x) : Calc F k z := funext h' ▸ h

lemma Has.calc (h : Has F z) : Calc F 0 z := ⟨∅, .of_subset (Set.empty_subset _), by simpa using h⟩

/-- **Addition** of two integers and a digit -/
lemma Calc.add : ∀ {w : ℕ} {F : Set (X → Fin 2)} {a b : X → ℤ} {c : X → Fin 2}, HasConst F → Small w a → Small w b →
    Has F a → Has F b → c ∈ F → Calc F (5 * w + 7) fun x => a x + b x + ((c x).val : ℤ) := by
  intro w
  induction w with
  | zero =>
    intro F a b c h ha hb ha' hb' hc
    have h1 := add_step h (ha' 0) (hb' 0) hc
    have h2 := (step_add h (ha' 0) (hb' 0)).union h1
    have h3 := h2.trans (step_add (h.mono Set.subset_union_left) (.inr (.inl rfl)) (.inr (.inr (.inl rfl))))
    refine ⟨_, h3.mono subset_rfl (by norm_num) subset_rfl, fun i => ?_⟩
    simp only [add_carry (a _)]
    rcases i with _ | i
    · simp only [digit_zero_add, digit_val]
      exact .inr (.inl (.inr (.inr rfl)))
    · simp only [digit_succ, two_mul_div_add]
      have h4 (x : X) := digit_carry (by simpa using ha x) (by simpa using hb x) (c x) i
      simp only [h4]
      exact .inr (.inr rfl)
  | succ w ih =>
    intro F a b c h ha hb ha' hb' hc
    have h1 := add_step h (ha' 0) (hb' 0) hc
    obtain ⟨G, h2, h3⟩ := ih (h.mono Set.subset_union_left) ha.div hb.div (ha'.div_two.mono Set.subset_union_left)
      (hb'.div_two.mono Set.subset_union_left) (Set.mem_union_right F (Set.mem_insert (fun x => c x +
        (digit (a x) 0 + c x) * (digit (b x) 0 + c x)) {fun x => digit (a x) 0 + c x + digit (b x) 0}))
    refine ⟨_, (h1.trans h2).mono subset_rfl (by omega) subset_rfl, ?_⟩
    simp only [add_carry (a _)]
    exact Has.two_mul_add (h3.mono (by rw [Set.union_assoc])) (Set.mem_union_right _ (.inl (.inr rfl)))

/-- A computation of all digits up to `W`, one after the other -/
lemma Calc.of_digits (hz : Small W z) (h : ∀ i ≤ W, Comp F k {fun x => digit (z x) i}) : Calc F ((W + 1) * k) z := by
  have h1 := Comp.biUnion (Finset.range (W + 1)) (fun i => {fun x => digit (z x) i}) fun i hi =>
    h i (by simpa [Nat.lt_succ_iff] using hi)
  rw [Finset.card_range] at h1
  refine ⟨_, h1, Has.of_digits hz fun i hi => .inr ?_⟩
  simp only [Set.mem_iUnion]
  exact ⟨i, Finset.mem_range.2 (by omega), rfl⟩

lemma digit_mul (b : Fin 2) (z : ℤ) (i : ℕ) : digit (b.val * z) i = b * digit z i := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  · simp only [digit, Fin.val_zero, Nat.cast_zero, zero_mul, Int.zero_ediv, Int.cast_zero]
    exact (zero_mul _).symm
  · simp

lemma digit_not (z : ℤ) : ∀ i, digit (-1 - z) i = 1 + digit z i := by
  intro i
  induction i generalizing z with
  | zero => simp only [digit, pow_zero, Int.ediv_one]; push_cast; rw [show (-1 : ZMod 2) = 1 from rfl, CharTwo.sub_eq_add]; rfl
  | succ i ih => rw [digit_succ, digit_succ, ← ih]; congr 1; omega

lemma small_digit_mul (hz : Small W z) : Small W fun x => ((c x).val : ℤ) * z x := fun x => by
  have h1 := hz x
  have h2 : (0 : ℤ) < 2 ^ W := by positivity
  obtain h | h : c x = 0 ∨ c x = 1 := by generalize c x = d; revert d; decide
  all_goals dsimp only; rw [h]
  · simp
  · simpa using h1

lemma small_not (hz : Small W z) : Small W fun x => -1 - z x := fun x => by have := hz x; dsimp only; omega

/-- **Multiplication** of two integers -/
lemma Calc.mul (h : HasConst F) (ha : Small w a) (ha' : Has F a) : ∀ {v : ℕ} {b : X → ℤ}, Small v b → Has F b →
    Calc F ((v + 1) * (6 * (w + v) + 20)) fun x => a x * b x := by
  have hw : (0 : ℤ) < 2 ^ w := by positivity
  intro v
  induction v with
  | zero =>
    intro b hb hb'
    have h1 : Calc F ((w + 1) * 1) fun x => ((digit (b x) 0).val : ℤ) * (-1 - a x) :=
      Calc.of_digits (small_digit_mul (small_not ha)) fun i _ => by
        simp only [digit_mul, digit_not, mul_add, mul_one]
        exact Comp.step (hb' 0) (hb' 0) (ha' i)
    have h2 : Calc F ((w + 1) * 1 + (5 * w + 7)) fun x => ((digit (b x) 0).val : ℤ) * (-1 - a x) + 0 + (digit (b x) 0).val :=
      h1.bind fun F' hF h2 => Calc.add (h.mono hF) (small_digit_mul (small_not ha)) (fun _ => by omega) h2
        (Has.const (h.mono hF) 0) (hF (hb' 0))
    refine (h2.congr fun x => ?_).mono (by omega)
    have h3 := hb x
    have h4 := eq_two_mul_add (b x)
    rw [pow_zero] at h3
    obtain h5 | h5 : b x = 0 ∨ b x = -1 := by omega
    · rw [h5] at h4 ⊢; simp [digit]
    · have h6 : digit (-1) 0 = 1 := rfl
      rw [h5, h6]; simp; ring
  | succ v ih =>
    intro b hb hb'
    have h1 := ih hb.div hb'.div_two
    have h2 : Small (w + v + 2) fun x => 2 * (a x * (b x / 2)) := fun x => by
      have h3 := ha x
      have h4 := hb.div x
      have h5 : |a x * (b x / 2)| ≤ 2 ^ (w + v) := by
        rw [abs_mul, pow_add]
        exact mul_le_mul (abs_le.2 ⟨h3.1, h3.2.le⟩) (abs_le.2 ⟨h4.1, h4.2.le⟩) (abs_nonneg _) hw.le
      have h6 : (0 : ℤ) < 2 ^ (w + v) := by positivity
      rw [pow_add _ _ 2]
      constructor <;> linarith [abs_le.1 h5]
    have h3 : Calc F _ fun x => 2 * (a x * (b x / 2)) + ((digit (b x) 0).val : ℤ) * a x + (0 : Fin 2).val :=
      h1.bind fun F' hF h3 => (Calc.of_digits (k := 1) (small_digit_mul (c := fun x => digit (b x) 0) ha) fun i _ => by
        simp only [digit_mul]
        exact step_mul (h.mono hF) (hF (hb' 0)) (hF (ha' i))).bind fun F'' hF' h4 =>
          Calc.add (h.mono (hF.trans hF')) h2 ((small_digit_mul ha).mono (by omega))
            (by simpa using (h3.mono hF').two_mul_add (h.mono (hF.trans hF')).1) h4 (h.mono (hF.trans hF')).1
    refine (h3.congr fun x => ?_).mono ?_
    · rw [Fin.val_zero, Nat.cast_zero, add_zero]
      linear_combination (-(a x)) * eq_two_mul_add (b x)
    · nlinarith

/-- **Selection.** At most one of the digits `e j` is `1`, and we select the corresponding integer. -/
lemma Calc.sum {ι : Type*} (s : Finset ι) {e : ι → X → Fin 2} {f : ι → X → ℤ} (h : HasConst F) (he : ∀ j ∈ s, e j ∈ F)
    (hf : ∀ j ∈ s, Has F (f j)) (hz : Small W fun x => ∑ j ∈ s, ((e j x).val : ℤ) * f j x)
    (he' : ∀ x, ∀ i ∈ s, ∀ j ∈ s, e i x = 1 → e j x = 1 → i = j) :
    Calc F ((W + 1) * s.card) fun x => ∑ j ∈ s, ((e j x).val : ℤ) * f j x := by
  classical
  refine .of_digits hz fun i _ => ?_
  have h1 (x : X) : digit (∑ j ∈ s, ((e j x).val : ℤ) * f j x) i = ∑ j ∈ s, e j x * digit (f j x) i := by
    by_cases h2 : ∃ j ∈ s, e j x = 1
    · obtain ⟨j, hj, h3⟩ := h2
      have h4 : ∀ k ∈ s, k ≠ j → e k x = 0 := fun k hk hkj => by
        have h5 : e k x ≠ 1 := fun h5 => hkj (he' x k hk j hj h5 h3)
        revert h5; generalize e k x = d; revert d; decide
      rw [Finset.sum_eq_single_of_mem j hj fun k hk hkj => by rw [h4 k hk hkj]; simp,
        Finset.sum_eq_single_of_mem j hj fun k hk hkj => by rw [h4 k hk hkj, zero_mul], digit_mul]
    · have h4 : ∀ k ∈ s, e k x = 0 := fun k hk => by
        have h5 : e k x ≠ 1 := fun h5 => h2 ⟨k, hk, h5⟩
        revert h5; generalize e k x = d; revert d; decide
      rw [Finset.sum_eq_zero fun k hk => by rw [h4 k hk]; simp, Finset.sum_eq_zero fun k hk => by rw [h4 k hk, zero_mul]]
      simp [digit]
  simp only [h1]
  clear h1 he' hz
  induction s using Finset.induction with
  | empty => simpa using Comp.of_subset (Set.singleton_subset_iff.2 h.1)
  | insert j s hj ih =>
    have h2 := ih (fun k hk => he k (Finset.mem_insert_of_mem hk)) fun k hk => hf k (Finset.mem_insert_of_mem hk)
    refine (h2.trans (Comp.step (.inr rfl) (.inl (he j (Finset.mem_insert_self _ _)))
      (.inl (hf j (Finset.mem_insert_self _ _) i)))).mono subset_rfl (Finset.card_insert_of_notMem hj).ge ?_
    simp only [Finset.sum_insert hj, add_comm (e j _ * _)]
    exact Set.subset_union_right

/-- The integer in `[-2^W, 2^W)` that is congruent to `z` -/
def wrap (W : ℕ) (z : ℤ) : ℤ := (z + 2 ^ W) % 2 ^ (W + 1) - 2 ^ W

lemma small_wrap (W : ℕ) (z : X → ℤ) : Small W fun x => wrap W (z x) := fun x => by
  have h1 : (0 : ℤ) < 2 ^ (W + 1) := by positivity
  have h2 := Int.emod_nonneg (z x + 2 ^ W) h1.ne'
  have h3 := Int.emod_lt_of_pos (z x + 2 ^ W) h1
  rw [pow_succ] at h3
  simp only [wrap]; constructor <;> omega

lemma wrap_eq {z : ℤ} (h1 : -2 ^ W ≤ z) (h2 : z < 2 ^ W) : wrap W z = z := by
  rw [wrap, Int.emod_eq_of_lt (by omega) (by rw [pow_succ]; omega)]; ring

lemma Has.wrap (h : Has F z) (W : ℕ) : Has F fun x => wrap W (z x) := by
  refine .of_digits (small_wrap W z) fun i hi => ?_
  have h1 (x : X) : digit (Jacobi.wrap W (z x)) i = digit (z x) i := by
    obtain ⟨j, rfl⟩ : ∃ j, W = i + j := ⟨W - i, by omega⟩
    have h2 : Jacobi.wrap (i + j) (z x) = z x + 2 ^ i * (2 ^ (j + 1) * (-((z x + 2 ^ (i + j)) / 2 ^ (i + j + 1)))) := by
      have := Int.emod_add_mul_ediv (z x + 2 ^ (i + j)) (2 ^ (i + j + 1))
      rw [Jacobi.wrap]
      linear_combination this
    rw [digit, h2, Int.add_mul_ediv_left _ _ (by positivity), digit]
    push_cast
    rw [pow_succ, show (2 : ZMod 2) = 0 from rfl]
    simp
    rfl
  simp only [h1]; exact h i

/-- The digits of a small integer form a short list. -/
lemma Has.exists_list (h : Has F z) (hz : Small W z) :
    ∃ l : List (X → Fin 2), l.length = W + 1 ∧ (∀ f ∈ l, f ∈ F) ∧ Has {f | f ∈ l} z :=
  ⟨(List.range (W + 1)).map fun i x => digit (z x) i, by simp, by simpa using fun i _ => h i,
    .of_digits hz fun i hi => List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩⟩

lemma Reach.keep {g r : ℕ} (h : Reach w F g r G) (hz : Calc G k z) (hk : k ≤ w) (hz' : Small W z) :
    ∃ G', Reach w F (g + 12 * k + 3 * (W + 1)) (r + (W + 1)) G' ∧ G ⊆ G' ∧ Has G' z := by
  obtain ⟨H, h1, h2⟩ := hz
  obtain ⟨l, h3, h4, h5⟩ := h2.exists_list hz'
  exact ⟨_, h3 ▸ h.stage l h1 hk h4, Set.subset_union_left, h5.mono Set.subset_union_right⟩

/-- Integers that we compute one after the other -/
lemma Reach.loop {g r : ℕ} (h : Reach w F g r G) {z : ℕ → X → ℤ} (hk : k ≤ w) : ∀ {M : ℕ}, (∀ m < M, Small W (z m)) →
    (∀ m < M, ∀ G', G ⊆ G' → (∀ m' < m, Has G' (z m')) → Calc G' k (z m)) →
    ∃ G', Reach w F (g + M * (12 * k + 3 * (W + 1))) (r + M * (W + 1)) G' ∧ G ⊆ G' ∧ ∀ m < M, Has G' (z m)
  | 0, _, _ => ⟨G, by simpa using h, subset_rfl, by simp⟩
  | M + 1, h1, h2 => by
    obtain ⟨G₁, h3, h4, h5⟩ := h.loop hk (M := M) (fun m hm => h1 m (by omega)) fun m hm => h2 m (by omega)
    obtain ⟨G₂, h6, h7, h8⟩ := h3.keep (h2 M (by omega) G₁ h4 h5) hk (h1 M (by omega))
    refine ⟨G₂, by convert h6 using 1 <;> ring, h4.trans h7, fun m hm => ?_⟩
    obtain h9 | rfl : m < M ∨ m = M := by omega
    exacts [(h5 m h9).mono h7, h8]

lemma Reach.mono_left (h : Reach w F k v G) (hw : w ≤ W) (hF : F ⊆ F') : ∃ G', Reach W F' k v G' ∧ G ⊆ G' ∧ F' ⊆ G' := by
  induction h with
  | refl => exact ⟨F', .refl _ _, hF, subset_rfl⟩
  | @stage _ _ _ _ H l _ h2 h3 h4 ih =>
    obtain ⟨G', h5, h6, h7⟩ := ih
    refine ⟨_, h5.stage (H := H) l (h2.mono h6 le_rfl subset_rfl) (h3.trans hw) fun f hf => ?_,
      Set.union_subset_union_left _ h6, h7.trans Set.subset_union_left⟩
    exact (h4 f hf).imp (fun h => h6 h) id

lemma Reach.trans {g r : ℕ} (h : Reach w F g r G) (h' : Reach w G k v F') : Reach w F (g + k) (r + v) F' := by
  induction h' with
  | refl => exact h.add _ _
  | stage l _ h2 h3 h4 ih => simpa only [add_assoc] using ih.stage l h2 h3 h4

lemma Reach.union {g r : ℕ} {H : Set (X → Fin 2)} (h : Reach w F g r G) (h' : Reach w F k v H) (hF : F ⊆ G) :
    ∃ G', Reach w F (g + k) (r + v) G' ∧ G ⊆ G' ∧ H ⊆ G' := by
  obtain ⟨G', h1, h2, h3⟩ := h'.mono_left le_rfl hF
  exact ⟨G', h.trans h1, h3, h2⟩

lemma Reach.subset {g r : ℕ} (h : Reach w F g r G) : F ⊆ G := by
  induction h with
  | refl => exact subset_rfl
  | stage l _ _ _ _ ih => exact ih.trans Set.subset_union_left

lemma Reach.iUnion {ι : Type*} {g r : ℕ} (s : Finset ι) {G : ι → Set (X → Fin 2)} (h : ∀ j ∈ s, Reach w F g r (G j)) :
    ∃ G', Reach w F (s.card * g) (s.card * r) G' ∧ F ⊆ G' ∧ ∀ j ∈ s, G j ⊆ G' := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨F, .refl _ _, subset_rfl, by simp⟩
  | insert a s ha ih =>
    obtain ⟨G₁, h1, h2, h3⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨G₂, h4, h5, h6⟩ := h1.union (h a (Finset.mem_insert_self _ _)) h2
    refine ⟨G₂, by rw [Finset.card_insert_of_notMem ha]; convert h4 using 1 <;> ring, h2.trans h5, fun j hj => ?_⟩
    obtain rfl | hj := Finset.mem_insert.1 hj
    exacts [h6, (h3 j hj).trans h5]

lemma Has.mul_two_pow (hF : HasConst F) (h : Has F z) : ∀ s : ℕ, Has F fun x => z x * 2 ^ s
  | 0 => by simpa using h
  | s + 1 => by
    have h1 := (h.mul_two_pow hF s).two_mul_add hF.1
    simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h1
    convert h1 using 2 with x; ring

lemma Small.mul_two_pow (h : Small W z) (s : ℕ) : Small (W + s) fun x => z x * 2 ^ s := fun x => by
  have h1 := h x
  have h2 : (0 : ℤ) < 2 ^ s := by positivity
  rw [pow_add]; constructor <;> nlinarith

lemma Small.div_two_pow (h : Small W z) (s : ℕ) : Small W fun x => z x / 2 ^ s := fun x => by
  have h1 := h x
  have h2 : (1 : ℤ) ≤ 2 ^ s := one_le_pow₀ (by norm_num)
  exact ⟨Int.le_ediv_of_mul_le (by omega) (by nlinarith), Int.ediv_lt_of_lt_mul (by omega) (by nlinarith)⟩

lemma abs_le_of_small {x : X} (h : Small W z) : |z x| ≤ 2 ^ W := abs_le.2 ⟨(h x).1, (h x).2.le⟩

lemma small_of_abs_lt (h : ∀ x, |z x| < 2 ^ W) : Small W z := fun x => ⟨(abs_lt.1 (h x)).1.le, (abs_lt.1 (h x)).2⟩

/-- Sums of products -/
lemma Calc.sum_mul {ι : Type*} (s : Finset ι) {P Q : ι → X → ℤ} (h : HasConst F) (hP : ∀ j ∈ s, Small w (P j) ∧ Has F (P j))
    (hQ : ∀ j ∈ s, Small v (Q j) ∧ Has F (Q j)) : Calc F (s.card * ((v + 1) * (6 * (w + v) + 20) + 5 * (w + v + s.card) + 7))
      (fun x => ∑ j ∈ s, P j x * Q j x) ∧ ∀ x, |∑ j ∈ s, P j x * Q j x| ≤ s.card * 2 ^ (w + v) := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨by simpa using (Has.const h 0).calc, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hP j (Finset.mem_insert_of_mem hj)) fun j hj => hQ j (Finset.mem_insert_of_mem hj)
    obtain ⟨h3, h4⟩ := hP a (Finset.mem_insert_self _ _)
    obtain ⟨h5, h6⟩ := hQ a (Finset.mem_insert_self _ _)
    have h7 (x : X) : |P a x * Q a x| ≤ 2 ^ (w + v) := by
      rw [abs_mul, pow_add]
      exact mul_le_mul (abs_le_of_small h3) (abs_le_of_small h5) (abs_nonneg _) (by positivity)
    have h8 : (0 : ℤ) < 2 ^ (w + v) := by positivity
    have h9 : ((s.card : ℤ) + 1) ≤ 2 ^ s.card := by exact_mod_cast Nat.lt_two_pow_self
    have h10 : Small (w + v + s.card + 1) fun x => ∑ j ∈ s, P j x * Q j x := small_of_abs_lt fun x => (h2 x).trans_lt (by
      rw [pow_succ, pow_add _ (w + v)]; nlinarith)
    have h11 : Small (w + v + s.card + 1) fun x => P a x * Q a x := small_of_abs_lt fun x => (h7 x).trans_lt (by
      rw [pow_succ, pow_add _ (w + v)]; nlinarith)
    rw [Finset.card_insert_of_notMem ha]
    constructor
    · have h12 : Calc F _ fun x => P a x * Q a x + ∑ j ∈ s, P j x * Q j x + ((0 : Fin 2).val : ℤ) :=
        h1.bind fun F' hF h12 => ((Calc.mul (h.mono hF) h3 (h4.mono hF) h5 (h6.mono hF))).bind fun F'' hF' h13 =>
          Calc.add (h.mono (hF.trans hF')) h11 h10 h13 (h12.mono hF') (h.mono (hF.trans hF')).1
      refine (h12.congr fun x => ?_).mono ?_
      · rw [Finset.sum_insert ha]; simp
      · nlinarith
    · intro x
      rw [Finset.sum_insert ha]
      refine (abs_add_le _ _).trans ?_
      push_cast; linarith [h2 x, h7 x]

lemma Calc.wrap (h : Calc F k z) (W : ℕ) : Calc F k fun x => Jacobi.wrap W (z x) :=
  let ⟨G, h1, h2⟩ := h; ⟨G, h1, h2.wrap W⟩

lemma Calc.div (h : Calc F k z) (s : ℕ) : Calc F k fun x => z x / 2 ^ s :=
  let ⟨G, h1, h2⟩ := h; ⟨G, h1, h2.div s⟩

lemma abs_ediv_sub_le (z : ℤ) (s : ℕ) : |((z / 2 ^ s : ℤ) : ℝ) - z / 2 ^ s| ≤ 1 := by
  have h1 : (0 : ℤ) < 2 ^ s := by positivity
  have h2 : ((z / 2 ^ s : ℤ) : ℝ) * 2 ^ s ≤ z := by exact_mod_cast Int.ediv_mul_le _ h1.ne'
  have h3 : (z : ℝ) < ((z / 2 ^ s : ℤ) + 1) * 2 ^ s := by exact_mod_cast Int.lt_ediv_add_one_mul_self _ h1
  have h4 : (0 : ℝ) < 2 ^ s := by positivity
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, div_le_iff₀ h4]; linarith
  · rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ h4]; linarith

/-- The integer in `[-2^W, 2^W)` with given digits -/
def ofDigits : ℕ → (ℕ → Fin 2) → ℤ
  | 0, d => -((d 0).val : ℤ)
  | W + 1, d => 2 * ofDigits W (fun l => d (l + 1)) + ((d 0).val : ℤ)

lemma small_ofDigits : ∀ (W : ℕ) (d : ℕ → Fin 2), -2 ^ W ≤ ofDigits W d ∧ ofDigits W d < 2 ^ W
  | 0, d => by rw [ofDigits, pow_zero]; omega
  | W + 1, d => by have := small_ofDigits W fun l => d (l + 1); rw [ofDigits, pow_succ]; omega

lemma digit_ofDigits : ∀ {W i : ℕ} (d : ℕ → Fin 2), i ≤ W → digit (ofDigits W d) i = d i
  | 0, i, d, h => by
    obtain rfl : i = 0 := by omega
    rw [ofDigits]; generalize d 0 = b; revert b; decide
  | W + 1, 0, d, _ => by rw [ofDigits, digit_zero_add, digit_val]
  | W + 1, i + 1, d, h => by rw [ofDigits, digit_succ, two_mul_div_add, digit_ofDigits _ (by omega)]

lemma ofDigits_digit : ∀ {W : ℕ} {z : ℤ}, -2 ^ W ≤ z → z < 2 ^ W → ofDigits W (digit z) = z
  | 0, z, h1, h2 => by
    rw [pow_zero] at h1 h2
    obtain rfl | rfl : z = 0 ∨ z = -1 := by omega
    exacts [rfl, rfl]
  | W + 1, z, h1, h2 => by
    rw [pow_succ] at h1 h2
    simp only [ofDigits, digit_succ]
    rw [ofDigits_digit (by omega) (by omega), ← eq_two_mul_add]

/-- **Tables.** If exactly one of the digits `e j` is `1`, then we obtain the corresponding integer. -/
lemma Calc.select {M W : ℕ} {e : ℕ → X → Fin 2} (h : HasConst F) (he : ∀ j < M, e j ∈ F) (c : ℕ → ℤ) :
    Calc F ((W + 1) * M) fun x => ofDigits W fun l => ∑ j ∈ Finset.range M, e j x * digit (c j) l := by
  refine .of_digits (fun x => small_ofDigits _ _) fun l hl => ?_
  simp only [digit_ofDigits _ hl]
  induction M with
  | zero => simpa using Comp.of_subset (Set.singleton_subset_iff.2 h.1)
  | succ M ih =>
    refine ((ih fun j hj => he j (by omega)).trans (Comp.step (.inr rfl) (.inl (he M (by omega)))
      (.inl (Has.const h (c M) l)))).mono subset_rfl le_rfl ?_
    simp only [Finset.sum_range_succ]
    exact Set.subset_union_right

lemma select_eq {M W j : ℕ} {e : ℕ → Fin 2} {c : ℕ → ℤ} (hj : j < M) (he : ∀ k < M, e k = if k = j then 1 else 0)
    (h1 : -2 ^ W ≤ c j) (h2 : c j < 2 ^ W) : (ofDigits W fun l => ∑ k ∈ Finset.range M, e k * digit (c k) l) = c j := by
  conv_rhs => rw [← ofDigits_digit h1 h2]
  congr 1; funext l
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_range.2 hj) fun k hk hkj => by
    rw [he k (Finset.mem_range.1 hk), ite_eq_right hkj, zero_mul], he j hj, ite_eq_left rfl, one_mul]

lemma Calc.comp_digit (h : Calc F k z) (i : ℕ) : Comp F k {fun x => digit (z x) i} :=
  let ⟨_, h1, h2⟩ := h
  let ⟨l, h3, h4, h5⟩ := h1
  ⟨l, h3, h4, Set.singleton_subset_iff.2 ((h2 i).elim .inl fun h => h5 h)⟩

/-- The digit that we obtain when we round `y / 2^(T + 1)` -/
def round (T : ℕ) (y : ℤ) : Fin 2 := digit ((y + 2 ^ T) / 2 ^ (T + 1)) 0

lemma Comp.round {T : ℕ} (h : HasConst F) (hz : Small w z) (hz' : Has F z) (hT : T < w) :
    Comp F (5 * w + 7) {fun x => Jacobi.round T (z x)} := by
  have h1 := ((Calc.add h hz (fun _ => ⟨by have : (0 : ℤ) < 2 ^ T := by positivity
                                           have : (0 : ℤ) < 2 ^ w := by positivity
                                           omega, pow_lt_pow_right₀ (by norm_num) hT⟩)
    hz' (Has.const h (2 ^ T)) h.1).div (T + 1)).comp_digit 0
  simpa [Jacobi.round] using h1

lemma ediv_eq_of_abs_le {T : ℕ} {y b : ℤ} (h : |(b : ℝ) - y / 2 ^ (T + 1)| ≤ 1 / 4) : (y + 2 ^ T) / 2 ^ (T + 1) = b := by
  have h1 : (0 : ℝ) < 2 ^ T := by positivity
  have h2 : (0 : ℤ) < 2 ^ (T + 1) := by positivity
  have h3 := abs_le.1 h
  have h4 : (y : ℝ) / 2 ^ (T + 1) * 2 ^ (T + 1) = y := div_mul_cancel₀ _ (by positivity)
  have h5 : (2 : ℝ) ^ (T + 1) = 2 ^ T * 2 := pow_succ _ _
  have h6 : b * 2 ^ (T + 1) ≤ y + 2 ^ T := by
    have : (b : ℝ) * 2 ^ (T + 1) ≤ y + 2 ^ T := by nlinarith
    exact_mod_cast this
  have h7 : y + 2 ^ T < (b + 1) * 2 ^ (T + 1) := by
    have : y + 2 ^ T < ((b : ℝ) + 1) * 2 ^ (T + 1) := by nlinarith
    exact_mod_cast this
  exact le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul h2 h7)) (Int.le_ediv_of_mul_le h2 h6)

lemma round_eq {T : ℕ} {y : ℤ} {b : Fin 2} (h : |(b.val : ℝ) - y / 2 ^ (T + 1)| ≤ 1 / 4) : Jacobi.round T y = b := by
  rw [Jacobi.round, ediv_eq_of_abs_le (b := b.val) (by exact_mod_cast h), digit_val]

lemma digit_sign (hz : Small W z) (x : X) : digit (z x) W = if z x < 0 then 1 else 0 := by
  have h1 : (0 : ℤ) < 2 ^ W := by positivity
  have h2 := hz x
  split_ifs with h
  · rw [digit, show z x / 2 ^ W = -1 from le_antisymm (Int.lt_add_one_iff.1 (Int.ediv_lt_of_lt_mul h1 (by simpa using h)))
      (Int.le_ediv_of_mul_le h1 (by simpa using h2.1))]; rfl
  · rw [digit, Int.ediv_eq_zero_of_lt (by omega) h2.2]; rfl

end Jacobi
