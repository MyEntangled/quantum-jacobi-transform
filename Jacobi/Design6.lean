import Jacobi.Smooth
import Jacobi.Factor

open Finset

noncomputable section

namespace Jacobi

/-! ### Weights that are constant on classes of labels (Step 2 of the proof of Theorem 6)

The degrees fall into classes `κ k`, and the positions into classes `ι i`. In a window of pairs of classes, we replace the
remainder by a number `Rb` for each pair of classes, and the weights `P` and `Q` by weights `wL` and `wR` that depend only
on the classes. The product of the two weights is exactly `Rb` times the square root of the sizes of the two classes. -/

/-- The number of elements in the class `y` -/
def num {X Y : Type*} [Fintype X] [DecidableEq Y] (f : X → Y) (y : Y) : ℕ := (univ.filter fun x => f x = y).card

section Classes

variable {K I A B : Type*} [Fintype K] [Fintype I] [DecidableEq A] [DecidableEq B] (κ : K → A) (ι : I → B)

lemma num_pos (k : K) : 0 < num κ (κ k) := Finset.card_pos.2 ⟨k, by simp⟩

/-- The mean over the class `a` of the sum of `P` over the class `b` -/
def Pb (P : K → Fin 2 → I → ℝ) (a : A) (σ : Fin 2) (b : B) : ℝ :=
  (∑ k ∈ univ.filter (κ · = a), ∑ i ∈ univ.filter (ι · = b), P k σ i) / num κ a

/-- The mean over the class `b` of the sum of `Q` over the class `a` -/
def Qb (Q : Fin 2 → I → K → ℝ) (σ : Fin 2) (b : B) (a : A) : ℝ :=
  (∑ i ∈ univ.filter (ι · = b), ∑ k ∈ univ.filter (κ · = a), Q σ i k) / num ι b

variable {κ ι} {P : K → Fin 2 → I → ℝ} {Q : Fin 2 → I → K → ℝ}

lemma Pb_nonneg (hP : ∀ k σ i, 0 ≤ P k σ i) (a : A) (σ : Fin 2) (b : B) : 0 ≤ Pb κ ι P a σ b :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hP _ _ _) (Nat.cast_nonneg _)

lemma Qb_nonneg (hQ : ∀ σ i k, 0 ≤ Q σ i k) (σ : Fin 2) (b : B) (a : A) : 0 ≤ Qb κ ι Q σ b a :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hQ _ _ _) (Nat.cast_nonneg _)

/-- A sum over all classes `b` in `T` of a sum over the class `b` -/
lemma sum_class_le {f : I → ℝ} (hf : ∀ i, 0 ≤ f i) (T : Finset B) :
    ∑ b ∈ T, ∑ i ∈ univ.filter (ι · = b), f i ≤ ∑ i, f i := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  rw [sum_ite_eq]
  split_ifs
  exacts [le_rfl, hf i]

lemma sum_Pb_le (hP : ∀ k σ i, 0 ≤ P k σ i) (a : A) (σ : Fin 2) (T : Finset B) :
    ∑ b ∈ T, Pb κ ι P a σ b ≤ (∑ k ∈ univ.filter (κ · = a), ∑ i, P k σ i) / num κ a := by
  unfold Pb
  rw [← sum_div, sum_comm]
  gcongr with k
  exact sum_class_le (fun i => hP k σ i) T

lemma sum_Qb_le (hQ : ∀ σ i k, 0 ≤ Q σ i k) (σ : Fin 2) (b : B) (S : Finset A) :
    ∑ a ∈ S, Qb κ ι Q σ b a ≤ (∑ i ∈ univ.filter (ι · = b), ∑ k, Q σ i k) / num ι b := by
  unfold Qb
  rw [← sum_div, sum_comm]
  gcongr with i
  exact sum_class_le (fun k => hQ σ i k) S

/-- The weight on the side of the positions -/
def wR (κ : K → A) (ι : I → B) (W : A → B → Prop) [DecidableRel W] (Q : Fin 2 → I → K → ℝ) (v : A → B → ℝ) (σ : Fin 2)
    (b : B) (a : A) : ℝ :=
  if W a b ∧ 0 < num κ a then √(Qb κ ι Q σ b a + v a b) else 0

/-- The weight on the side of the degrees -/
def wL (κ : K → A) (ι : I → B) (W : A → B → Prop) [DecidableRel W] (Q : Fin 2 → I → K → ℝ) (v : A → B → ℝ)
    (Rb : A → Fin 2 → B → ℝ) (a : A) (σ : Fin 2) (b : B) : ℝ :=
  if W a b ∧ 0 < num κ a then Rb a σ b * √(num κ a * num ι b) / √(Qb κ ι Q σ b a + v a b) else 0

variable {W : A → B → Prop} [DecidableRel W] {v : A → B → ℝ}

lemma wL_mul_wR (Rb : A → Fin 2 → B → ℝ) (hQ : ∀ σ i k, 0 ≤ Q σ i k) (hv : ∀ a b, 0 < num κ a → 0 < v a b) (k : K)
    (σ : Fin 2) (i : I) : wL κ ι W Q v Rb (κ k) σ (ι i) * wR κ ι W Q v σ (ι i) (κ k) =
      if W (κ k) (ι i) then Rb (κ k) σ (ι i) * √(num κ (κ k) * num ι (ι i)) else 0 := by
  have h1 := num_pos κ k
  have h2 : 0 < √(Qb κ ι Q σ (ι i) (κ k) + v (κ k) (ι i)) :=
    Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (Qb_nonneg hQ _ _ _) (hv _ _ h1))
  by_cases hW : W (κ k) (ι i)
  · simp only [wL, wR, hW, h1, and_self, ite_true]
    exact div_mul_cancel₀ _ h2.ne'
  · simp only [wL, wR, hW, false_and, ite_false, mul_zero]

lemma wR_sq (hQ : ∀ σ i k, 0 ≤ Q σ i k) (hv : ∀ a b, 0 ≤ v a b) (σ : Fin 2) (b : B) (a : A) :
    wR κ ι W Q v σ b a ^ 2 = if W a b ∧ 0 < num κ a then Qb κ ι Q σ b a + v a b else 0 := by
  unfold wR
  split_ifs
  · exact Real.sq_sqrt (add_nonneg (Qb_nonneg hQ _ _ _) (hv a b))
  · ring

omit [DecidableRel W] in
/-- The remainder on a pair of classes is bounded by the geometric mean of the new weights. -/
lemma sq_mul_le {Rp : K → Fin 2 → I → ℝ} (hPQ : ∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp k σ i| ≤ √(P k σ i * Q σ i k))
    {Rb : A → Fin 2 → B → ℝ} {η : ℝ} (hsm : ∀ k σ i, W (κ k) (ι i) → |Rb (κ k) σ (ι i) - Rp k σ i| ≤ η) {u : A → B → ℝ}
    (hu : ∀ a b, 0 ≤ u a b) (hv : ∀ a b, 0 ≤ v a b) (huv : ∀ a b, η ^ 2 * (num κ a * num ι b) ≤ u a b * v a b) {a : A}
    {σ : Fin 2} {b : B} (hW : W a b) (ha : 0 < num κ a) (hb : 0 < num ι b) :
    Rb a σ b ^ 2 * (num κ a * num ι b) ≤ (Pb κ ι P a σ b + u a b) * (Qb κ ι Q σ b a + v a b) := by
  set S := (univ.filter (κ · = a)) ×ˢ (univ.filter (ι · = b))
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.1 ha
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 hb
  simp only [mem_filter, mem_univ, true_and] at hk₀ hi₀
  have hη : 0 ≤ η := (abs_nonneg _).trans (hsm k₀ σ i₀ (by rw [hk₀, hi₀]; exact hW))
  have h1 : ∀ x ∈ S, |Rb a σ b| ≤ √(P x.1 σ x.2) * √(Q σ x.2 x.1) + η := by
    intro x hx
    simp only [S, mem_product, mem_filter, mem_univ, true_and] at hx
    have h2 := hsm x.1 σ x.2 (by rw [hx.1, hx.2]; exact hW)
    rw [hx.1, hx.2] at h2
    have h3 := (hPQ x.1 σ x.2).2.2
    rw [Real.sqrt_mul (hPQ x.1 σ x.2).1] at h3
    have h4 := abs_sub_abs_le_abs_sub (Rb a σ b) (Rp x.1 σ x.2)
    linarith
  have hS : (S.card : ℝ) = num κ a * num ι b := by rw [card_product]; push_cast; rfl
  have h2 : (S.card : ℝ) * |Rb a σ b| ≤ √(∑ x ∈ S, P x.1 σ x.2) * √(∑ x ∈ S, Q σ x.2 x.1) + S.card * η := by
    have h3 := sum_le_sum h1
    rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at h3
    have h4 := Real.sum_sqrt_mul_sqrt_le S (f := fun x => P x.1 σ x.2) (g := fun x => Q σ x.2 x.1)
      (fun x => (hPQ x.1 σ x.2).1) (fun x => (hPQ x.1 σ x.2).2.1)
    linarith
  have hn₁ : (0 : ℝ) < num κ a := by exact_mod_cast ha
  have hn₂ : (0 : ℝ) < num ι b := by exact_mod_cast hb
  have hP : ∑ x ∈ S, P x.1 σ x.2 = num κ a * Pb κ ι P a σ b := by
    rw [sum_product, Pb, mul_div_cancel₀ _ hn₁.ne']
  have hQ' : ∑ x ∈ S, Q σ x.2 x.1 = num ι b * Qb κ ι Q σ b a := by
    rw [sum_product_right, Qb, mul_div_cancel₀ _ hn₂.ne']
  rw [hP, hQ', hS, Real.sqrt_mul hn₁.le, Real.sqrt_mul hn₂.le] at h2
  have hPb := Pb_nonneg (κ := κ) (ι := ι) (fun k σ i => (hPQ k σ i).1) a σ b
  have hQb := Qb_nonneg (κ := κ) (ι := ι) (fun σ i k => (hPQ k σ i).2.1) σ b a
  set s₁ := √(num κ a : ℝ)
  set s₂ := √(num ι b : ℝ)
  have hs₁ : s₁ ^ 2 = num κ a := Real.sq_sqrt hn₁.le
  have hs₂ : s₂ ^ 2 = num ι b := Real.sq_sqrt hn₂.le
  have hs₁' : 0 < s₁ := Real.sqrt_pos.2 hn₁
  have hs₂' : 0 < s₂ := Real.sqrt_pos.2 hn₂
  set x := √(Pb κ ι P a σ b)
  set y := √(Qb κ ι Q σ b a)
  have hx : x ^ 2 = Pb κ ι P a σ b := Real.sq_sqrt hPb
  have hy : y ^ 2 = Qb κ ι Q σ b a := Real.sq_sqrt hQb
  have hx' : 0 ≤ x := Real.sqrt_nonneg _
  have hy' : 0 ≤ y := Real.sqrt_nonneg _
  set z := √(u a b)
  set w := √(v a b)
  have hz : z ^ 2 = u a b := Real.sq_sqrt (hu a b)
  have hw : w ^ 2 = v a b := Real.sq_sqrt (hv a b)
  have hz' : 0 ≤ z := Real.sqrt_nonneg _
  have hw' : 0 ≤ w := Real.sqrt_nonneg _
  set r := |Rb a σ b|
  have hr : 0 ≤ r := abs_nonneg _
  have hr2 : Rb a σ b ^ 2 = r ^ 2 := (sq_abs _).symm
  -- divide by `s₁ s₂`
  have h3 : s₁ * s₂ * r ≤ x * y + s₁ * s₂ * η := by
    have h4 : s₁ * s₂ * (s₁ * s₂ * r) ≤ s₁ * s₂ * (x * y + s₁ * s₂ * η) := by
      have : (num κ a : ℝ) * num ι b = s₁ * s₂ * (s₁ * s₂) := by rw [← hs₁, ← hs₂]; ring
      nlinarith
    exact le_of_mul_le_mul_left h4 (mul_pos hs₁' hs₂')
  have h5 : s₁ * s₂ * η ≤ z * w := by
    have h6 : (s₁ * s₂ * η) ^ 2 ≤ (z * w) ^ 2 := by
      have := huv a b
      rw [mul_pow, mul_pow, mul_pow, hs₁, hs₂, hz, hw]
      linarith
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 h6
  have h7 : (s₁ * s₂ * r) ^ 2 ≤ (x * y + z * w) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (h3.trans (by linarith)) 2
  have h8 : (x * y + z * w) ^ 2 ≤ (x ^ 2 + z ^ 2) * (y ^ 2 + w ^ 2) := by nlinarith [sq_nonneg (x * w - z * y)]
  rw [hr2, ← hs₁, ← hs₂, ← hx, ← hy, ← hz, ← hw]
  nlinarith

lemma wL_sq_le {Rp : K → Fin 2 → I → ℝ} (hPQ : ∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp k σ i| ≤ √(P k σ i * Q σ i k))
    {Rb : A → Fin 2 → B → ℝ} {η : ℝ} (hsm : ∀ k σ i, W (κ k) (ι i) → |Rb (κ k) σ (ι i) - Rp k σ i| ≤ η) {u : A → B → ℝ}
    (hu : ∀ a b, 0 ≤ u a b) (hv : ∀ a b, 0 ≤ v a b) (hv' : ∀ a b, 0 < num κ a → 0 < v a b)
    (huv : ∀ a b, η ^ 2 * (num κ a * num ι b) ≤ u a b * v a b) (a : A) (σ : Fin 2) (b : B) :
    wL κ ι W Q v Rb a σ b ^ 2 ≤ if W a b then Pb κ ι P a σ b + u a b else 0 := by
  have hPb := Pb_nonneg (κ := κ) (ι := ι) (fun k σ i => (hPQ k σ i).1) a σ b
  unfold wL
  by_cases hW : W a b
  · simp only [hW, true_and, ite_true]
    split_ifs with ha
    · have hQb := Qb_nonneg (κ := κ) (ι := ι) (fun σ i k => (hPQ k σ i).2.1) σ b a
      have h1 : 0 < Qb κ ι Q σ b a + v a b := add_pos_of_nonneg_of_pos hQb (hv' a b ha)
      rw [div_pow, mul_pow, Real.sq_sqrt h1.le, Real.sq_sqrt (by positivity), div_le_iff₀ h1]
      rcases Nat.eq_zero_or_pos (num ι b) with hb | hb
      · rw [hb]; simp only [Nat.cast_zero, mul_zero]; exact mul_nonneg (add_nonneg hPb (hu a b)) h1.le
      · exact sq_mul_le hPQ hsm hu hv huv hW ha hb
    · rw [sq, zero_mul]; exact add_nonneg hPb (hu a b)
  · simp only [hW, false_and, ite_false]; norm_num

/-- The budget of a degree: the new weights take at most the mean of the old weights over the class, and a small rest. -/
lemma sum_wL_le {Rp : K → Fin 2 → I → ℝ} (hPQ : ∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp k σ i| ≤ √(P k σ i * Q σ i k))
    {Rb : A → Fin 2 → B → ℝ} {η : ℝ} (hsm : ∀ k σ i, W (κ k) (ι i) → |Rb (κ k) σ (ι i) - Rp k σ i| ≤ η) {u : A → B → ℝ}
    (hu : ∀ a b, 0 ≤ u a b) (hv : ∀ a b, 0 ≤ v a b) (hv' : ∀ a b, 0 < num κ a → 0 < v a b)
    (huv : ∀ a b, η ^ 2 * (num κ a * num ι b) ≤ u a b * v a b) (a : A) (T : Finset B) :
    ∑ σ, ∑ b ∈ T, wL κ ι W Q v Rb a σ b ^ 2 ≤
      (∑ k ∈ univ.filter (κ · = a), ∑ σ, ∑ i, P k σ i) / num κ a + 2 * ∑ b ∈ T, if W a b then u a b else 0 := by
  have hP : ∀ k σ i, 0 ≤ P k σ i := fun k σ i => (hPQ k σ i).1
  calc ∑ σ, ∑ b ∈ T, wL κ ι W Q v Rb a σ b ^ 2 ≤ ∑ σ : Fin 2, ∑ b ∈ T, (Pb κ ι P a σ b + if W a b then u a b else 0) := by
        gcongr with σ _ b
        refine (wL_sq_le hPQ hsm hu hv hv' huv a σ b).trans ?_
        split_ifs
        · rfl
        · rw [add_zero]; exact Pb_nonneg (κ := κ) (ι := ι) hP a σ b
    _ ≤ ∑ σ : Fin 2, ((∑ k ∈ univ.filter (κ · = a), ∑ i, P k σ i) / num κ a + ∑ b ∈ T, if W a b then u a b else 0) := by
        gcongr with σ
        rw [sum_add_distrib]
        gcongr
        exact sum_Pb_le hP a σ T
    _ = _ := by
        rw [sum_add_distrib, ← sum_div, sum_comm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        norm_num

/-- The budget of a position -/
lemma sum_wR_le (hQ : ∀ σ i k, 0 ≤ Q σ i k) (hv : ∀ a b, 0 ≤ v a b) (σ : Fin 2) (b : B) (S : Finset A) :
    ∑ a ∈ S, wR κ ι W Q v σ b a ^ 2 ≤
      (∑ i ∈ univ.filter (ι · = b), ∑ k, Q σ i k) / num ι b + ∑ a ∈ S, if W a b then v a b else 0 := by
  calc ∑ a ∈ S, wR κ ι W Q v σ b a ^ 2 ≤ ∑ a ∈ S, (Qb κ ι Q σ b a + if W a b then v a b else 0) := by
        gcongr with a
        rw [wR_sq hQ hv]
        have := Qb_nonneg (κ := κ) (ι := ι) hQ σ b a
        by_cases h1 : W a b
        · simp only [h1, true_and, ite_true]; split_ifs <;> linarith [hv a b]
        · simp only [h1, false_and, ite_false, add_zero]; exact this
    _ ≤ _ := by
        rw [sum_add_distrib]
        gcongr
        exact sum_Qb_le hQ σ b S

end Classes

/-! ### The window, and counting in it -/

/-- The window: the numbers of digits of the two labels add up to `n`, up to `C₀` -/
def Win (n C₀ s s' : ℕ) : Prop := n ≤ s + s' + C₀ ∧ s + s' ≤ n + C₀

instance (n C₀ s s' : ℕ) : Decidable (Win n C₀ s s') := by unfold Win; infer_instance

/-- A sum over the classes, weighted with their sizes, is a sum over the elements. -/
lemma sum_num_mul {X Y : Type*} [Fintype X] [DecidableEq Y] (g : X → Y) (S : Finset Y) (f : Y → ℝ) :
    ∑ y ∈ S, (num g y : ℝ) * f y = ∑ x, if g x ∈ S then f (g x) else 0 := by
  simp only [num, card_filter, Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
  exact sum_ite_eq S (g x) f

/-- At most `2^t` labels have at most `t` digits. -/
lemma card_size_le (M t : ℕ) : (univ.filter fun k : Fin M => (k : ℕ).size ≤ t).card ≤ 2 ^ t := by
  have h : (univ.filter fun k : Fin M => (k : ℕ).size ≤ t).map Fin.valEmbedding ⊆ range (2 ^ t) := by
    intro x hx
    simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    exact mem_range.2 (Nat.size_le.1 hk)
  simpa using card_le_card h

/-- The sizes in the window of a position with `s'` digits take at most `2 C₀ + 1` values. -/
lemma sum_win_le (M n C₀ s' : ℕ) :
    ∑ k : Fin M, (if Win n C₀ (k : ℕ).size s' then 1 / 2 ^ (k : ℕ).size else 0 : ℝ) ≤ 2 * C₀ + 1 := by
  rw [← sum_filter]
  have h1 : ∀ k ∈ univ.filter (fun k : Fin M => Win n C₀ (k : ℕ).size s'), (k : ℕ).size ∈ Icc (n - s' - C₀) (n + C₀ - s') := by
    intro k hk
    have h2 := (mem_filter.1 hk).2
    unfold Win at h2
    simp only [mem_Icc]
    omega
  rw [← sum_fiberwise_of_maps_to h1]
  calc _ ≤ ∑ t ∈ Icc (n - s' - C₀) (n + C₀ - s'), (1 : ℝ) := by
        refine sum_le_sum fun t _ => ?_
        rw [sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], sum_const, nsmul_eq_mul]
        have h2 : ((univ.filter (fun k : Fin M => Win n C₀ (k : ℕ).size s')).filter
            fun k : Fin M => (k : ℕ).size = t).card ≤ 2 ^ t :=
          (card_le_card fun k hk => by
            simp only [mem_filter, mem_univ, true_and] at hk ⊢
            exact hk.2.le).trans (card_size_le M t)
        have h3 : (0 : ℝ) < 2 ^ t := by positivity
        rw [mul_one_div, div_le_one h3]
        exact_mod_cast h2
    _ ≤ 2 * C₀ + 1 := by
        rw [sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc]
        have : n + C₀ - s' + 1 - (n - s' - C₀) ≤ 2 * C₀ + 1 := by omega
        exact_mod_cast this

/-- The classes of degrees -/
def κD (C M : ℕ) (k : Fin M) : ℕ × ℕ × ℕ := keyD C k

/-- The classes of positions -/
def ιP (C M : ℕ) (i : Fin M) : ℕ × ℕ := keyP C i

/-- The budget of the positions for the classes of degrees in the window -/
lemma sum_num_win_le (C M n C₀ : ℕ) (b : ℕ × ℕ) (S : Finset (ℕ × ℕ × ℕ)) :
    ∑ a ∈ S, (if Win n C₀ a.1 b.1 then (num (κD C M) a : ℝ) / 2 ^ a.1 else 0) ≤ 2 * C₀ + 1 := by
  have h1 := sum_num_mul (κD C M) S fun a => if Win n C₀ a.1 b.1 then 1 / 2 ^ a.1 else 0
  simp only [mul_ite, mul_one_div, mul_zero] at h1
  rw [h1]
  refine le_trans (sum_le_sum fun k _ => ?_) (sum_win_le M n C₀ b.1)
  change (if κD C M k ∈ S then (if Win n C₀ (k : ℕ).size b.1 then 1 / 2 ^ (k : ℕ).size else 0) else 0) ≤ _
  by_cases h : κD C M k ∈ S
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]; split_ifs <;> positivity

/-- The budget of the degrees for the classes of positions in the window -/
lemma sum_num_win_le' (C M n C₀ : ℕ) (a : ℕ × ℕ × ℕ) (T : Finset (ℕ × ℕ)) :
    ∑ b ∈ T, (if Win n C₀ a.1 b.1 then (num (ιP C M) b : ℝ) else 0) ≤ 2 ^ (n + C₀ - a.1) := by
  have h1 := sum_num_mul (ιP C M) T fun b => if Win n C₀ a.1 b.1 then 1 else 0
  simp only [mul_ite, mul_one, mul_zero] at h1
  rw [h1]
  calc _ ≤ ∑ i : Fin M, (if (i : ℕ).size ≤ n + C₀ - a.1 then 1 else 0 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        change (if ιP C M i ∈ T then (if Win n C₀ a.1 (i : ℕ).size then (1 : ℝ) else 0) else 0) ≤ _
        by_cases h : ιP C M i ∈ T
        · rw [ite_eq_left h]
          by_cases h2 : Win n C₀ a.1 (i : ℕ).size
          · rw [ite_eq_left h2, ite_eq_left (by unfold Win at h2; omega)]
          · rw [ite_eq_right h2]; split_ifs <;> norm_num
        · rw [ite_eq_right h]; split_ifs <;> norm_num
    _ ≤ 2 ^ (n + C₀ - a.1) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast card_size_le M _

/-! ### A point in each class -/

/-- The smallest degree in the class `a`: its free digits are zero. -/
def canD (C : ℕ) (a : ℕ × ℕ × ℕ) : ℕ := if a.1 ≤ C then a.2.2 else a.2.2 * 2 ^ (a.1 - C) + a.2.1

/-- The smallest position in the class `b` -/
def canP (C : ℕ) (b : ℕ × ℕ) : ℕ := b.2 * 2 ^ (b.1 - C)

lemma two_pow_size_le {x : ℕ} (hx : x ≠ 0) : 2 ^ (x.size - 1) ≤ x :=
  Nat.lt_size.1 (by have := Nat.size_pos.2 (Nat.pos_of_ne_zero hx); omega)

/-- Clearing the low digits keeps the number of digits. -/
lemma size_div_mul {C : ℕ} (hC : 1 ≤ C) (x : ℕ) : (x / 2 ^ (x.size - C) * 2 ^ (x.size - C)).size = x.size := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · simp
  apply le_antisymm (Nat.size_le_size (Nat.div_mul_le_self _ _))
  have h0 : 0 < x.size := Nat.size_pos.2 hx
  have h2 : x.size - C ≤ x.size - 1 := by omega
  have h3 : 2 ^ (x.size - 1 - (x.size - C)) ≤ x / 2 ^ (x.size - C) :=
    (Nat.le_div_iff_mul_le (by positivity)).2 (by rw [← pow_add, Nat.sub_add_cancel h2]; exact two_pow_size_le hx.ne')
  have h4 : 2 ^ (x.size - 1) ≤ x / 2 ^ (x.size - C) * 2 ^ (x.size - C) := by
    calc 2 ^ (x.size - 1) = 2 ^ (x.size - 1 - (x.size - C)) * 2 ^ (x.size - C) := by rw [← pow_add, Nat.sub_add_cancel h2]
      _ ≤ _ := Nat.mul_le_mul_right _ h3
  have h5 := Nat.lt_size.2 h4
  omega

lemma canP_le (C i : ℕ) : canP C (keyP C i) ≤ i := Nat.div_mul_le_self _ _

lemma sub_canP_lt (C i : ℕ) : i - canP C (keyP C i) < 2 ^ (i.size - C) := by
  have h1 := Nat.div_add_mod' i (2 ^ (i.size - C))
  have h2 := Nat.mod_lt i (show 0 < 2 ^ (i.size - C) by positivity)
  simp only [canP, keyP]
  omega

lemma keyP_canP {C : ℕ} (hC : 1 ≤ C) (i : ℕ) : keyP C (canP C (keyP C i)) = keyP C i := by
  simp only [canP, keyP, size_div_mul hC, Nat.mul_div_cancel _ (show 0 < 2 ^ (i.size - C) by positivity)]

lemma canD_keyD (C k : ℕ) :
    canD C (keyD C k) = if k.size ≤ C then k else k / 2 ^ (k.size - C) * 2 ^ (k.size - C) + k % 2 := by
  by_cases h : k.size ≤ C
  · simp only [canD, keyD, h, ite_true, Nat.sub_eq_zero_of_le h, pow_zero, Nat.div_one]
  · simp only [canD, keyD, h, ite_false]

lemma canD_le (C k : ℕ) : canD C (keyD C k) ≤ k := by
  rw [canD_keyD]
  by_cases h : k.size ≤ C
  · simp only [h, ite_true, le_rfl]
  · simp only [h, ite_false]
    have h1 := Nat.div_add_mod' k (2 ^ (k.size - C))
    have h2 : k % 2 ^ (k.size - C) % 2 = k % 2 := Nat.mod_mod_of_dvd k (dvd_pow_self 2 (by omega))
    have h3 := Nat.mod_le (k % 2 ^ (k.size - C)) 2
    omega

lemma keyD_canD {C : ℕ} (hC : 1 ≤ C) (k : ℕ) : keyD C (canD C (keyD C k)) = keyD C k := by
  have hle := canD_le C k
  rw [canD_keyD] at hle ⊢
  by_cases h : k.size ≤ C
  · simp only [h, ite_true]
  simp only [h, ite_false] at hle ⊢
  set t := k.size - C with ht
  have ht1 : 1 ≤ t := by omega
  set x := k / 2 ^ t * 2 ^ t + k % 2
  have hx1 : x.size = k.size := le_antisymm (Nat.size_le_size hle)
    ((size_div_mul hC k).symm.le.trans (Nat.size_le_size (Nat.le_add_right _ _)))
  have hx2 : x % 2 = k % 2 := by
    obtain ⟨c, hc⟩ : 2 ∣ k / 2 ^ t * 2 ^ t := Dvd.dvd.mul_left (dvd_pow_self 2 (by omega)) _
    simp only [x, hc]
    omega
  have hx3 : x / 2 ^ t = k / 2 ^ t := by
    have h2 : k % 2 < 2 ^ t := (Nat.mod_lt _ two_pos).trans_le (by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := Nat.pow_le_pow_right two_pos ht1)
    rw [show x = k % 2 + k / 2 ^ t * 2 ^ t by simp only [x]; ring, Nat.add_mul_div_right _ _ (by positivity),
      Nat.div_eq_of_lt h2, zero_add]
  simp only [keyD, hx1, hx2, ← ht, hx3]

/-- Finer classes -/
lemma keyD_mono {C C' : ℕ} (h : C ≤ C') {k k' : ℕ} (hk : keyD C' k = keyD C' k') : keyD C k = keyD C k' := by
  simp only [keyD, Prod.mk.injEq] at hk ⊢
  obtain ⟨hs, hp, hd⟩ := hk
  refine ⟨hs, hp, ?_⟩
  rw [← hs]
  exact div_two_pow_eq (fun x => x) hs hd (by omega)

lemma keyP_mono {C C' : ℕ} (h : C ≤ C') {i i' : ℕ} (hi : keyP C' i = keyP C' i') : keyP C i = keyP C i' := by
  simp only [keyP, Prod.mk.injEq] at hi ⊢
  obtain ⟨hs, hd⟩ := hi
  refine ⟨hs, ?_⟩
  rw [← hs]
  exact div_two_pow_eq (fun x => x) hs hd (by omega)

lemma sub_canP_le {C : ℕ} {n : ℕ} (i : ℕ) (hi : i < 2 ^ n / 2) : ((i : ℝ) - canP C (keyP C i)) ≤ 2 ^ n / 2 ^ (C + 1) := by
  have h1 := sub_canP_lt C i
  have h2 := canP_le C i
  by_cases h : i.size ≤ C
  · rw [Nat.sub_eq_zero_of_le h, pow_zero] at h1
    have h3 : i = canP C (keyP C i) := by omega
    rw [← h3, sub_self]
    positivity
  · have hn : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hi
      · exact hn
    have h6 : 2 ^ n / 2 = 2 ^ (n - 1) := by
      have := Nat.pow_div hn (show 0 < 2 by norm_num)
      rwa [pow_one] at this
    have h4 : i.size ≤ n - 1 := Nat.size_le.2 (h6 ▸ hi)
    have h5 : (i : ℝ) - canP C (keyP C i) ≤ 2 ^ (i.size - C) := by
      rw [← Nat.cast_sub h2]; exact_mod_cast h1.le
    refine h5.trans ?_
    rw [show (2 : ℝ) ^ n / 2 ^ (C + 1) = 2 ^ (n - 1 - C) by
      rw [div_eq_iff (by positivity), ← pow_add]; congr 1; omega]
    exact pow_le_pow_right₀ (by norm_num) (by omega)

/-! ### The remainder varies little on classes of labels -/

section Smooth

variable {α β : ℝ}

/-- The main part in terms of the formula for `k ≥ 1` -/
lemma L_eq_Ln {N : ℕ} (k j : Fin N) :
    L α β N k j = Ln α β N k j - if (k : ℕ) = 0 then (1 - 1 / √2) * Ln α β N 0 j else 0 := by
  simp only [L, Matrix.of_apply, Ln]
  split_ifs with h
  · rw [h]
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : √2 ≠ 0 := by positivity
    field_simp
    ring
  · ring

lemma R_eq {N : ℕ} (k j : Fin N) :
    R α β N k j = (V α β N k j - Ln α β N k j) + if (k : ℕ) = 0 then (1 - 1 / √2) * Ln α β N 0 j else 0 := by
  rw [R, Matrix.sub_apply, L_eq_Ln]; ring

/-- The remainder at the two ends -/
lemma R_lab (hα : -1 < α) (hβ : -1 < β) {N : ℕ} (k : Fin N) (e : Fin 2) (i : Fin (N / 2)) :
    R α β N k (lab N e i) = (if e = 1 then (-1) ^ (k : ℕ) * Rn β α N k i else Rn α β N k i) +
      if (k : ℕ) = 0 then (1 - 1 / √2) * (if e = 1 then Ln β α N 0 i else Ln α β N 0 i) else 0 := by
  have hi : (i : ℕ) < N := i.2.trans_le (Nat.div_le_self N 2)
  fin_cases e
  · have h1 : lab N 0 i = ⟨i, hi⟩ := by simp [lab]
    simp only [Fin.zero_eta, Fin.isValue, zero_ne_one, ite_false]
    rw [h1, R_eq, V_eq_Vn hα hβ, Rn]
  · have h1 : lab N 1 i = Fin.rev ⟨i, hi⟩ := by
      ext
      simp only [lab, Fin.isValue, one_ne_zero, ite_false, Fin.val_rev]
      omega
    simp only [Fin.mk_one, Fin.isValue, ite_true]
    rw [h1, R_eq, Rn_rev hα hβ, Ln_rev, pow_zero, one_mul]

lemma abs_Ln_zero_sub (hα : -1 < α) (hβ : -1 < β) {N : ℕ} (hN : 1 ≤ N) (j j' : ℕ) :
    |Ln α β N 0 j - Ln α β N 0 j'| ≤ √(2 / N) * (2 * Real.pi * |ρ α β| / N * |(j : ℝ) - j'|) := by
  have hν := ν_ge hα hβ hN
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hν' : 0 < ν α β N := by linarith
  simp only [Ln, Nat.cast_zero, mul_zero, zero_mul, zero_div, zero_add]
  rw [← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  gcongr
  refine (Real.abs_cos_sub_cos_le _ _).trans ?_
  have h1 : a α β N 0 * b α β N j - a α β N 0 * b α β N j' = N / ν α β N * (Real.pi * ρ α β / N * (j - j')) := by
    rw [a, b, b]; push_cast; ring
  have h2 : (N : ℝ) / ν α β N ≤ 2 := by rw [div_le_iff₀ hν']; linarith
  rw [h1, abs_mul, abs_of_pos (div_pos hN' hν'), abs_mul, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hN']
  calc N / ν α β N * (Real.pi * |ρ α β| / N * |(j : ℝ) - j'|) ≤ 2 * (Real.pi * |ρ α β| / N * |(j : ℝ) - j'|) := by
        gcongr
    _ = _ := by ring

lemma ρ_symm : ρ β α = ρ α β := by simp only [ρ]; ring

/-- **The remainder varies little on the classes in the window.** -/
lemma smooth_R (hα : -1 < α) (hβ : -1 < β) (C₀ : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ C, C₁ ≤ C →
    ∀ n, 1 ≤ n → ∀ (k k' : Fin (2 ^ n)) (i i' : Fin (2 ^ n / 2)), keyD C k' = keyD C k → keyP C i' = keyP C i →
      |(i : ℝ) - i'| ≤ 2 ^ n / 2 ^ (C + 1) → Win n C₀ (k : ℕ).size (i : ℕ).size → ∀ e,
        |R α β (2 ^ n) k' (lab _ e i') - R α β (2 ^ n) k (lab _ e i)| ≤ η / √(2 ^ n) := by
  obtain ⟨A, hA⟩ := pow_unbounded_of_one_lt (4 / η) one_lt_two
  obtain ⟨Cs, hCs⟩ := smooth_entry hα hβ C₀ (A := A + 1) le_add_self
  obtain ⟨CL, hCL⟩ := pow_unbounded_of_one_lt (2 * (√2 * Real.pi * |ρ α β|) / η) one_lt_two
  refine ⟨max (max Cs CL) 1, le_max_right _ _, fun C hC n hn k k' i i' hk hi hii hw e => ?_⟩
  have hCs' : Cs ≤ C := (le_max_left _ _).trans ((le_max_left _ _).trans hC)
  have hCL' : CL ≤ C := (le_max_right _ _).trans ((le_max_left _ _).trans hC)
  have hN : (0 : ℝ) < √(2 ^ n) := by positivity
  have h2n : 2 ^ n / 2 = 2 ^ (n - 1) := by
    have := Nat.pow_div hn (show 0 < 2 by norm_num)
    rwa [pow_one] at this
  have hk' := keyD_mono hCs' hk
  have hi' := keyP_mono hCs' hi
  have hs : (k' : ℕ).size = (k : ℕ).size := congrArg Prod.fst hk
  have hsi : (i' : ℕ).size = (i : ℕ).size := congrArg Prod.fst hi
  obtain ⟨hw1, hw2⟩ := hw
  have h1 := hCs n hn k k' i i' k.2 k'.2 (h2n ▸ i.2) (h2n ▸ i'.2) hk'.symm hi'.symm hw1 hw2 e
  rw [← mul_sub, abs_mul, abs_of_pos hN] at h1
  have h1' : |(if e = 1 then (-1) ^ (k' : ℕ) * Rn β α (2 ^ n) k' i' else Rn α β (2 ^ n) k' i') -
      (if e = 1 then (-1) ^ (k : ℕ) * Rn β α (2 ^ n) k i else Rn α β (2 ^ n) k i)| ≤ 2 / 2 ^ (A + 1) / √(2 ^ n) := by
    rw [abs_sub_comm, le_div_iff₀ hN, mul_comm]; exact h1
  have h0 : (k' : ℕ) = 0 ↔ (k : ℕ) = 0 := by rw [← Nat.size_eq_zero, hs, Nat.size_eq_zero]
  have hA' : 2 / (2 : ℝ) ^ (A + 1) ≤ η / 2 := by
    rw [pow_succ, div_le_div_iff₀ (by positivity) two_pos]
    have := (div_lt_iff₀ hη).1 hA
    linarith
  have hL : (1 - 1 / √2) * |(if e = 1 then Ln β α (2 ^ n) 0 i' else Ln α β (2 ^ n) 0 i') -
      (if e = 1 then Ln β α (2 ^ n) 0 i else Ln α β (2 ^ n) 0 i)| ≤ η / 2 / √(2 ^ n) := by
    have h3 : |(if e = 1 then Ln β α (2 ^ n) 0 i' else Ln α β (2 ^ n) 0 i') -
        (if e = 1 then Ln β α (2 ^ n) 0 i else Ln α β (2 ^ n) 0 i)| ≤
        √(2 / (2 ^ n : ℕ)) * (2 * Real.pi * |ρ α β| / (2 ^ n : ℕ) * |(i' : ℝ) - i|) := by
      split_ifs
      · have := abs_Ln_zero_sub hβ hα (N := 2 ^ n) Nat.one_le_two_pow i' i
        rwa [ρ_symm] at this
      · exact abs_Ln_zero_sub hα hβ Nat.one_le_two_pow i' i
    have h4 : (0 : ℝ) ≤ 1 - 1 / √2 := by
      rw [sub_nonneg, div_le_one (by positivity)]
      exact Real.one_le_sqrt.2 (by norm_num)
    have h5 : 1 - 1 / √2 ≤ (1 : ℝ) := by
      have : (0 : ℝ) ≤ 1 / √2 := by positivity
      linarith
    calc _ ≤ 1 * (√(2 / (2 ^ n : ℕ)) * (2 * Real.pi * |ρ α β| / (2 ^ n : ℕ) * (2 ^ n / 2 ^ (C + 1)))) := by
          refine mul_le_mul h5 (h3.trans ?_) (abs_nonneg _) zero_le_one
          gcongr
          rw [abs_sub_comm]; exact hii
      _ = √2 * Real.pi * |ρ α β| / 2 ^ C / √(2 ^ n) := by
          push_cast
          rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), pow_succ]
          field_simp
      _ ≤ η / 2 / √(2 ^ n) := by
          refine div_le_div_of_nonneg_right ?_ hN.le
          rw [div_le_iff₀ (by positivity)]
          have h6 := (div_lt_iff₀ hη).1 hCL
          have h7 : (2 : ℝ) ^ CL ≤ 2 ^ C := pow_le_pow_right₀ (by norm_num) hCL'
          nlinarith [Real.pi_pos, abs_nonneg (ρ α β), Real.sqrt_nonneg 2]
  rw [R_lab hα hβ, R_lab hα hβ]
  by_cases hk0 : (k : ℕ) = 0
  · have hk0' : (k' : ℕ) = 0 := h0.2 hk0
    simp only [hk0, hk0', ite_true] at hL ⊢
    have : (η / 2 + η / 2) / √(2 ^ n) = η / √(2 ^ n) := by ring
    rw [← this, add_div]
    calc _ = |((if e = 1 then (-1) ^ (k' : ℕ) * Rn β α (2 ^ n) k' i' else Rn α β (2 ^ n) k' i') -
          (if e = 1 then (-1) ^ (k : ℕ) * Rn β α (2 ^ n) k i else Rn α β (2 ^ n) k i)) +
          (1 - 1 / √2) * ((if e = 1 then Ln β α (2 ^ n) 0 i' else Ln α β (2 ^ n) 0 i') -
          (if e = 1 then Ln β α (2 ^ n) 0 i else Ln α β (2 ^ n) 0 i))| := by rw [hk0, hk0']; ring_nf
      _ ≤ _ := by
          refine (abs_add_le _ _).trans (add_le_add (h1'.trans ?_) ?_)
          · gcongr
          · rw [abs_mul, abs_of_nonneg (by
              rw [sub_nonneg, div_le_one (by positivity)]
              exact Real.one_le_sqrt.2 (by norm_num))]
            exact hL
  · have hk0' : ¬(k' : ℕ) = 0 := fun h => hk0 (h0.1 h)
    simp only [hk0, hk0', ite_false, add_zero]
    refine h1'.trans ?_
    gcongr
    linarith

lemma smooth_Rp (hα : -1 < α) (hβ : -1 < β) (C₀ : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ C, C₁ ≤ C →
    ∀ n, 1 ≤ n → ∀ (k k' : Fin (2 ^ n)) (i i' : Fin (2 ^ n / 2)), keyD C k' = keyD C k → keyP C i' = keyP C i →
      |(i : ℝ) - i'| ≤ 2 ^ n / 2 ^ (C + 1) → Win n C₀ (k : ℕ).size (i : ℕ).size → ∀ σ,
        |Rp α β (2 ^ n) k' σ i' - Rp α β (2 ^ n) k σ i| ≤ η / √(2 ^ n) := by
  obtain ⟨C₁, h1, h2⟩ := smooth_R hα hβ C₀ (η := η / 2) (by positivity)
  refine ⟨C₁, h1, fun C hC n hn k k' i i' hk hi hii hw σ => ?_⟩
  have e0 := h2 C hC n hn k k' i i' hk hi hii hw 0
  have e1 := h2 C hC n hn k k' i i' hk hi hii hw 1
  have hs : (0 : ℝ) < √2 := by positivity
  have hs1 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hN : (0 : ℝ) < √(2 ^ n) := by positivity
  have h3 : |((-1 : ℝ) ^ (σ : ℕ))| = 1 := by simp
  simp only [Rp]
  rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
  calc _ = |(R α β (2 ^ n) k' (lab _ 0 i') - R α β (2 ^ n) k (lab _ 0 i)) +
        (-1) ^ (σ : ℕ) * (R α β (2 ^ n) k' (lab _ 1 i') - R α β (2 ^ n) k (lab _ 1 i))| := by ring_nf
    _ ≤ η / 2 / √(2 ^ n) + 1 * (η / 2 / √(2 ^ n)) := by
        refine (abs_add_le _ _).trans (add_le_add e0 ?_)
        rw [abs_mul, h3]; exact mul_le_mul_of_nonneg_left e1 zero_le_one
    _ = η / √(2 ^ n) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hs1 (by positivity)

/-- The degree with the free digits set to zero -/
def cK (C : ℕ) {N : ℕ} (k : Fin N) : Fin N := ⟨canD C (keyD C k), (canD_le C k).trans_lt k.2⟩

/-- The position with the free digits set to zero -/
def cI (C : ℕ) {N : ℕ} (i : Fin N) : Fin N := ⟨canP C (keyP C i), (canP_le C i).trans_lt i.2⟩

/-- The value of the remainder at the smallest labels of two classes -/
def Rc (α β : ℝ) (C n : ℕ) (a : ℕ × ℕ × ℕ) (σ : Fin 2) (b : ℕ × ℕ) : ℝ :=
  if h : canD C a < 2 ^ n ∧ canP C b < 2 ^ n / 2 then Rp α β (2 ^ n) ⟨canD C a, h.1⟩ σ ⟨canP C b, h.2⟩ else 0

lemma Rc_key (C n : ℕ) (k : Fin (2 ^ n)) (σ : Fin 2) (i : Fin (2 ^ n / 2)) :
    Rc α β C n (keyD C k) σ (keyP C i) = Rp α β (2 ^ n) (cK C k) σ (cI C i) :=
  dite_eq_left ⟨(cK C k).2, (cI C i).2⟩ ..

/-- **The remainder at the smallest labels of the classes is close to the remainder in the window.** -/
lemma smooth_Rc (hα : -1 < α) (hβ : -1 < β) (C₀ : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ C, C₁ ≤ C →
    ∀ n, 1 ≤ n → ∀ (k : Fin (2 ^ n)) (σ : Fin 2) (i : Fin (2 ^ n / 2)), Win n C₀ (k : ℕ).size (i : ℕ).size →
      |Rc α β C n (keyD C k) σ (keyP C i) - Rp α β (2 ^ n) k σ i| ≤ η / √(2 ^ n) := by
  obtain ⟨C₁, h1, h2⟩ := smooth_Rp hα hβ C₀ hη
  refine ⟨C₁, h1, fun C hC n hn k σ i hw => ?_⟩
  have hC1 : 1 ≤ C := h1.trans hC
  rw [Rc_key]
  refine h2 C hC n hn k (cK C k) i (cI C i) (keyD_canD hC1 k) (keyP_canP hC1 i) ?_ hw σ
  have h3 := canP_le C i
  rw [abs_of_nonneg (by simp only [cI]; exact sub_nonneg.2 (by exact_mod_cast h3))]
  exact sub_canP_le (i : ℕ) i.2

end Smooth

/-! ### The weights of the classes for Theorem 6 -/

section Weights

variable {α β : ℝ}

/-- The window of pairs of classes -/
def winC (n C₀ : ℕ) (a : ℕ × ℕ × ℕ) (b : ℕ × ℕ) : Prop := Win n C₀ a.1 b.1

instance (n C₀ : ℕ) : DecidableRel (winC n C₀) := fun a b => by unfold winC; infer_instance

/-- The small weight that we add on the side of the positions -/
def vC (C n : ℕ) (ε : ℝ) (a : ℕ × ℕ × ℕ) (_ : ℕ × ℕ) : ℝ := ε * num (κD C (2 ^ n)) a / 2 ^ a.1

/-- The small weight that we add on the side of the degrees -/
def uC (C n : ℕ) (ε : ℝ) (a : ℕ × ℕ × ℕ) (b : ℕ × ℕ) : ℝ := ε * num (ιP C (2 ^ n / 2)) b * 2 ^ a.1 / 2 ^ n

/-- The weights of the classes on the side of the degrees -/
def fL (α β : ℝ) (C n C₀ : ℕ) (ε : ℝ) (Q : Fin 2 → Fin (2 ^ n / 2) → Fin (2 ^ n) → ℝ) :
    ℕ × ℕ × ℕ → Fin 2 → ℕ × ℕ → ℝ :=
  wL (κD C (2 ^ n)) (ιP C (2 ^ n / 2)) (winC n C₀) Q (vC C n ε) (Rc α β C n)

/-- The weights of the classes on the side of the positions -/
def fR (C n C₀ : ℕ) (ε : ℝ) (Q : Fin 2 → Fin (2 ^ n / 2) → Fin (2 ^ n) → ℝ) : Fin 2 → ℕ × ℕ → ℕ × ℕ × ℕ → ℝ :=
  wR (κD C (2 ^ n)) (ιP C (2 ^ n / 2)) (winC n C₀) Q (vC C n ε)

lemma fL_fR_eq_zero {C n C₀ : ℕ} {ε : ℝ} {Q : Fin 2 → Fin (2 ^ n / 2) → Fin (2 ^ n) → ℝ} {a : ℕ × ℕ × ℕ} {b : ℕ × ℕ}
    (h : ¬Win n C₀ a.1 b.1) (σ : Fin 2) : fL α β C n C₀ ε Q a σ b = 0 ∧ fR C n C₀ ε Q σ b a = 0 := by
  have h' : ¬winC n C₀ a b := h
  simp only [fL, fR, wL, wR, h', false_and, ite_false, and_self]

/-- **Steps 1, 2 and 6 of the proof of Theorem 6.** In the window, the product of the weights of the classes is the
remainder at the smallest labels of the classes, times the square root of the sizes of the classes. The budgets grow by at most
a small amount. -/
theorem class_weights (hα : -1 < α) (hβ : -1 < β) (C₀ : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ C, C₁ ≤ C →
    ∀ n, 1 ≤ n → ∀ (P : Fin (2 ^ n) → Fin 2 → Fin (2 ^ n / 2) → ℝ) (Q : Fin 2 → Fin (2 ^ n / 2) → Fin (2 ^ n) → ℝ),
      (∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp α β (2 ^ n) k σ i| ≤ √(P k σ i * Q σ i k)) →
      (∀ (k : Fin (2 ^ n)) σ (i : Fin (2 ^ n / 2)), fL α β C n C₀ ε Q (keyD C k) σ (keyP C i) * fR C n C₀ ε Q σ (keyP C i) (keyD C k) =
        if Win n C₀ (k : ℕ).size (i : ℕ).size then
          Rp α β (2 ^ n) (cK C k) σ (cI C i) * √(num (κD C (2 ^ n)) (keyD C k) * num (ιP C (2 ^ n / 2)) (keyP C i)) else 0) ∧
      (∀ (k : Fin (2 ^ n)) (T : Finset (ℕ × ℕ)), ∑ σ, ∑ b ∈ T, fL α β C n C₀ ε Q (keyD C k) σ b ^ 2 ≤
        (∑ k' ∈ univ.filter (κD C (2 ^ n) · = keyD C k), ∑ σ, ∑ i, P k' σ i) / num (κD C (2 ^ n)) (keyD C k) + 2 * ε * 2 ^ C₀) ∧
      (∀ σ (i : Fin (2 ^ n / 2)) (S : Finset (ℕ × ℕ × ℕ)), ∑ a ∈ S, fR C n C₀ ε Q σ (keyP C i) a ^ 2 ≤
        (∑ i' ∈ univ.filter (ιP C (2 ^ n / 2) · = keyP C i), ∑ k, Q σ i' k) / num (ιP C (2 ^ n / 2)) (keyP C i) +
          ε * (2 * C₀ + 1)) := by
  obtain ⟨C₁, h1, h2⟩ := smooth_Rc hα hβ C₀ hε
  refine ⟨C₁, h1, fun C hC n hn P Q hPQ => ?_⟩
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hsm : ∀ k σ i, winC n C₀ (κD C (2 ^ n) k) (ιP C (2 ^ n / 2) i) →
      |Rc α β C n (κD C (2 ^ n) k) σ (ιP C (2 ^ n / 2) i) - Rp α β (2 ^ n) k σ i| ≤ ε / √(2 ^ n) :=
    fun k σ i hw => h2 C hC n hn k σ i hw
  have hu : ∀ a b, 0 ≤ uC C n ε a b := fun a b => by unfold uC; positivity
  have hv : ∀ a b, 0 ≤ vC C n ε a b := fun a b => by unfold vC; positivity
  have hv' : ∀ a b, 0 < num (κD C (2 ^ n)) a → 0 < vC C n ε a b := fun a b ha => by
    unfold vC; have : (0 : ℝ) < num (κD C (2 ^ n)) a := by exact_mod_cast ha
    positivity
  have huv : ∀ a b, (ε / √(2 ^ n)) ^ 2 * (num (κD C (2 ^ n)) a * num (ιP C (2 ^ n / 2)) b) ≤ uC C n ε a b * vC C n ε a b := by
    intro a b
    refine le_of_eq ?_
    rw [div_pow, Real.sq_sqrt hN.le, uC, vC]
    field_simp
  have hQ : ∀ σ i k, 0 ≤ Q σ i k := fun σ i k => (hPQ k σ i).2.1
  refine ⟨fun k σ i => ?_, fun k T => ?_, fun σ i S => ?_⟩
  · have h3 : fL α β C n C₀ ε Q (keyD C k) σ (keyP C i) * fR C n C₀ ε Q σ (keyP C i) (keyD C k) =
        if winC n C₀ (keyD C k) (keyP C i) then Rc α β C n (keyD C k) σ (keyP C i) *
          √(num (κD C (2 ^ n)) (keyD C k) * num (ιP C (2 ^ n / 2)) (keyP C i)) else 0 :=
      wL_mul_wR (W := winC n C₀) (Rc α β C n) hQ hv' k σ i
    rw [h3, Rc_key]
    rfl
  · refine (sum_wL_le hPQ hsm hu hv hv' huv (keyD C k) T).trans (add_le_add le_rfl ?_)
    have hs : (keyD C k).1 ≤ n := Nat.size_le.2 k.2
    have e : ∑ b ∈ T, (if winC n C₀ (keyD C k) b then uC C n ε (keyD C k) b else 0) =
        ε * 2 ^ (keyD C k).1 / 2 ^ n * ∑ b ∈ T, if Win n C₀ (keyD C k).1 b.1 then (num (ιP C (2 ^ n / 2)) b : ℝ) else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      by_cases h : Win n C₀ (keyD C k).1 b.1
      · have h' : winC n C₀ (keyD C k) b := h
        simp only [h, h', ite_true, uC]; ring
      · have h' : ¬winC n C₀ (keyD C k) b := h
        simp only [h, h', ite_false, mul_zero]
    rw [e]
    calc 2 * (ε * 2 ^ (keyD C k).1 / 2 ^ n * ∑ b ∈ T, if Win n C₀ (keyD C k).1 b.1 then (num (ιP C (2 ^ n / 2)) b : ℝ) else 0)
        ≤ 2 * (ε * 2 ^ (keyD C k).1 / 2 ^ n * 2 ^ (n + C₀ - (keyD C k).1)) := by
          gcongr
          exact sum_num_win_le' C _ n C₀ (keyD C k) T
      _ = 2 * ε * 2 ^ C₀ := by
          rw [mul_assoc, div_mul_eq_mul_div, mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), pow_add]
          field_simp
  · refine (sum_wR_le hQ hv σ (keyP C i) S).trans (add_le_add le_rfl ?_)
    have e : ∑ a ∈ S, (if winC n C₀ a (keyP C i) then vC C n ε a (keyP C i) else 0) =
        ε * ∑ a ∈ S, (if Win n C₀ a.1 (keyP C i).1 then (num (κD C (2 ^ n)) a : ℝ) / 2 ^ a.1 else 0) := by
      rw [mul_sum]
      refine sum_congr rfl fun a _ => ?_
      by_cases h : Win n C₀ a.1 (keyP C i).1
      · have h' : winC n C₀ a (keyP C i) := h
        simp only [h, h', ite_true, vC]; ring
      · have h' : ¬winC n C₀ a (keyP C i) := h
        simp only [h, h', ite_false, mul_zero]
    rw [e]
    gcongr
    exact sum_num_win_le C _ n C₀ (keyP C i) S

end Weights

end Jacobi
