import Jacobi.Digits

noncomputable section

namespace Jacobi

/-! ### Real functions that we can compute with fixed-point arithmetic -/

variable {I : Type*} {X : I → Type*}

/-- For each `i`, the set `F C i` contains the functions that are available, and it increases with `C`.
The number `p i` measures the number of digits. -/
structure Setting (X : I → Type*) where
  p : I → ℕ
  F : ℕ → ∀ i, Set (X i → Fin 2)
  one_le (i : I) : 1 ≤ p i
  mono {C C' : ℕ} (h : C ≤ C') (i : I) : F C i ⊆ F C' i
  const (C : ℕ) (i : I) : HasConst (F C i)

variable (S : Setting X) {D : ∀ i, Set (X i)}

/-- The numbers `f m` with `m < A p` can be computed on `D` with an error of at most `2^(-A p)`. The computation has
stages of at most `C p²` steps, and at most `C p³` gates. It keeps at most `C p²` values. -/
def Good (D : ∀ i, Set (X i)) (f : ∀ i, X i → ℕ → ℝ) : Prop :=
  ∀ A : ℕ, ∃ C : ℕ, ∀ i, ∃ (z : ℕ → X i → ℤ) (G : Set (X i → Fin 2)),
    Reach (C * S.p i ^ 2) (S.F C i) (C * S.p i ^ 3) (C * S.p i ^ 2) G ∧ ∀ m < A * S.p i, Has G (z m) ∧ Small (C * S.p i) (z m) ∧
      ∀ x ∈ D i, |f i x m - z m x / 2 ^ ((A + 1) * S.p i)| ≤ 1 / 2 ^ (A * S.p i)

variable {S}

lemma one_div_two_pow_le {a b : ℕ} (h : a ≤ b) : (1 : ℝ) / 2 ^ b ≤ 1 / 2 ^ a :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

lemma one_div_two_pow_succ (a : ℕ) : (1 : ℝ) / 2 ^ (a + 1) + 1 / 2 ^ (a + 1) = 1 / 2 ^ a := by
  rw [pow_succ]; field_simp; norm_num

/-- The number of binary places does not matter, because we can move and cut off the digits. -/
lemma Good.of_reach {f : ∀ i, X i → ℕ → ℝ} (h : ∀ A : ℕ, ∃ C : ℕ, ∀ i, ∃ (z : ℕ → X i → ℤ) (G : Set (X i → Fin 2)) (T : ℕ),
    Reach (C * S.p i ^ 2) (S.F C i) (C * S.p i ^ 3) (C * S.p i ^ 2) G ∧ ∀ m < A * S.p i, Has G (z m) ∧ Small (C * S.p i) (z m) ∧
      ∀ x ∈ D i, |f i x m - z m x / 2 ^ T| ≤ 1 / 2 ^ (A * S.p i + 1)) : Good S D f := by
  intro A
  obtain ⟨C, hC⟩ := h A
  refine ⟨C + A + 1, fun i => ?_⟩
  obtain ⟨z, G, T, h1, hz⟩ := hC i
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  have hC' : C ≤ C + A + 1 := by omega
  obtain ⟨G', h2, h3, h4⟩ := h1.mono_left (W := (C + A + 1) * p ^ 2) (Nat.mul_le_mul_right _ hC') (S.mono hC' i)
  refine ⟨fun m x => z m x * 2 ^ ((A + 1) * p - T) / 2 ^ (T - (A + 1) * p), G',
    h2.le (Nat.mul_le_mul_right _ hC') (Nat.mul_le_mul_right _ hC'), fun m hm => ⟨?_, ?_, fun x hx => ?_⟩⟩
  · exact (((hz m hm).1.mono h3).mul_two_pow ((S.const _ i).mono h4) _).div _
  · refine (((hz m hm).2.1.mul_two_pow _).div_two_pow _).mono ?_
    calc C * p + ((A + 1) * p - T) ≤ C * p + (A + 1) * p := by omega
      _ = (C + A + 1) * p := by ring
  · have h12 := (hz m hm).2.2 x hx
    dsimp only
    have h14 : (1 : ℝ) / 2 ^ ((A + 1) * p) ≤ 1 / 2 ^ (A * p + 1) := one_div_two_pow_le (by rw [add_mul]; omega)
    rw [← one_div_two_pow_succ]
    refine (abs_sub_le _ (z m x / 2 ^ T : ℝ) _).trans (add_le_add h12 (le_trans ?_ h14))
    rcases le_total T ((A + 1) * p) with h15 | h15
    · obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le h15
      rw [Nat.sub_eq_zero_of_le h15, hs, Nat.add_sub_cancel_left, pow_zero, Int.ediv_one, pow_add]
      push_cast
      rw [show (z m x / 2 ^ T - z m x * 2 ^ s / (2 ^ T * 2 ^ s) : ℝ) = 0 by field_simp; ring, abs_zero]
      positivity
    · obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h15
      rw [Nat.sub_eq_zero_of_le h15, Nat.add_sub_cancel_left, pow_zero, mul_one, pow_add]
      have h16 : (0 : ℤ) < 2 ^ s := by positivity
      have h17 : ((z m x / 2 ^ s : ℤ) : ℝ) * 2 ^ s ≤ z m x := by exact_mod_cast Int.ediv_mul_le _ h16.ne'
      have h18 : (z m x : ℝ) < ((z m x / 2 ^ s : ℤ) + 1) * 2 ^ s := by exact_mod_cast Int.lt_ediv_add_one_mul_self _ h16
      have h19 : (0 : ℝ) < 2 ^ s := by positivity
      have h20 : (0 : ℝ) < 2 ^ ((A + 1) * p) := by positivity
      rw [show (z m x / (2 ^ ((A + 1) * p) * 2 ^ s) - (z m x / 2 ^ s : ℤ) / 2 ^ ((A + 1) * p) : ℝ) =
        (z m x - (z m x / 2 ^ s : ℤ) * 2 ^ s) / 2 ^ s / 2 ^ ((A + 1) * p) by field_simp, abs_div, abs_of_pos h20,
        div_le_div_iff_of_pos_right h20, abs_of_nonneg (div_nonneg (by linarith) h19.le), div_le_one h19]
      linarith

/-- How we show that a function can be computed: it is enough to compute an integer from approximations of functions
that we can compute. -/
lemma Good.of_calc {J : Type*} [Fintype J] {f : J → ∀ i, X i → ℕ → ℝ} {E : J → ∀ i, Set (X i)} (hf : ∀ j, Good S (E j) (f j))
    {g : ∀ i, X i → ℕ → ℝ}
    (h : ∀ A, ∃ A', ∀ C, ∃ K, ∀ i, ∀ y : J → ℕ → X i → ℤ, (∀ j, ∀ m < A' * S.p i, Small (C * S.p i) (y j m) ∧
        ∀ x ∈ E j i, |f j i x m - y j m x / 2 ^ ((A' + 1) * S.p i)| ≤ 1 / 2 ^ (A' * S.p i)) →
      ∃ (z : ℕ → X i → ℤ) (T : ℕ), ∀ m < A * S.p i, Small (K * S.p i) (z m) ∧
        (∀ G, S.F K i ⊆ G → (∀ j, ∀ m' < A' * S.p i, Has G (y j m')) → (∀ m' < m, Has G (z m')) → Calc G (K * S.p i ^ 2) (z m)) ∧
        ∀ x ∈ D i, |g i x m - z m x / 2 ^ T| ≤ 1 / 2 ^ (A * S.p i + 1)) : Good S D g := by
  refine .of_reach fun A => ?_
  obtain ⟨A', h⟩ := h A
  choose C₀ hC₀ using fun j => hf j A'
  set C := ∑ j, C₀ j
  have hC (j) : C₀ j ≤ C := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  obtain ⟨K, h⟩ := h C
  set N := Fintype.card J
  refine ⟨N * C + A * (15 * K + 3) + C + K, fun i => ?_⟩
  set C' := N * C + A * (15 * K + 3) + C + K
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  have hCC' : C ≤ C' := by omega
  have hKC' : K ≤ C' := by omega
  choose y G₀ h1 h2 using fun j => hC₀ j i
  choose G₁ h3 h4 h5 using fun j => (h1 j).mono_left (W := C' * p ^ 2)
    (Nat.mul_le_mul_right _ ((hC j).trans hCC')) (S.mono ((hC j).trans hCC') i)
  obtain ⟨G₂, h6, h7, h8⟩ := Reach.iUnion (g := C * p ^ 3) (r := C * p ^ 2) Finset.univ (G := G₁) fun j _ =>
    (h3 j).le (Nat.mul_le_mul_right _ (hC j)) (Nat.mul_le_mul_right _ (hC j))
  obtain ⟨z, T, hz⟩ := h i y fun j m hm => ⟨(h2 j m hm).2.1.mono (Nat.mul_le_mul_right _ (hC j)), (h2 j m hm).2.2⟩
  obtain ⟨G₃, h9, h10, h11⟩ := h6.loop (z := z) (k := K * p ^ 2) (Nat.mul_le_mul_right _ hKC') (fun m hm => (hz m hm).1)
    fun m hm G' hG' hG'' => (hz m hm).2.1 G' ((S.mono hKC' i).trans (h7.trans hG'))
      (fun j m' hm' => (h2 j m' hm').1.mono ((h4 j).trans ((h8 j (Finset.mem_univ j)).trans hG'))) hG''
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  refine ⟨z, G₃, T, h9.le ?_ ?_, fun m hm => ⟨h11 m hm, (hz m hm).1.mono (Nat.mul_le_mul_right _ hKC'), (hz m hm).2.2⟩⟩
  · have h12 : A * p * (12 * (K * p ^ 2) + 3 * (K * p + 1)) ≤ A * p * ((15 * K + 3) * p ^ 2) :=
      Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_left K hp2])
    calc _ ≤ N * (C * p ^ 3) + A * p * ((15 * K + 3) * p ^ 2) := by rw [Finset.card_univ]; exact Nat.add_le_add_left h12 _
      _ = (N * C + A * (15 * K + 3)) * p ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · have h12 : A * p * (K * p + 1) ≤ A * p * ((15 * K + 3) * p) := Nat.mul_le_mul_left _ (by nlinarith)
    calc _ ≤ N * (C * p ^ 2) + A * p * ((15 * K + 3) * p) := by rw [Finset.card_univ]; exact Nat.add_le_add_left h12 _
      _ = (N * C + A * (15 * K + 3)) * p ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

namespace Good

variable {f g : ∀ i, X i → ℕ → ℝ} {D' : ∀ i, Set (X i)}

lemma mono (h : Good S D f) (hD : ∀ i, D' i ⊆ D i) : Good S D' f := fun A =>
  let ⟨C, hC⟩ := h A
  ⟨C, fun i => let ⟨z, G, h1, h2⟩ := hC i; ⟨z, G, h1, fun m hm => ⟨(h2 m hm).1, (h2 m hm).2.1, fun x hx => (h2 m hm).2.2 x (hD i hx)⟩⟩⟩

/-- It is enough to approximate a function by functions that we can compute. -/
lemma of_approx (h : ∀ A, ∃ g, Good S D g ∧ ∀ i, ∀ m < A * S.p i, ∀ x ∈ D i, |f i x m - g i x m| ≤ 1 / 2 ^ (A * S.p i)) :
    Good S D f := by
  refine .of_reach fun A => ?_
  obtain ⟨g, hg, h1⟩ := h (A + 2)
  obtain ⟨C, hC⟩ := hg (A + 2)
  refine ⟨C, fun i => ?_⟩
  obtain ⟨z, G, h2, h3⟩ := hC i
  have hp := S.one_le i
  refine ⟨z, G, (A + 2 + 1) * S.p i, h2, fun m hm => ?_⟩
  have hm' : m < (A + 2) * S.p i := hm.trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨h4, h5, h6⟩ := h3 m hm'
  refine ⟨h4, h5, fun x hx => ?_⟩
  have h7 : (1 : ℝ) / 2 ^ ((A + 2) * S.p i) ≤ 1 / 2 ^ (A * S.p i + 1 + 1) := one_div_two_pow_le (by rw [add_mul]; omega)
  rw [← one_div_two_pow_succ]
  exact (abs_sub_le _ _ _).trans (add_le_add ((h1 i m hm' x hx).trans h7) ((h6 x hx).trans h7))

lemma congr (h : Good S D f) (h' : ∀ i, ∀ x ∈ D i, ∀ m, f i x m = g i x m) : Good S D g :=
  of_approx fun _ => ⟨f, h, fun i m _ x hx => by rw [h' i x hx m, sub_self, abs_zero]; positivity⟩

lemma bounded (h : Good S D f) (A : ℕ) : ∃ K : ℕ, ∀ i, ∀ m < A * S.p i, ∀ x ∈ D i, |f i x m| ≤ 2 ^ (K * S.p i) := by
  obtain ⟨C, hC⟩ := h A
  refine ⟨C + 1, fun i m hm x hx => ?_⟩
  obtain ⟨z, G, -, h2⟩ := hC i
  obtain ⟨-, h3, h4⟩ := h2 m hm
  have h5 : |(z m x : ℝ)| ≤ 2 ^ (C * S.p i) := by exact_mod_cast abs_le.2 ⟨(h3 x).1, (h3 x).2.le⟩
  have h6 : |(z m x : ℝ) / 2 ^ ((A + 1) * S.p i)| ≤ 2 ^ (C * S.p i) := by
    rw [abs_div, abs_of_pos (a := (2 : ℝ) ^ ((A + 1) * S.p i)) (by positivity)]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans h5
  have h7 : (1 : ℝ) / 2 ^ (A * S.p i) ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  have h8 : (1 : ℝ) ≤ 2 ^ (C * S.p i) := one_le_pow₀ (by norm_num)
  have h9 : (2 : ℝ) * 2 ^ (C * S.p i) ≤ 2 ^ ((C + 1) * S.p i) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) (by have := S.one_le i; rw [add_mul]; omega)
  calc |f i x m| ≤ |f i x m - z m x / 2 ^ ((A + 1) * S.p i)| + |(z m x : ℝ) / 2 ^ ((A + 1) * S.p i)| := by
        simpa using abs_add_le (f i x m - z m x / 2 ^ ((A + 1) * S.p i)) (z m x / 2 ^ ((A + 1) * S.p i))
    _ ≤ _ := by linarith [h4 x hx]

lemma add (hf : Good S D f) (hg : Good S D g) : Good S D fun i x m => f i x m + g i x m := by
  refine .of_calc (J := Bool) (f := fun b => cond b f g) (E := fun _ => D) (by rintro (_ | _); exacts [hg, hf]) fun A => ⟨A + 2, fun C =>
    ⟨5 * C + 14 + C, fun i y hy => ⟨fun m x => y true m x + y false m x + (0 : Fin 2).val, (A + 2 + 1) * S.p i, fun m hm => ?_⟩⟩⟩
  have hp := S.one_le i
  have hm' : m < (A + 2) * S.p i := hm.trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨h1, h2⟩ := hy true m hm'
  obtain ⟨h3, h4⟩ := hy false m hm'
  refine ⟨?_, fun G hG hG' _ => ?_, fun x hx => ?_⟩
  · refine Small.mono (w := C * S.p i + 1) (fun x => ?_) (by nlinarith)
    have := h1 x; have := h3 x
    rw [pow_succ]; simp only [Fin.val_zero]; push_cast; constructor <;> linarith
  · refine (Calc.add ((S.const _ i).mono hG) h1 h3 (hG' true m hm') (hG' false m hm') ((S.const _ i).mono hG).1).mono ?_
    have : S.p i ≤ S.p i ^ 2 := Nat.le_self_pow (by norm_num) _
    nlinarith
  · have h5 := (h2 x hx)
    have h6 := (h4 x hx)
    have h7 : (1 : ℝ) / 2 ^ ((A + 2) * S.p i) ≤ 1 / 2 ^ (A * S.p i + 1 + 1) := one_div_two_pow_le (by rw [add_mul]; omega)
    dsimp only [Bool.cond_true, Bool.cond_false] at h5 h6
    rw [← one_div_two_pow_succ]
    push_cast
    rw [Fin.val_zero, Nat.cast_zero, add_zero, add_div, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (h5.trans h7) (h6.trans h7))

/-- Products -/
lemma mul (hf : Good S D f) (hg : Good S D g) : Good S D fun i x m => f i x m * g i x m := by
  refine .of_calc (J := Bool) (f := fun b => cond b f g) (E := fun _ => D) (by rintro (_ | _); exacts [hg, hf]) fun A => ?_
  obtain ⟨K₁, hK₁⟩ := hf.bounded A
  obtain ⟨K₂, hK₂⟩ := hg.bounded A
  refine ⟨A + K₁ + K₂ + 3, fun C => ⟨(C + 1) * (12 * C + 20), fun i y hy =>
    ⟨fun m x => y true m x * y false m x, (A + K₁ + K₂ + 3 + 1) * S.p i + (A + K₁ + K₂ + 3 + 1) * S.p i, fun m hm => ?_⟩⟩⟩
  have hp := S.one_le i
  have hm' : m < (A + K₁ + K₂ + 3) * S.p i := hm.trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨h1, h2⟩ := hy true m hm'
  obtain ⟨h3, h4⟩ := hy false m hm'
  refine ⟨?_, fun G hG hG' _ => ?_, fun x hx => ?_⟩
  · refine Small.mono (w := C * S.p i + C * S.p i + 1) (small_of_abs_lt fun x => ?_) (calc
      _ ≤ (2 * C + 1) * S.p i := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (by nlinarith))
    rw [abs_mul, pow_succ, pow_add]
    have h5 : (0 : ℤ) < 2 ^ (C * S.p i) := by positivity
    nlinarith [mul_le_mul (abs_le_of_small (x := x) h1) (abs_le_of_small (x := x) h3) (abs_nonneg _) h5.le]
  · refine (Calc.mul ((S.const _ i).mono hG) h1 (hG' true m hm') h3 (hG' false m hm')).mono ?_
    calc (C * S.p i + 1) * (6 * (C * S.p i + C * S.p i) + 20) ≤ ((C + 1) * S.p i) * ((12 * C + 20) * S.p i) :=
          Nat.mul_le_mul (by nlinarith) (by nlinarith)
      _ = _ := by ring
  · have h5 := h2 x hx
    have h6 := h4 x hx
    have h7 := hK₁ i m hm x hx
    have h8 := hK₂ i m hm x hx
    dsimp only [Bool.cond_true, Bool.cond_false] at h5 h6
    set a := (y true m x : ℝ) / 2 ^ ((A + K₁ + K₂ + 3 + 1) * S.p i)
    set b := (y false m x : ℝ) / 2 ^ ((A + K₁ + K₂ + 3 + 1) * S.p i)
    have h9 : ((y true m x * y false m x : ℤ) : ℝ) / 2 ^ ((A + K₁ + K₂ + 3 + 1) * S.p i + (A + K₁ + K₂ + 3 + 1) * S.p i) =
        a * b := by simp only [a, b]; push_cast; rw [pow_add]; field_simp
    set η := (1 : ℝ) / 2 ^ ((A + K₁ + K₂ + 3) * S.p i)
    have h10 : 2 ^ (K₁ * S.p i) * 2 ^ (K₂ * S.p i) * η ≤ 1 / 2 ^ (A * S.p i + 3) := by
      rw [← pow_add, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
      exact pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h11 : (1 : ℝ) ≤ 2 ^ (K₁ * S.p i) := one_le_pow₀ (by norm_num)
    have h12 : (1 : ℝ) ≤ 2 ^ (K₂ * S.p i) := one_le_pow₀ (by norm_num)
    have h13 : η ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have h14 : 0 ≤ η := by positivity
    have h15 : |b| ≤ 2 ^ (K₂ * S.p i) + η := by
      have := abs_sub_abs_le_abs_sub b (g i x m); rw [abs_sub_comm] at this; linarith
    rw [h9, show f i x m * g i x m - a * b = f i x m * (g i x m - b) + (f i x m - a) * b by ring]
    have h16 : |f i x m * (g i x m - b)| ≤ 2 ^ (K₁ * S.p i) * η := by
      rw [abs_mul]; exact mul_le_mul h7 h6 (abs_nonneg _) (by positivity)
    have h17 : |(f i x m - a) * b| ≤ η * (2 ^ (K₂ * S.p i) + η) := by
      rw [abs_mul]; exact mul_le_mul h5 h15 (abs_nonneg _) h14
    have h18 : (1 : ℝ) / 2 ^ (A * S.p i + 1) = 4 * (1 / 2 ^ (A * S.p i + 3)) := by rw [pow_succ _ (_ + 2), pow_succ _ (_ + 1)]; field_simp; norm_num
    rw [h18]
    refine (abs_add_le _ _).trans ?_
    have h19 : 2 ^ (K₁ * S.p i) * η ≤ 2 ^ (K₁ * S.p i) * 2 ^ (K₂ * S.p i) * η := by
      rw [mul_right_comm]; exact le_mul_of_one_le_right (by positivity) h12
    have h20 : 2 ^ (K₂ * S.p i) * η ≤ 2 ^ (K₁ * S.p i) * 2 ^ (K₂ * S.p i) * η := by
      rw [mul_assoc]; exact le_mul_of_one_le_left (by positivity) h11
    nlinarith

/-- Other indices -/
lemma reindex (hf : Good S D f) (φ : I → ℕ → ℕ) (B : ℕ) (hφ : ∀ i m, φ i m ≤ B * (m + S.p i)) :
    Good S D fun i x m => f i x (φ i m) := by
  refine .of_reach fun A => ?_
  obtain ⟨C, hC⟩ := hf (B * (A + 1) + A + 1)
  refine ⟨C, fun i => ?_⟩
  obtain ⟨z, G, h1, h2⟩ := hC i
  have hp := S.one_le i
  refine ⟨fun m => z (φ i m), G, (B * (A + 1) + A + 1 + 1) * S.p i, h1, fun m hm => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 (φ i m) (calc
    φ i m ≤ B * (A * S.p i + S.p i) := (hφ i m).trans (Nat.mul_le_mul_left _ (by omega))
    _ = B * (A + 1) * S.p i := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (by omega) hp)
  exact ⟨h3, h4, fun x hx => (h5 x hx).trans (one_div_two_pow_le (by nlinarith))⟩

/-- Integers whose digits are available -/
lemma of_int (h : ∀ A : ℕ, ∃ C : ℕ, ∀ i, ∃ (z : ℕ → X i → ℤ) (T : ℕ), ∀ m < A * S.p i, Has (S.F C i) (z m) ∧
    Small (C * S.p i) (z m) ∧ ∀ x ∈ D i, |f i x m - z m x / 2 ^ T| ≤ 1 / 2 ^ (A * S.p i + 1)) : Good S D f :=
  .of_reach fun A => let ⟨C, hC⟩ := h A; ⟨C, fun i => let ⟨z, T, hz⟩ := hC i; ⟨z, _, T, .refl _ _, hz⟩⟩

lemma floor_bound {c : ℝ} {K T W : ℕ} (hc : |c| ≤ 2 ^ K) (hW : K + T + 1 ≤ W) (hT : 0 < T) :
    (-2 ^ W ≤ ⌊c * 2 ^ T⌋ ∧ ⌊c * 2 ^ T⌋ < 2 ^ W) ∧ |c - ⌊c * 2 ^ T⌋ / 2 ^ T| ≤ 1 / 2 ^ T := by
  have h1 : (0 : ℝ) < 2 ^ T := by positivity
  have h2 := Int.floor_le (c * 2 ^ T)
  have h3 := Int.lt_floor_add_one (c * 2 ^ T)
  constructor
  · have h4 : |(⌊c * 2 ^ T⌋ : ℝ)| < 2 ^ W := by
      have h5 : |c * 2 ^ T| ≤ 2 ^ (K + T) := by
        rw [abs_mul, abs_of_pos h1, pow_add]; exact mul_le_mul_of_nonneg_right hc h1.le
      have h6 : (2 : ℝ) * 2 ^ (K + T) ≤ 2 ^ W := by rw [← pow_succ']; exact pow_le_pow_right₀ (by norm_num) hW
      have h7 : (2 : ℝ) ≤ 2 ^ (K + T) := le_self_pow₀ (by norm_num) (by omega)
      rw [abs_lt]; rw [abs_le] at h5; constructor <;> linarith
    have h5 : |⌊c * 2 ^ T⌋| < 2 ^ W := by exact_mod_cast h4
    exact ⟨(abs_lt.1 h5).1.le, (abs_lt.1 h5).2⟩
  · rw [show c - ⌊c * 2 ^ T⌋ / 2 ^ T = (c * 2 ^ T - ⌊c * 2 ^ T⌋) / 2 ^ T by field_simp, abs_div, abs_of_pos h1,
      div_le_div_iff_of_pos_right h1, abs_le]
    constructor <;> linarith

/-- Constants -/
lemma const (c : I → ℕ → ℝ) (hc : ∀ A : ℕ, ∃ K : ℕ, ∀ i, ∀ m < A * S.p i, |c i m| ≤ 2 ^ (K * S.p i)) :
    Good S D fun i _ m => c i m := by
  refine .of_calc (J := Empty) (f := fun j => j.elim) (E := fun j => j.elim) (fun j => j.elim) fun A => ⟨0, fun _ => ?_⟩
  obtain ⟨K, hK⟩ := hc A
  refine ⟨K + A + 2, fun i _ _ => ⟨fun m _ => ⌊c i m * 2 ^ (A * S.p i + 1)⌋, A * S.p i + 1, fun m hm => ?_⟩⟩
  have h1 := floor_bound (W := (K + A + 2) * S.p i) (hK i m hm) (T := A * S.p i + 1) (by nlinarith [S.one_le i]) (by omega)
  exact ⟨fun _ => h1.1, fun G hG _ _ => (Has.const ((S.const _ i).mono hG) _).calc.mono (Nat.zero_le _), fun _ _ => h1.2⟩

/-- Constants that do not depend on the size -/
lemma real (c : ℝ) : Good S D fun _ _ _ => c :=
  const _ fun A => ⟨⌈|c|⌉₊, fun i _ _ => (Nat.le_ceil _).trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le)
    (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_right _ (S.one_le i))))⟩

lemma const_mul (c : ℝ) (hf : Good S D f) : Good S D fun i x m => c * f i x m := (real c).mul hf

lemma neg (hf : Good S D f) : Good S D fun i x m => -f i x m := (hf.const_mul (-1)).congr fun _ _ _ _ => by ring

lemma sub (hf : Good S D f) (hg : Good S D g) : Good S D fun i x m => f i x m - g i x m :=
  (hf.add hg.neg).congr fun _ _ _ _ => by ring

/-- We can recover a digit from its approximation. -/
lemma round_eq' {A' p : ℕ} (hp : 1 ≤ p) (hA : 2 ≤ A') {b : Fin 2} {y : ℤ} {r : ℝ} (hr : r = b.val)
    (h : |r - y / 2 ^ ((A' + 1) * p)| ≤ 1 / 2 ^ (A' * p)) : round ((A' + 1) * p - 1) y = b := by
  refine round_eq ?_
  rw [Nat.sub_add_cancel (by nlinarith), ← hr]
  refine h.trans ((one_div_two_pow_le (a := 2) (by nlinarith)).trans (by norm_num))

/-- **Tables.** We use the value of the function `c` for the class `cl x`. -/
lemma table {cl : ∀ i, X i → ℕ} (hcl : Good S D fun i x j => if j = cl i x then 1 else 0) {C₀ : ℕ}
    (hcl' : ∀ i, ∀ x ∈ D i, cl i x < C₀ * S.p i) (c : I → ℕ → ℕ → ℝ)
    (hc : ∀ A : ℕ, ∃ K : ℕ, ∀ i, ∀ j < C₀ * S.p i, ∀ m < A * S.p i, |c i j m| ≤ 2 ^ (K * S.p i)) :
    Good S D fun i x m => c i (cl i x) m := by
  refine .of_calc (J := Unit) (f := fun _ => _) (fun _ => hcl) fun A => ⟨C₀ + 2, fun C => ?_⟩
  obtain ⟨K, hK⟩ := hc A
  set A' := C₀ + 2
  refine ⟨C₀ * (5 * (C + A' + 1) + 7) + (K + A + 3) * (C₀ + 1), fun i y hy => ?_⟩
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  have hAA' : C₀ * p ≤ A' * p := Nat.mul_le_mul_right _ (by omega)
  have hpp : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  set d : ℕ → X i → Fin 2 := fun j x => round ((A' + 1) * p - 1) (y () j x)
  refine ⟨fun m x => ofDigits ((K + A + 2) * p) fun l => ∑ j ∈ Finset.range (C₀ * p), d j x * digit ⌊c i j m * 2 ^ (A * p + 1)⌋ l,
    A * p + 1, fun m hm => ⟨Small.mono (fun x => small_ofDigits _ _) (Nat.mul_le_mul_right _ (by nlinarith)), fun G hG h1 _ => ?_, fun x hx => ?_⟩⟩
  · have hc := (S.const _ i).mono hG
    have h2 := Comp.biUnion (F := G) (k := 5 * ((C + A' + 1) * p) + 7) (Finset.range (C₀ * p)) (fun j => {d j}) fun j hj => by
      have hj' : j < A' * p := (Finset.mem_range.1 hj).trans_le hAA'
      exact Comp.round hc ((hy () j hj').1.mono (Nat.mul_le_mul_right _ (by omega))) (h1 () j hj') (by
        have : (C + A' + 1) * p = C * p + (A' + 1) * p := by ring
        have : 1 ≤ (A' + 1) * p := by nlinarith
        omega)
    obtain ⟨H, h3, h4⟩ := Calc.select (W := (K + A + 2) * p) (M := C₀ * p) (e := d) (hc.mono (Set.subset_union_left (t := ⋃ j ∈ Finset.range (C₀ * p), {d j})))
      (fun j hj => .inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_range.2 hj)) rfl)) fun j => ⌊c i j m * 2 ^ (A * p + 1)⌋
    refine ⟨_, (h2.trans h3).mono subset_rfl ?_ subset_rfl, by rwa [← Set.union_assoc]⟩
    rw [Finset.card_range]
    calc C₀ * p * (5 * ((C + A' + 1) * p) + 7) + ((K + A + 2) * p + 1) * (C₀ * p)
        ≤ C₀ * p * ((5 * (C + A' + 1) + 7) * p) + ((K + A + 3) * p) * ((C₀ + 1) * p) := by
          refine Nat.add_le_add (Nat.mul_le_mul_left _ (by nlinarith)) (Nat.mul_le_mul (by nlinarith) (Nat.mul_le_mul_right _ (by omega)))
      _ = _ := by ring
  · have h1 : ∀ j < C₀ * p, d j x = if j = cl i x then 1 else 0 := fun j hj =>
      round_eq' hp (by omega) (by split_ifs <;> simp) ((hy () j (hj.trans_le hAA')).2 x hx)
    have h2 := floor_bound (W := (K + A + 2) * p) (hK i _ (hcl' i x hx) m hm) (T := A * p + 1) (by nlinarith) (by omega)
    dsimp only
    rw [select_eq (hcl' i x hx) h1 h2.1.1 h2.1.2]
    exact h2.2

/-- Case distinctions -/
lemma glue {D₁ D₂ : ∀ i, Set (X i)} (hf : Good S D₁ f) (hg : Good S D₂ g) {e : ∀ i, X i → ℝ} (he : Good S D fun i x _ => e i x)
    (hD : ∀ i, ∀ x ∈ D i, e i x = 1 ∧ x ∈ D₁ i ∨ e i x = 0 ∧ x ∈ D₂ i) :
    Good S D fun i x m => if e i x = 1 then f i x m else g i x m := by
  refine .of_calc (J := Option Bool) (f := fun b => b.elim (fun i x _ => e i x) fun b => cond b f g)
    (E := fun b => b.elim D fun b => cond b D₁ D₂) (by rintro (_ | _ | _); exacts [he, hg, hf])
    fun A => ⟨A + 2, fun C => ⟨5 * (C + A + 3) + 7 + 3 * C + 3, fun i y hy => ?_⟩⟩
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  set d : X i → Fin 2 := fun x => round ((A + 2 + 1) * p - 1) (y none 0 x)
  have hy0 := hy none 0 (by nlinarith)
  refine ⟨fun m x => if d x = 1 then y (some true) m x else y (some false) m x, (A + 2 + 1) * p, fun m hm => ?_⟩
  have hm' : m < (A + 2) * p := hm.trans_le (Nat.mul_le_mul_right _ (by omega))
  obtain ⟨h1, h2⟩ := hy (some true) m hm'
  obtain ⟨h3, h4⟩ := hy (some false) m hm'
  have h5 : Small (C * p) fun x => if d x = 1 then y (some true) m x else y (some false) m x := fun x => by
    dsimp only; split_ifs; exacts [h1 x, h3 x]
  refine ⟨h5.mono (Nat.mul_le_mul_right _ (by omega)), fun G hG hG' _ => ?_, fun x hx => ?_⟩
  · have hc := (S.const _ i).mono hG
    have h6 : Comp G _ {d} := Comp.round (w := (C + A + 3) * p) hc (hy0.1.mono (Nat.mul_le_mul_right _ (by omega))) (hG' none 0 (by nlinarith)) (by
        have : (C + A + 3) * p = C * p + (A + 2 + 1) * p := by ring
        have : 1 ≤ (A + 2 + 1) * p := by nlinarith
        omega)
    obtain ⟨H, h7, h8⟩ := Calc.of_digits (F := G ∪ {d}) (k := 3) h5 fun j _ => by
      have h6 := step_add (hc.mono (Set.subset_union_left (t := {d}))) (.inl (hG' (some true) m hm' j)) (.inl (hG' (some false) m hm' j))
      refine (h6.trans (Comp.step (.inl (.inl (hG' (some false) m hm' j))) (.inl (.inr rfl)) (.inr rfl))).mono subset_rfl (by norm_num) ?_
      rintro _ rfl
      refine .inr (funext fun x => ?_)
      obtain h7 | h7 : d x = 1 ∨ d x = 0 := by generalize d x = d; revert d; decide
      · rw [h7, ite_eq_left rfl, one_mul]
        generalize digit (y (some true) m x) j = a; generalize digit (y (some false) m x) j = b; revert a b; decide
      · rw [h7, zero_mul, add_zero]; rfl
    refine ⟨_, (h6.trans h7).mono subset_rfl ?_ subset_rfl, by rwa [← Set.union_assoc]⟩
    calc 5 * ((C + A + 3) * p) + 7 + (C * p + 1) * 3 ≤ (5 * (C + A + 3) + 7 + 3 * C + 3) * p := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  · have h8 : (1 : ℝ) / 2 ^ ((A + 2) * p) ≤ 1 / 2 ^ (A * p + 1) := one_div_two_pow_le (by nlinarith)
    have h9 := hy0.2 x hx
    dsimp only [Option.elim] at h9
    obtain ⟨h7, h10⟩ | ⟨h7, h10⟩ := hD i x hx
    · have h11 : d x = 1 := round_eq' hp (by omega) (by simp [h7]) h9
      simp only [h7, h11, ite_true]; exact (h2 x h10).trans h8
    · have h11 : d x = 0 := round_eq' hp (by omega) (by simp [h7]) h9
      simp only [h7, h11, zero_ne_one, ite_false]; exact (h4 x h10).trans h8

lemma system_step {J : Type*} [Fintype J] {v v' s s' : J → ℝ} {η E M w w' : ℝ} (hη : 0 ≤ η) (hE : 0 ≤ E)
    (h1 : ∀ b, |v b - v' b| ≤ η) (h2 : ∀ b, |s b| ≤ M * w) (h3 : ∀ b, |s b - s' b| ≤ E * w) (h4 : ∑ b, |v b| * w + 1 ≤ w') :
    |∑ b, v b * s b - ∑ b, v' b * s' b| ≤ Fintype.card J * (η * (M + E) * w) + E * (w' - 1) := by
  have h5 (b : J) : |v b * s b - v' b * s' b| ≤ η * (M + E) * w + E * (|v b| * w) := by
    have h6 : |v' b| ≤ |v b| + η := by have := abs_sub_abs_le_abs_sub (v' b) (v b); rw [abs_sub_comm] at this; linarith [h1 b]
    rw [show v b * s b - v' b * s' b = (v b - v' b) * s b + v' b * (s b - s' b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h7 := mul_le_mul (h1 b) (h2 b) (abs_nonneg _) hη
    have h8 := mul_le_mul h6 (h3 b) (abs_nonneg _) (by positivity)
    nlinarith
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun b _ => h5 b).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
  have := mul_le_mul_of_nonneg_left (show ∑ b, |v b| * w ≤ w' - 1 by linarith) hE
  linarith

/-- **Linear recurrences** for several sequences at once. The numbers `w m` control the growth. -/
lemma system {J : Type*} [Fintype J] {u s : J → ∀ i, X i → ℕ → ℝ} {v : J → J → ∀ i, X i → ℕ → ℝ}
    (hu : ∀ a, Good S D (u a)) (hv : ∀ a b, Good S D (v a b)) (h0 : ∀ i, ∀ x ∈ D i, ∀ a, s a i x 0 = u a i x 0)
    (hs : ∀ i, ∀ x ∈ D i, ∀ a m, s a i x (m + 1) = u a i x (m + 1) + ∑ b, v a b i x (m + 1) * s b i x m)
    (hw : ∀ A : ℕ, ∃ K : ℕ, ∀ i, ∀ x ∈ D i, ∃ w : ℕ → ℝ, ∀ m < A * S.p i, 1 ≤ w m ∧ w m ≤ 2 ^ (K * S.p i) ∧
      ∀ a, ∑ b, |v a b i x (m + 1)| * w m + 1 ≤ w (m + 1)) (a₀ : J) : Good S D (s a₀) := by
  classical
  set d := Fintype.card J
  have hd : 0 < d := Fintype.card_pos_iff.2 ⟨a₀⟩
  let e : J ≃ Fin d := Fintype.equivFin J
  let c : ℕ → J := fun n => e.symm ⟨n % d, Nat.mod_lt _ hd⟩
  have hc (m : ℕ) (b : J) : (d * m + (e b : ℕ)) / d = m ∧ c (d * m + e b) = b := by
    constructor
    · rw [Nat.mul_add_div hd, Nat.div_eq_of_lt (e b).2, add_zero]
    · simp only [c, Nat.mul_add_mod, Nat.mod_eq_of_lt (e b).2, Fin.eta, Equiv.symm_apply_apply]
  suffices h : Good S D fun i x n => s (c n) i x (n / d) by
    refine (h.reindex (fun _ m => d * m + e a₀) d fun i m => ?_).congr fun i x _ m => ?_
    · have := S.one_le i; have := (e a₀).2; nlinarith
    · rw [(hc m a₀).1, (hc m a₀).2]
  refine .of_calc (J := J ⊕ J × J) (f := Sum.elim u fun q => v q.1 q.2) (E := fun _ => D) (by rintro (a | q); exacts [hu a, hv _ _]) fun A => ?_
  obtain ⟨K, hK⟩ := hw A
  choose Ku' hKu' using fun a => (hu a).bounded A
  set Ku := ∑ a, Ku' a
  have hKu (a : J) (i) (m) (hm : m < A * S.p i) (x) (hx : x ∈ D i) : |u a i x m| ≤ 2 ^ (Ku * S.p i) :=
    (hKu' a i m hm x hx).trans (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))))
  set A' := A + Ku + 2 * K + d + 4
  refine ⟨A', fun C => ?_⟩
  set W' := C + (A' + 1) + Ku + K + 2
  refine ⟨d * ((W' + 1) * (6 * (C + W') + 20) + 5 * (C + W' + d) + 7) + 5 * (C + W' + d) + 7 + W', fun i y hy => ?_⟩
  set p := S.p i
  have hp : 1 ≤ p := S.one_le i
  set T := (A' + 1) * p
  let U : J → ℕ → X i → ℤ := fun a => y (.inl a)
  let V : J → J → ℕ → X i → ℤ := fun a b => y (.inr (a, b))
  let Z : ℕ → J → X i → ℤ := Nat.rec (fun a => U a 0) fun m Zm a x =>
    wrap (W' * p) ((∑ b, V a b (m + 1) x * Zm b x) / 2 ^ T + U a (m + 1) x)
  have hAA' : A * p ≤ A' * p := Nat.mul_le_mul_right _ (by omega)
  have h1 (m : ℕ) (hm : m < A * p) (a : J) : Small (W' * p) (Z m a) := by
    cases m with
    | zero => exact (hy (.inl a) 0 (by omega)).1.mono (Nat.mul_le_mul_right _ (by omega))
    | succ m => exact small_wrap _ _
  refine ⟨fun n => Z (n / d) (c n), T, fun n hn => ?_⟩
  have hn' : n / d < A * p := (Nat.div_le_self _ _).trans_lt hn
  refine ⟨(h1 _ hn' _).mono (Nat.mul_le_mul_right _ (by omega)), fun G hG h2 h3 => ?_, fun x hx => ?_⟩
  · show Calc G _ (Z (n / d) (c n))
    obtain ⟨m, hm⟩ : ∃ m, m = n / d := ⟨_, rfl⟩
    rw [← hm] at hn' ⊢
    have hnm : d * m ≤ n := hm ▸ Nat.mul_div_le n d
    have hconst : HasConst G := (S.const _ i).mono hG
    cases m with
    | zero => exact (h2 (.inl (c n)) 0 (by omega)).calc.mono (Nat.zero_le _)
    | succ m =>
      have h4 := Calc.sum_mul Finset.univ (P := fun b => V (c n) b (m + 1)) (Q := fun b => Z m b) hconst
        (fun b _ => ⟨(hy (.inr (c n, b)) (m + 1) (by omega)).1, h2 (.inr (c n, b)) (m + 1) (by omega)⟩)
        fun b _ => ⟨h1 m (by omega) b, by
          have h5 : Has G (Z ((d * m + e b) / d) (c (d * m + e b))) :=
            h3 (d * m + e b) (by have := (e b).2; rw [Nat.mul_succ] at hnm; omega)
          rwa [(hc m b).1, (hc m b).2] at h5⟩
      have h5 : Small (C * p + W' * p + d) fun x => (∑ b, V (c n) b (m + 1) x * Z m b x) / 2 ^ T :=
        (small_of_abs_lt fun x => (h4.2 x).trans_lt (by
          rw [pow_add _ (C * p + W' * p), mul_comm]
          exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.lt_two_pow_self) (by positivity))).div_two_pow _
      have h6 : Calc G _ fun x => (∑ b, V (c n) b (m + 1) x * Z m b x) / 2 ^ T + U (c n) (m + 1) x + ((0 : Fin 2).val : ℤ) :=
        (h4.1.div T).bind fun F' hF h6 => Calc.add (hconst.mono hF) h5
          ((hy (.inl (c n)) (m + 1) (by omega)).1.mono (by omega)) h6 ((h2 (.inl (c n)) (m + 1) (by omega)).mono hF) (hconst.mono hF).1
      refine ((h6.wrap (W' * p)).congr fun x => ?_).mono ?_
      · simp [Z]
      · rw [Finset.card_univ]
        have h7 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
        have h8 : (W' * p + 1) * (6 * (C * p + W' * p) + 20) ≤ (W' + 1) * (6 * (C + W') + 20) * p ^ 2 := calc
          _ ≤ ((W' + 1) * p) * ((6 * (C + W') + 20) * p) := Nat.mul_le_mul (by nlinarith) (by nlinarith)
          _ = _ := by ring
        have h9 : 5 * (C * p + W' * p + d) + 7 ≤ (5 * (C + W' + d) + 7) * p ^ 2 := calc
          _ ≤ (5 * (C + W' + d) + 7) * p := by nlinarith
          _ ≤ _ := Nat.mul_le_mul_left _ h7
        calc _ ≤ d * ((W' + 1) * (6 * (C + W') + 20) * p ^ 2 + (5 * (C + W' + d) + 7) * p ^ 2) + (5 * (C + W' + d) + 7) * p ^ 2 := by
              rw [add_assoc _ _ 7]; exact Nat.add_le_add (Nat.mul_le_mul_left _ (by omega)) h9
          _ = (d * ((W' + 1) * (6 * (C + W') + 20) + 5 * (C + W' + d) + 7) + 5 * (C + W' + d) + 7) * p ^ 2 := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · obtain ⟨w, hw⟩ := hK i x hx
    set M : ℝ := 2 ^ (Ku * p)
    set W₀ : ℝ := 2 ^ (K * p)
    set η : ℝ := 1 / 2 ^ (A' * p)
    set E : ℝ := η * (2 + 2 * d * M * W₀)
    have hM : 1 ≤ M := one_le_pow₀ (by norm_num)
    have hW₀ : 1 ≤ W₀ := one_le_pow₀ (by norm_num)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hη : 0 < η := by positivity
    have hE : 0 ≤ E := by positivity
    have hE' : E * W₀ ≤ 1 / 2 ^ (A * p + 1) := by
      have h4 : (d : ℝ) ≤ 2 ^ (d * p) := calc
        (d : ℝ) ≤ 2 ^ d := by exact_mod_cast Nat.lt_two_pow_self.le
        _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)
      have h5 : (2 + 2 * d * M * W₀) * W₀ ≤ 2 ^ 2 * 2 ^ (d * p) * M * W₀ * W₀ := by
        have h6 : 1 ≤ d * M * W₀ := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd' hM) hW₀
        have h7 : d * M * W₀ ≤ 2 ^ (d * p) * M * W₀ := by gcongr
        exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc E * W₀ = η * ((2 + 2 * d * M * W₀) * W₀) := by ring
        _ ≤ η * (2 ^ 2 * 2 ^ (d * p) * M * W₀ * W₀) := mul_le_mul_of_nonneg_left h5 hη.le
        _ = 2 ^ (2 + d * p + Ku * p + K * p + K * p) / 2 ^ (A' * p) := by simp only [M, W₀, η, pow_add]; ring
        _ ≤ _ := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
          refine pow_le_pow_right₀ (by norm_num) ?_
          have : A' * p = A * p + Ku * p + 2 * (K * p) + d * p + 4 * p := by simp only [A']; ring
          omega
    have hE1 : E ≤ M := calc
      E ≤ E * W₀ := le_mul_of_one_le_right hE hW₀
      _ ≤ 1 := hE'.trans ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)))
      _ ≤ M := hM
    have h2T : (0 : ℝ) < 2 ^ T := by positivity
    have hT : 1 / 2 ^ T ≤ η := one_div_two_pow_le (Nat.mul_le_mul_right _ (by omega))
    have key : ∀ m < A * p, ∀ a, |s a i x m| ≤ M * w m ∧ |s a i x m - Int.cast (Z m a x) / 2 ^ T| ≤ E * w m := by
      intro m
      induction m with
      | zero =>
        intro hm a
        obtain ⟨h4, h5, h6⟩ := hw 0 hm
        have h7 := (hy (.inl a) 0 (by omega)).2 x hx
        have h8 : η ≤ E := le_mul_of_one_le_right hη.le (by linarith [show 0 ≤ 2 * d * M * W₀ by positivity])
        rw [h0 i x hx a]
        exact ⟨(hKu a i 0 hm x hx).trans (le_mul_of_one_le_right (by positivity) h4),
          h7.trans (h8.trans (le_mul_of_one_le_right hE h4))⟩
      | succ m ih =>
        intro hm a
        obtain ⟨h4, h5, h6⟩ := hw m (show m < A * p by omega)
        obtain ⟨h7, h8, -⟩ := hw (m + 1) hm
        have h9 := (hy (.inl a) (m + 1) (by omega)).2 x hx
        have ih' := ih (by omega)
        have h10 := system_step (v := fun b => v a b i x (m + 1)) (v' := fun b => (V a b (m + 1) x : ℝ) / 2 ^ T)
          (s := fun b => s b i x m) (s' := fun b => Int.cast (Z m b x) / 2 ^ T) hη.le hE
          (fun b => (hy (.inr (a, b)) (m + 1) (by omega)).2 x hx) (fun b => (ih' b).1) (fun b => (ih' b).2) (h6 a)
        have h11 : |∑ b, v a b i x (m + 1) * s b i x m| ≤ M * (w (m + 1) - 1) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc _ ≤ ∑ b, M * (|v a b i x (m + 1)| * w m) := Finset.sum_le_sum fun b _ => by
                rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left (ih' b).1 (abs_nonneg (v a b i x (m + 1)))]
            _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (by linarith [h6 a]) (by positivity)
        have h12 : |s a i x (m + 1)| ≤ M * w (m + 1) := by
          rw [hs i x hx a m]
          refine (abs_add_le _ _).trans ?_
          linarith [hKu a i (m + 1) hm x hx]
        have h13 := abs_ediv_sub_le (∑ b, V a b (m + 1) x * Z m b x) T
        set q : ℤ := (∑ b, V a b (m + 1) x * Z m b x) / 2 ^ T
        have h14 : |∑ b, (V a b (m + 1) x : ℝ) / 2 ^ T * (Int.cast (Z m b x) / 2 ^ T) - (q : ℝ) / 2 ^ T| ≤ 1 / 2 ^ T := by
          rw [show ∑ b, (V a b (m + 1) x : ℝ) / 2 ^ T * (Int.cast (Z m b x) / 2 ^ T) = ((∑ b, V a b (m + 1) x * Z m b x : ℤ) : ℝ) / 2 ^ T / 2 ^ T by
            push_cast; rw [div_div, Finset.sum_div]; exact Finset.sum_congr rfl fun b _ => by rw [div_mul_div_comm], ← sub_div,
            abs_div, abs_of_pos h2T, div_le_div_iff_of_pos_right h2T, abs_sub_comm]
          exact h13
        have h15 : |s a i x (m + 1) - ((q + U a (m + 1) x : ℤ) : ℝ) / 2 ^ T| ≤ E * w (m + 1) := by
          have h16 : d * (η * (M + E) * w m) ≤ η * (2 * d * M * W₀) := calc
            _ ≤ d * (η * (M + M) * W₀) := by gcongr
            _ = _ := by ring
          calc _ = |(u a i x (m + 1) - U a (m + 1) x / 2 ^ T) + ((∑ b, v a b i x (m + 1) * s b i x m -
                ∑ b, (V a b (m + 1) x : ℝ) / 2 ^ T * (Int.cast (Z m b x) / 2 ^ T)) +
                (∑ b, (V a b (m + 1) x : ℝ) / 2 ^ T * (Int.cast (Z m b x) / 2 ^ T) - (q : ℝ) / 2 ^ T))| := by
                rw [hs i x hx a m]; push_cast; congr 1; ring
            _ ≤ η + ((d * (η * (M + E) * w m) + E * (w (m + 1) - 1)) + 1 / 2 ^ T) :=
              (abs_add_le _ _).trans (add_le_add h9 ((abs_add_le _ _).trans (add_le_add h10 h14)))
            _ ≤ η + ((η * (2 * d * M * W₀) + E * (w (m + 1) - 1)) + η) := by linarith
            _ = _ := by simp only [E]; ring
        refine ⟨h12, ?_⟩
        have h17 : Z (m + 1) a x = q + U a (m + 1) x := by
          have h18 : |((q + U a (m + 1) x : ℤ) : ℝ)| < 2 ^ (W' * p) := by
            have h19 : |((q + U a (m + 1) x : ℤ) : ℝ) / 2 ^ T| ≤ 2 * M * W₀ := by
              have h20 := abs_sub_abs_le_abs_sub (((q + U a (m + 1) x : ℤ) : ℝ) / 2 ^ T) (s a i x (m + 1))
              rw [abs_sub_comm] at h20
              have h21 : E * w (m + 1) ≤ M * W₀ := mul_le_mul hE1 h8 (by linarith) (by positivity)
              have h22 : M * w (m + 1) ≤ M * W₀ := mul_le_mul_of_nonneg_left h8 (by positivity)
              linarith
            rw [abs_div, abs_of_pos h2T, div_le_iff₀ h2T] at h19
            refine h19.trans_lt ?_
            rw [show 2 * M * W₀ * 2 ^ T = 2 ^ (1 + Ku * p + K * p + T) by simp only [M, W₀, pow_add]; ring]
            refine pow_lt_pow_right₀ (by norm_num) ?_
            have : W' * p = C * p + T + Ku * p + K * p + 2 * p := by simp only [W', T]; ring
            omega
          have h18' : |q + U a (m + 1) x| < 2 ^ (W' * p) := by exact_mod_cast h18
          exact wrap_eq (abs_lt.1 h18').1.le (abs_lt.1 h18').2
        rw [h17]; exact h15
    obtain ⟨-, h4⟩ := key (n / d) hn' (c n)
    exact h4.trans ((mul_le_mul_of_nonneg_left (hw _ hn').2.1 hE).trans hE')

/-- Recurrences with bounded factors -/
lemma recur {u v s : ∀ i, X i → ℕ → ℝ} (hu : Good S D u) (hv : Good S D v) (h0 : ∀ i, ∀ x ∈ D i, s i x 0 = u i x 0)
    (hs : ∀ i, ∀ x ∈ D i, ∀ m, s i x (m + 1) = u i x (m + 1) + v i x (m + 1) * s i x m)
    (hB : ∃ B, ∀ i, ∀ x ∈ D i, ∀ m, |v i x m| ≤ B) : Good S D s := by
  refine system (J := Unit) (u := fun _ => u) (v := fun _ _ => v) (s := fun _ => s) (fun _ => hu) (fun _ _ => hv)
    (fun i x hx _ => h0 i x hx) (fun i x hx _ m => by simpa using hs i x hx m) (fun A => ?_) ()
  obtain ⟨B, hB⟩ := hB
  refine ⟨A * ⌈|B|⌉₊.succ, fun i x hx => ⟨fun m => (|B| + 1) ^ (m + 1), fun m hm => ⟨one_le_pow₀ (by linarith [abs_nonneg B]), ?_, fun _ => ?_⟩⟩⟩
  · have h1 : |B| + 1 ≤ 2 ^ ⌈|B|⌉₊.succ := calc
      |B| + 1 ≤ (⌈|B|⌉₊.succ : ℕ) := by push_cast; linarith [Nat.le_ceil |B|]
      _ ≤ _ := by exact_mod_cast Nat.lt_two_pow_self.le
    refine (pow_le_pow_left₀ (by positivity) h1 _).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by nlinarith [Nat.mul_le_mul_right ⌈|B|⌉₊.succ hm])
  · have h1 : (1 : ℝ) ≤ (|B| + 1) ^ (m + 1) := one_le_pow₀ (by linarith [abs_nonneg B])
    have h2 := mul_le_mul_of_nonneg_right ((hB i x hx (m + 1)).trans (le_abs_self B)) (zero_le_one.trans h1)
    simp only [Finset.univ_unique, Finset.sum_singleton]
    rw [pow_succ _ (m + 1)]
    linarith

lemma pow (hf : Good S D fun i x _ => f i x 0) (hB : ∃ B, ∀ i, ∀ x ∈ D i, |f i x 0| ≤ B) : Good S D fun i x m => f i x 0 ^ m :=
  recur (u := fun _ _ m => if m = 0 then 1 else 0) (const (fun _ m => if m = 0 then 1 else 0) fun A => ⟨0, fun i m _ => by split_ifs <;> simp⟩)
    hf (by simp) (fun i x _ m => by simp [pow_succ']) (hB.imp fun B hB i x hx _ => hB i x hx)

lemma sum (hf : Good S D f) : Good S D fun i x m => ∑ j ∈ Finset.range (m + 1), f i x j :=
  recur hf (real 1) (by simp) (fun i x _ m => by rw [Finset.sum_range_succ]; ring) ⟨1, by simp⟩

/-- Finite sums whose number of terms is at most proportional to `p` -/
lemma sum_range (hf : Good S D f) (M : I → ℕ) (B : ℕ) (hM : ∀ i, M i ≤ B * S.p i) : Good S D fun i x _ => ∑ j ∈ Finset.range (M i), f i x j := by
  have h := (hf.mul (const (fun i j => if j < M i then 1 else 0) fun A => ⟨0, fun i m _ => by split_ifs <;> simp⟩)).sum.reindex
    (fun i _ => M i) B fun i m => (hM i).trans (Nat.mul_le_mul_left _ (by omega))
  refine h.congr fun i x _ m => ?_
  rw [Finset.sum_range_succ]
  simp only [lt_self_iff_false, ite_false, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj), mul_one]

end Good

end Jacobi
