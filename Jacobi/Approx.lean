import Jacobi.Count

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### One step approximates a multiple of the matrix `V` -/

variable {α β γ : ℝ} {m p C₀ : ℕ}

lemma wireIdx_k (hp : 1 ≤ p) (k j : Bits (Fin (m + 1))) : (wireIdx m p hp).k (Sum.elim (snoc k) (una j)) = label k :=
  congrArg label (funext fun t => snoc_castSucc k t)

lemma wireIdx_i (hp : 1 ≤ p) (k j : Bits (Fin (m + 1))) : (wireIdx m p hp).i (Sum.elim (snoc k) (una j)) = label (unf j) :=
  congrArg label (funext fun t => una_castSucc j t)

lemma wireIdx_e (hp : 1 ≤ p) (k j : Bits (Fin (m + 1))) : (wireIdx m p hp).e (Sum.elim (snoc k) (una j)) = j (Fin.last m) := una_last j

/-- The entries of the remainder in terms of the labels in the registers -/
lemma remainder_entry (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (k j : Bits (Fin (m + 1))) :
    (onLabels (V α β (2 ^ (m + 1))) - onLabels (of fun k j : Fin (2 ^ (m + 1)) => Ln α β (2 ^ (m + 1)) k j)) k j =
      ((wireIdx m p hp).entry α β (Sum.elim (snoc k) (una j)) : ℝ) := by
  have h1 := label_fold (j (Fin.last m)) (unf j)
  rw [fold_unf] at h1
  simp only [onLabels, Matrix.sub_apply, Matrix.map_apply, submatrix_apply, of_apply]
  rw [← Complex.ofReal_sub]
  congr 1
  unfold Idx.entry
  rw [wireIdx_e, wireIdx_k, wireIdx_i]
  split_ifs with h
  · have h2 : finFunctionFinEquiv j = Fin.rev (⟨label (unf j), (label_lt _).trans (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self m))⟩ : Fin (2 ^ (m + 1))) := by
      ext
      rw [h] at h1
      have h3 : (label j : ℝ) + label (unf j) + 1 = 2 ^ (m + 1) := by rw [h1, sg, pow_succ]; norm_num; ring
      have h4 : label j + label (unf j) + 1 = 2 ^ (m + 1) := by exact_mod_cast h3
      change label j = 2 ^ (m + 1) - (label (unf j) + 1)
      omega
    rw [h2]
    exact Rn_rev hα hβ _ _
  · have h2 : label j = label (unf j) := by
      rw [show j (Fin.last m) = 0 by omega] at h1
      have h3 : (label j : ℝ) = label (unf j) := by rw [h1, sg]; norm_num
      exact_mod_cast h3
    rw [V_eq_Vn hα hβ, Rn, ← h2]
    rfl

lemma wq_le (hγ : 0 < γ) (q : ℤ) : wq γ q ≤ 2 ^ (-(γ * |(q : ℝ)|)) := by
  have h1 : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have h2 : (0 : ℝ) < 2 ^ (-γ) := by positivity
  have h3 : (if q = 0 then 1 else 1 / 2 : ℝ) ≤ 1 := by split_ifs <;> norm_num
  have h4 : (1 - (2 : ℝ) ^ (-γ)) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  rw [wq]
  exact mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_left (sq_nonneg _) h3).trans h4)

lemma rpow_natAbs (γ : ℝ) (q : ℤ) : (2 : ℝ) ^ (-(γ / 2 * |(q : ℝ)|)) = (2 ^ (-(γ / 2))) ^ q.natAbs := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, Nat.cast_natAbs, Int.cast_abs]; ring_nf

/-- The error of the rounded entries -/
lemma ends_error (hγ : 0 < γ) (hC₀ : 2 ≤ γ * (C₀ - 1)) {C : ℝ} (ι : Idx) {c : Idx → ℝ} (hc : |c ι| ≤ 1) {ζ : ι.X → ℤ} (x : ι.X)
    (hC : √(2 ^ (ι.m + 1)) * |ι.entry α β x| ≤ C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))))
    (hζ : ι.near C₀ x → |(ζ x + 1) / 2 ^ (3 * ι.p) - ι.value α β γ c x| ≤ 2 / 2 ^ ι.p) :
    |((ι.nearDigit C₀ x).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * ι.p)) * (wq γ (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size)) - c ι * ι.entry α β x| ≤
      (2 + C) / 2 ^ ι.p * ((1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size * (2 ^ (-(γ / 2))) ^ (ι.gap x).natAbs) := by
  classical
  set q := ι.gap x
  have h0 : (0 : ℝ) < √(2 ^ (ι.m + 1)) := by positivity
  have hC' : 0 ≤ C := by
    by_contra h
    have h1 : (0 : ℝ) < (2 : ℝ) ^ (-((q : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(q : ℝ)|)) := by positivity
    nlinarith [mul_nonneg h0.le (abs_nonneg (ι.entry α β x))]
  have hs : (1 : ℝ) / √2 ≤ 1 := by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 one_le_two
  have h2 : (2 : ℝ) ^ (-(γ * |(q : ℝ)|)) = (2 ^ (-(γ / 2))) ^ q.natAbs * (2 : ℝ) ^ (-(γ / 2 * |(q : ℝ)|)) := by
    rw [← rpow_natAbs, ← Real.rpow_add two_pos]; ring_nf
  set y : ℝ := (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size
  have hy : 0 < y := by positivity
  rw [Idx.nearDigit_eq]
  split_ifs with h
  · have h4 := Idx.value_eq hγ c ι x (α := α) (β := β)
    have h5 : (2 : ℝ) ^ (-(γ / 2 * |(q : ℝ)|)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by have := abs_nonneg (q : ℝ); nlinarith)
    have h6 : wq γ q * (1 / √2 * y) ≤ (2 ^ (-(γ / 2))) ^ q.natAbs * (1 * y) := by
      refine mul_le_mul ((wq_le hγ q).trans ?_) (by gcongr) (by positivity) (by positivity)
      rw [h2]; exact mul_le_of_le_one_right (by positivity) h5
    have h7 : 0 < wq γ q * (1 / √2 * y) := mul_pos (wq_pos hγ q) (by positivity)
    rw [← h4, show ((1 : Fin 2).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * ι.p)) * (wq γ q * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size)) -
      wq γ q * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size) * ι.value α β γ c x =
      ((ζ x + 1) / 2 ^ (3 * ι.p) - ι.value α β γ c x) * (wq γ q * (1 / √2 * y)) by simp only [y, Fin.val_one, Nat.cast_one]; ring, abs_mul, abs_of_pos h7]
    calc _ ≤ 2 / 2 ^ ι.p * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 * y)) := mul_le_mul (hζ h) h6 h7.le (by positivity)
      _ = 2 / 2 ^ ι.p * (y * (2 ^ (-(γ / 2))) ^ q.natAbs) := by ring
      _ ≤ _ := by gcongr; linarith
  · have h4 : (ι.p : ℝ) ≤ γ / 2 * |(q : ℝ)| := by
      have h5 : ((C₀ - 1) * ι.p : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Idx.le_size ι x h
      have h6 : (0 : ℝ) ≤ ι.p := Nat.cast_nonneg _
      nlinarith
    have h5 : (2 : ℝ) ^ (-(γ / 2 * |(q : ℝ)|)) ≤ 1 / 2 ^ ι.p := by
      rw [← Real.rpow_natCast, one_div, ← Real.rpow_neg two_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h6 : (2 : ℝ) ^ (-((q : ℝ) / 2)) = √(2 ^ (ι.m + 1)) * y := by
      have h7 : √(2 ^ (ι.m + 1)) = √2 ^ (ι.m + 1) :=
        (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt two_pos.le])
      rw [show -((q : ℝ) / 2) = -(q : ℝ) / 2 by ring, Real.rpow_div_two_eq_sqrt _ two_pos.le, h7]
      simp only [q, y, Idx.gap]
      push_cast
      rw [neg_sub, Real.rpow_sub (by positivity), Real.rpow_add (by positivity)]
      norm_cast
      rw [_root_.one_div_pow, _root_.one_div_pow]; field_simp; ring
    have h7 : |ι.entry α β x| ≤ C * (y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p))) := by
      refine le_of_mul_le_mul_left (hC.trans ?_) h0
      rw [h6, h2, show √(2 ^ (ι.m + 1)) * (C * (y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p)))) = C * (√(2 ^ (ι.m + 1)) * y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p))) by ring]
      gcongr
    rw [Fin.val_zero, Nat.cast_zero, zero_mul, zero_mul, zero_sub, abs_neg, abs_mul]
    calc _ ≤ 1 * (C * (y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p)))) := mul_le_mul hc h7 (abs_nonneg _) zero_le_one
      _ = C / 2 ^ ι.p * (y * (2 ^ (-(γ / 2))) ^ q.natAbs) := by ring
      _ ≤ _ := by gcongr; linarith

/-! ### The mean value over the coins -/

section

variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]

lemma padH_mul {δ : Type*} (A : Matrix (Bits (ι ⊕ Γ)) δ ℂ) (x : Bits ι) (y : δ) : ((pad ι Γ)ᴴ * A) x y = A (Sum.elim x 0) y := by
  simp [Matrix.mul_apply, pad, conjTranspose_apply]

lemma average_apply {q : Γ → ℝ} (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) {P : Matrix (Bits (ι ⊕ Γ)) (Bits (ι ⊕ Γ)) ℂ}
    (hP : ∀ x y, (P * pad ι Γ) x y = if x ∘ .inl = y then ((√(weight q (x ∘ .inr)) : ℝ) : ℂ) else 0) (M : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) (x y : Bits ι) :
    (Pᴴ * (blocks M * P)) (Sum.elim x 0) (Sum.elim y 0) = ∑ c, (weight q c : ℂ) * M c x y := by
  have h1 := congrFun (congrFun (average q hq hP M) x) y
  rw [Matrix.sum_apply] at h1
  simp only [Matrix.smul_apply, smul_eq_mul] at h1
  rw [← h1, ← mul_pad (Pᴴ * (blocks M * P)), conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  exact (padH_mul _ x y).symm

end

/-- The register for the label among all qubits -/
def data (m W : ℕ) (S : Finset (Fin (m + 1) × Fin (m + 2))) : Fin (m + 1) ↪ (Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S :=
  ⟨fun t => .inl (.inl t.castSucc), fun t t' h => by simpa using h⟩

lemma load_data {W : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))} (x : Bits (Fin (m + 1))) :
    load (data m W S) x = Sum.elim (Sum.elim (snoc x) 0) 0 := by
  funext q
  have h0 (q : (Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) (h : ∀ t, data m W S t ≠ q) : load (data m W S) x q = 0 :=
    Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => h t ht
  rcases q with (t | t) | t
  · refine Fin.lastCases ?_ (fun t => ?_) t
    · exact (h0 _ fun t ht => (Fin.castSucc_lt_last t).ne (Sum.inl_injective (Sum.inl_injective ht))).trans (snoc_last x).symm
    · exact ((data m W S).injective.extend_apply _ _ t).trans (snoc_castSucc x t).symm
  · exact h0 _ fun t ht => Sum.inl_ne_inr (Sum.inl_injective ht)
  · exact h0 _ fun t ht => Sum.inl_ne_inr ht

/-! ### The matrix of one step -/

section

variable {W : ℕ} (α β) (A : unitaryGroup (Fin 2) ℂ) (S : Finset (Fin (m + 1) × Fin (m + 2)))

/-- The angles for the pairs of qubits -/
def angle (q : Fin (m + 1) × Fin (m + 2)) : ℝ := au (m + 1) α β q.1 * bt (m + 1) α β q.2

/-- The coefficient of the constant phase and of the phases for one qubit -/
def coeff (m : ℕ) : ℝ := (2 ^ (m + 1) + 1) / (2 * ν α β (2 ^ (m + 1) : ℕ))

/-- The circuit of one step for given coins -/
def step (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2) :
    Bits (Coins m W S) → Matrix (Bits (Fin (m + 2) ⊕ Fin (m + 1))) (Bits (Fin (m + 2) ⊕ Fin (m + 1))) ℂ :=
  oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ fun t => -2 * (coeff α β m * bt (m + 1) α β t))
    (l₅ (fun u => Real.pi * 2 ^ (u : ℕ) / 2 ^ (m + 1 + 1)) (wavePhase (angle α β)) (coeff α β m * ∑ t, bt (m + 1) α β t) (digitCtrl W ζ δ))

/-- The wave part with the pairs of qubits in `S` -/
def wavePart : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ :=
  of fun k j => ∑ s : Fin 2, Complex.exp ((coeff α β m * ∑ t, bt (m + 1) α β t * sg (fold s j t) +
      ∑ u : Fin (m + 1), Real.pi * 2 ^ (u : ℕ) / 2 ^ (m + 1 + 1) * ((k u).val : ℝ) : ℝ) * Complex.I) *
      twist S (angle α β) ((fourier (m + 1 + 1)).submatrix snoc id) k (fold s j)

/-- The factor that the random signs of the wave part cost -/
def cost : ℝ := ∏ q ∈ S, (|Real.cos (angle α β q)| + |Real.sin (angle α β q)|)

variable {A} {α β S}

/-- The entries of one step: a multiple of the wave part and a multiple of the rounded remainder -/
lemma step_entry (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)) (P : ℝ) {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} (hζ : Small W ζ)
    (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2) (hp : 1 ≤ p) (k j : Bits (Fin (m + 1))) :
    ∑ c : Bits (Coins m W S), (weight (chances P (waveCoins S (angle α β)) γ) c : ℂ) * step α β A S ζ δ c (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
      (1 - P) * (((1 / (2 * cost α β S)) : ℝ) * wavePart α β S k j) + P * (let ι := wireIdx m p hp; let x := Sum.elim (snoc k) (una j);
        (((δ x).val * ((ζ x + 1) / 2 ^ W) * (wq γ (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size)) : ℝ) : ℂ)) := by
  dsimp only
  unfold Idx.gap
  rw [wireIdx_k, wireIdx_i]
  exact sum_coins P _ γ _ (mean_wave A _ _ _ _ _ k j) (mean_ends hA _ _ _ _ hζ δ γ k j)

end

lemma cost_mem (S : Finset (Fin (m + 1) × Fin (m + 2))) : 1 ≤ cost α β S ∧ cost α β S ≤ Real.exp (∑ q ∈ S, |angle α β q|) := by
  constructor
  · refine Finset.one_le_prod₀ fun q _ => ?_
    have h1 := Real.sin_sq_add_cos_sq (angle α β q)
    rw [← sq_abs, ← sq_abs (Real.cos _)] at h1
    nlinarith [abs_nonneg (Real.sin (angle α β q)), abs_nonneg (Real.cos (angle α β q)), Real.abs_sin_le_one (angle α β q), Real.abs_cos_le_one (angle α β q)]
  · rw [Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun q _ => by positivity) fun q _ => ?_
    have h1 := Real.add_one_le_exp |angle α β q|
    have h2 : |Real.sin (angle α β q)| ≤ |angle α β q| := Real.abs_sin_le_abs
    have h3 := Real.abs_cos_le_one (angle α β q)
    linarith

/-- The bound on the numbers that the digits have to give -/
lemma abs_value_le (hγ : 0 < γ) {C s : ℝ} (ι : Idx) {c : Idx → ℝ} (hc : |c ι| ≤ 2 * s) (x : ι.X)
    (hC : √(2 ^ (ι.m + 1)) * |ι.entry α β x| ≤ C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|)))) :
    |ι.value α β γ c x| ≤ 2 * s * (C * (√2 / ((1 - 2 ^ (-γ)) ^ 2 / 2))) := by
  have h0 : (0 : ℝ) < (1 - 2 ^ (-γ)) ^ 2 / 2 := by
    have : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : (0 : ℝ) < 1 - 2 ^ (-γ) := by linarith
    positivity
  have h1 := wq_pos hγ (ι.gap x)
  have h2 := (abs_nonneg _).trans hc
  unfold Idx.value
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < √(2 ^ (ι.m + 1))), abs_of_pos (by positivity : (0 : ℝ) < √2 * 2 ^ ((ι.gap x : ℝ) / 2) / wq γ (ι.gap x))]
  calc _ ≤ 2 * s * (C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|)))) * (√2 * 2 ^ ((ι.gap x : ℝ) / 2) / ((1 - 2 ^ (-γ)) ^ 2 / 2 * 2 ^ (-(γ * |(ι.gap x : ℝ)|)))) := by
        refine mul_le_mul (mul_le_mul hc hC (by positivity) h2) ?_ (by positivity) (mul_nonneg h2 ((by positivity : (0 : ℝ) ≤ _).trans hC))
        gcongr; exact le_wq γ _
    _ = _ := by rw [Real.rpow_neg two_pos.le ((ι.gap x : ℝ) / 2)]; field_simp

lemma chances_mem (hγ : 0 < γ) {W : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))} {P : ℝ} (hP : P ∈ Set.Icc (0 : ℝ) 1) (ψ : Fin (m + 1) × Fin (m + 2) → ℝ) (t : Coins m W S) :
    chances P (waveCoins S ψ) γ t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases t with t | t | t | t
  · exact hP
  · exact waveCoins_mem ψ t
  · rcases t with t | t
    · exact ⟨by change (0 : ℝ) ≤ 2 ^ (-γ); positivity, Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)⟩
    · norm_num [chances, linkCoins]
  · norm_num [chances]

/-- **One step approximates a multiple of `V`.** The circuit contains one Fourier transform. The number of further gates is linear in the number
of qubits and cubic in the number of digits. -/
theorem exists_step (hα : -1 < α) (hβ : -1 < β) : ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s ≤ s₀ → ∃ K : ℕ, ∀ m p : ℕ, 1 ≤ m → 1 ≤ p →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : Fin (m + 1) ↪ κ) (W : Matrix (Bits κ) (Bits κ) ℂ), Fintype.card κ ≤ K * (m + p ^ 2) ∧
      Exact (m + 2) W 1 ((K * (m + p ^ 3) : ℕ) : ℝ) (K * (m + p ^ 2)) ∧ ‖block e e W - (s : ℂ) • onLabels (V α β (2 ^ (m + 1)))‖ ≤ K / 2 ^ p := by
  obtain ⟨Cw, hCw, hw⟩ := exists_waves hα hβ
  choose S hS1 hS2 hS3 using hw
  obtain ⟨γ, hγ, C, hC, hent⟩ := Idx.exists_entry_bound hα hβ
  obtain ⟨A, hA⟩ := exists_hadamard
  set C₀ : ℕ := ⌈2 / γ⌉₊ + 1 with hC₀'
  have hC₀ : 2 ≤ γ * (C₀ - 1) := by
    have := (div_le_iff₀' hγ).1 (Nat.le_ceil (2 / γ))
    rw [hC₀']; push_cast; linarith
  have hr : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  have hc₁ : (0 : ℝ) < (1 - 2 ^ (-γ)) ^ 2 / 2 := by
    have : (0 : ℝ) < 1 - 2 ^ (-γ) := by linarith
    positivity
  set C₁ := C * (√2 / ((1 - (2 : ℝ) ^ (-γ)) ^ 2 / 2))
  have hC₁ : 0 < C₁ := by positivity
  refine ⟨min (1 / (4 * Real.exp Cw)) (1 / (4 * C₁)), by positivity, fun s hs hs' => ?_⟩
  have hs1 : 4 * Real.exp Cw * s ≤ 1 := by
    have := hs'.trans (min_le_left _ _); rwa [le_div_iff₀' (by positivity)] at this
  have hs2 : 4 * C₁ * s ≤ 1 := by
    have := hs'.trans (min_le_right _ _); rwa [le_div_iff₀' (by positivity)] at this
  have hs3 : 4 * s ≤ 1 := by nlinarith [Real.one_le_exp hCw]
  let P (m p : ℕ) : ℝ := 1 - 2 * cost α β (S (m + 1) p) * s
  have hP (m p : ℕ) : 1 / 2 ≤ P m p ∧ P m p ≤ 1 := by
    obtain ⟨h1, h2⟩ := cost_mem (α := α) (β := β) (S (m + 1) p)
    have h3 := h2.trans (Real.exp_le_exp.2 (hS2 (m + 1) p))
    constructor <;> simp only [P] <;> nlinarith
  let c (ι : Idx) : ℝ := s / P ι.m ι.p
  have hc (ι : Idx) : |c ι| ≤ 2 * s := by
    have h1 := (hP ι.m ι.p).1
    rw [abs_of_pos (div_pos hs (by linarith)), div_le_iff₀ (by linarith)]; nlinarith
  obtain ⟨Cd, hd⟩ := Idx.exists_digits C₀ hα hβ hγ c fun ι => (hc ι).trans (by linarith)
  set r : ℝ := 2 ^ (-(γ / 2)) with hr'
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set T : ℝ := ∑' q : ℤ, r ^ q.natAbs
  have hT : 0 ≤ T := tsum_nonneg fun q => by positivity
  refine ⟨1000000 * (C₀ + Cd + 1) + ⌈Cw + 2 * (2 + C) * T⌉₊, fun m p hm hp => ?_⟩
  have hval (x) : |(wireIdx m p hp).value α β γ c x| ≤ 1 / 2 :=
    (abs_value_le hγ (wireIdx m p hp) (hc _) x (hent (wireIdx m p hp) hm x)).trans (by change 2 * s * C₁ ≤ 1 / 2; linarith)
  obtain ⟨ζ, G, h1, h2, h3, h4⟩ := hd (wireIdx m p hp) fun x _ => hval x
  have hP' : P m p ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [(hP m p).1], (hP m p).2⟩
  obtain ⟨Q, h5, h6⟩ := exists_prep (ι := Fin (m + 2) ⊕ Fin (m + 1)) (m := m + 2)
    (chances_mem (m := m) (W := 3 * p) (S := S (m + 1) p) hγ hP' (angle α β))
  have h7 := exact_step (S := S (m + 1) p) C₀ Cd hp h2 h3 (hS1 (m + 1) p) A (fun t => -2 * (coeff α β m * bt (m + 1) α β t))
    (fun u => Real.pi * 2 ^ (u : ℕ) / 2 ^ (m + 1 + 1)) (wavePhase (angle α β)) (coeff α β m * ∑ t, bt (m + 1) α β t)
  have h8 : (S (m + 1) p).card ≤ 4 * p ^ 2 := (hS1 (m + 1) p).trans (by nlinarith)
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have h9 : Fintype.card (Coins m (3 * p) (S (m + 1) p)) = m + 3 * p + (S (m + 1) p).card + 7 := by
    simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_fin, Fintype.card_coe]; ring
  refine ⟨_, inferInstance, inferInstance, data m (3 * p) (S (m + 1) p),
    Qᴴ * (blocks (step α β A (S (m + 1) p) ζ ((wireIdx m p hp).nearDigit C₀)) * Q), ?_, ?_, ?_⟩
  · rw [Fintype.card_sum, Fintype.card_sum, h9, Fintype.card_fin, Fintype.card_fin]
    calc _ ≤ 17 * (m + p ^ 2) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · refine (((h5.mono le_rfl (Nat.zero_le _)).mul h7).mul (h5.inv.mono le_rfl (Nat.zero_le _))).mono ?_ (Nat.mul_le_mul_right _ (by omega))
    rw [h9]
    norm_cast
    calc _ ≤ 200000 * (C₀ + Cd + 1) * (m + p ^ 3) + 28 * (m + p ^ 3) := by omega
      _ = (200000 * (C₀ + Cd + 1) + 28) * (m + p ^ 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · set D : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ := .of fun k j => ((let ι := wireIdx m p hp; let x := Sum.elim (snoc k) (una j);
      ((ι.nearDigit C₀ x).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * p)) * (wq γ (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size)) - c ι * ι.entry α β x : ℝ) : ℂ)
    have h10 : block (data m (3 * p) (S (m + 1) p)) (data m (3 * p) (S (m + 1) p)) (Qᴴ * (blocks (step α β A (S (m + 1) p) ζ ((wireIdx m p hp).nearDigit C₀)) * Q)) -
        (s : ℂ) • onLabels (V α β (2 ^ (m + 1))) =
        (s : ℂ) • (wavePart α β (S (m + 1) p) - onLabels (of fun k j : Fin (2 ^ (m + 1)) => Ln α β (2 ^ (m + 1)) k j)) + (P m p : ℂ) • D := by
      refine Matrix.ext fun k j => ?_
      have h11 := remainder_entry hα hβ hp k j
      have h12 : 0 < cost α β (S (m + 1) p) := one_pos.trans_le (cost_mem _).1
      have h13 : (1 - P m p) * (1 / (2 * cost α β (S (m + 1) p))) = s := by simp only [P]; field_simp; ring
      have h14 : P m p * c (wireIdx m p hp) = s := mul_div_cancel₀ s (by linarith [(hP m p).1] : P m p ≠ 0)
      have h13' := congrArg ((↑) : ℝ → ℂ) h13
      have h14' := congrArg ((↑) : ℝ → ℂ) h14
      push_cast at h13' h14'
      rw [Matrix.sub_apply] at h11
      rw [Matrix.sub_apply, block, submatrix_apply, load_data, load_data, average_apply (chances_mem hγ hP' (angle α β)) h6]
      refine (congrArg (· - _) (step_entry (W := 3 * p) (S := S (m + 1) p) (γ := γ) hA (P m p) h1 ((wireIdx m p hp).nearDigit C₀) hp k j)).trans ?_
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, D, of_apply]
      push_cast
      linear_combination wavePart α β (S (m + 1) p) k j * h13' + ((wireIdx m p hp).entry α β (Sum.elim (snoc k) (una j)) : ℂ) * h14' - (s : ℂ) * h11
    have h11 : ‖D‖ ≤ 2 * ((2 + C) / 2 ^ p) * T := by
      refine norm_sizes_le hr0.le hr1 (by positivity) D fun k j => ?_
      have h12 := ends_error hγ hC₀ (wireIdx m p hp) ((hc _).trans (by linarith)) (Sum.elim (snoc k) (una j)) (hent _ hm _) (h4 _)
      unfold Idx.gap at h12
      rw [wireIdx_k, wireIdx_i] at h12
      simp only [D, of_apply]
      rw [Complex.norm_real, Real.norm_eq_abs]
      unfold Idx.gap
      rw [wireIdx_k, wireIdx_i]
      exact h12
    rw [h10]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg hP'.1]
    have h12 : (Cw + 2 * (2 + C) * T : ℝ) ≤ (1000000 * (C₀ + Cd + 1) + ⌈Cw + 2 * (2 + C) * T⌉₊ : ℕ) := by
      push_cast; linarith [Nat.le_ceil (Cw + 2 * (2 + C) * T), (by positivity : (0 : ℝ) ≤ 1000000 * (C₀ + Cd + 1))]
    calc _ ≤ 1 * (Cw / 2 ^ p) + 1 * (2 * ((2 + C) / 2 ^ p) * T) :=
          add_le_add (mul_le_mul (by linarith) (hS3 (m + 1) p) (norm_nonneg _) zero_le_one) (mul_le_mul hP'.2 h11 (norm_nonneg _) zero_le_one)
      _ = (Cw + 2 * (2 + C) * T) / 2 ^ p := by ring
      _ ≤ _ := by gcongr

end Jacobi
