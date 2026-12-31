import Jacobi.Design6

/-!
# The rest of Theorem 6 through the branch of Theorem 1

The branch for the ends computes the digits of one number for each pair of labels, as in Theorem 1. For Theorem 6, this
number comes from the rest `R - [Win] R̄`, where `R̄` is the rest at the smallest labels of the classes. We first state the
lemmas of Theorem 1 for any number that can be computed, and for any list of functions that is available at the beginning.
-/

open Finset Matrix

noncomputable section

namespace Jacobi

variable {γ : ℝ}

namespace Idx

/-- The number that the digits have to give, so that the ends of the circuit give `t` -/
def valueOf (γ : ℝ) (ι : Idx) (x : ι.X) (t : ℝ) : ℝ :=
  √(2 ^ (ι.m + 1)) * t * (√2 * 2 ^ ((ι.gap x : ℝ) / 2) / wq γ (ι.gap x))

lemma valueOf_eq (hγ : 0 < γ) (ι : Idx) (x : ι.X) (t : ℝ) :
    wq γ (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size) * valueOf γ ι x t = t := by
  have h1 := (wq_pos hγ (ι.gap x)).ne'
  have h2 : (2 : ℝ) ^ ((ι.gap x : ℝ) / 2) = √2 ^ (ι.k x).size * √2 ^ (ι.i x).size / √2 ^ (ι.m + 1) := by
    rw [Real.rpow_div_two_eq_sqrt _ two_pos.le, gap]
    push_cast
    rw [Real.rpow_sub (by positivity), Real.rpow_add (by positivity)]
    norm_cast
  have h3 : √(2 ^ (ι.m + 1)) = √2 ^ (ι.m + 1) :=
    (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt two_pos.le])
  rw [valueOf, h2, h3, _root_.one_div_pow, _root_.one_div_pow]
  field_simp

/-- The digits of an integer that gives a number that can be computed -/
lemma exists_digits_of {S : Setting fun ι : Idx => ι.X} (hS : ∀ ι, S.p ι = ι.p) {D : ∀ ι : Idx, Set ι.X} {v : ∀ ι : Idx, ι.X → ℝ}
    (hv : Good S D fun ι x _ => v ι x) : ∃ C : ℕ, ∀ ι : Idx, (∀ x ∈ D ι, |v ι x| ≤ 1 / 2) →
      ∃ (ζ : ι.X → ℤ) (G : Set (ι.X → Fin 2)), Small (3 * ι.p) ζ ∧ Has G ζ ∧
        Reach (C * ι.p ^ 2) (S.F C ι) (C * ι.p ^ 3) (C * ι.p ^ 2) G ∧ ∀ x ∈ D ι, |(ζ x + 1) / 2 ^ (3 * ι.p) - v ι x| ≤ 2 / 2 ^ ι.p := by
  obtain ⟨C, hC⟩ := hv 2
  refine ⟨C, fun ι hι => ?_⟩
  obtain ⟨z, G, h1, h2⟩ := hC ι
  rw [hS] at h1 h2
  have hp := ι.one_le
  obtain ⟨h3, -, h4⟩ := h2 0 (by omega)
  refine ⟨fun x => Jacobi.wrap (3 * ι.p) (z 0 x), G, small_wrap _ _, h3.wrap _, h1, fun x hx => ?_⟩
  have h5 : |v ι x - z 0 x / 2 ^ (3 * ι.p)| ≤ 1 / 2 ^ (2 * ι.p) := h4 x hx
  have h6 := hι x hx
  have h7 : (1 : ℝ) / 2 ^ (2 * ι.p) ≤ 1 / 4 := (one_div_two_pow_le (by omega : 2 ≤ 2 * ι.p)).trans (by norm_num)
  have h8 : |(z 0 x : ℝ) / 2 ^ (3 * ι.p)| < 1 := by
    calc _ = |v ι x - (v ι x - z 0 x / 2 ^ (3 * ι.p))| := by rw [sub_sub_cancel]
      _ ≤ 1 / 2 + 1 / 4 := (abs_sub _ _).trans (add_le_add h6 (h5.trans h7))
      _ < 1 := by norm_num
  have h9 : (0 : ℝ) < 2 ^ (3 * ι.p) := by positivity
  rw [abs_div, abs_of_pos h9, div_lt_one h9, abs_lt] at h8
  have h10 : Jacobi.wrap (3 * ι.p) (z 0 x) = z 0 x := wrap_eq (by exact_mod_cast h8.1.le) (by exact_mod_cast h8.2)
  have h11 : (1 : ℝ) / 2 ^ (3 * ι.p) ≤ 1 / 2 ^ ι.p := one_div_two_pow_le (by omega)
  have h12 : (1 : ℝ) / 2 ^ (2 * ι.p) ≤ 1 / 2 ^ ι.p := one_div_two_pow_le (by omega)
  dsimp only
  rw [h10, show ((z 0 x : ℝ) + 1) / 2 ^ (3 * ι.p) - v ι x = -(v ι x - z 0 x / 2 ^ (3 * ι.p)) + 1 / 2 ^ (3 * ι.p) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ (3 * ι.p)), show (2 : ℝ) / 2 ^ ι.p = 1 / 2 ^ ι.p + 1 / 2 ^ ι.p by ring]
  exact add_le_add (h5.trans h12) h11

end Idx

open Idx in
/-- The error of the ends for a general number `t` -/
lemma ends_error_of (hγ : 0 < γ) {C₀ : ℕ} (hC₀ : 2 ≤ γ * (C₀ - 1)) {C : ℝ} (hC0 : 0 ≤ C) (ι : Idx) {ζ : ι.X → ℤ} (x : ι.X) (t : ℝ)
    (hC : ¬ι.near C₀ x → √(2 ^ (ι.m + 1)) * |t| ≤ C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))))
    (hζ : ι.near C₀ x → |(ζ x + 1) / 2 ^ (3 * ι.p) - valueOf γ ι x t| ≤ 2 / 2 ^ ι.p) :
    |((ι.nearDigit C₀ x).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * ι.p)) * (wq γ (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size)) - t| ≤
      (2 + C) / 2 ^ ι.p * ((1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size * (2 ^ (-(γ / 2))) ^ (ι.gap x).natAbs) := by
  classical
  set q := ι.gap x
  have h0 : (0 : ℝ) < √(2 ^ (ι.m + 1)) := by positivity
  have hs : (1 : ℝ) / √2 ≤ 1 := by rw [div_le_one (by positivity)]; exact Real.one_le_sqrt.2 one_le_two
  have h2 : (2 : ℝ) ^ (-(γ * |(q : ℝ)|)) = (2 ^ (-(γ / 2))) ^ q.natAbs * (2 : ℝ) ^ (-(γ / 2 * |(q : ℝ)|)) := by
    rw [← rpow_natAbs, ← Real.rpow_add two_pos]; ring_nf
  set y : ℝ := (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size
  have hy : 0 < y := by positivity
  rw [Idx.nearDigit_eq]
  split_ifs with h
  · have h4 := valueOf_eq hγ ι x t
    have h5 : (2 : ℝ) ^ (-(γ / 2 * |(q : ℝ)|)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by have := abs_nonneg (q : ℝ); nlinarith)
    have h6 : wq γ q * (1 / √2 * y) ≤ (2 ^ (-(γ / 2))) ^ q.natAbs * (1 * y) := by
      refine mul_le_mul ((wq_le hγ q).trans ?_) (by gcongr) (by positivity) (by positivity)
      rw [h2]; exact mul_le_of_le_one_right (by positivity) h5
    have h7 : 0 < wq γ q * (1 / √2 * y) := mul_pos (wq_pos hγ q) (by positivity)
    rw [← h4, show ((1 : Fin 2).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * ι.p)) * (wq γ q * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size)) -
      wq γ q * (1 / √2 * (1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size) * valueOf γ ι x t =
      ((ζ x + 1) / 2 ^ (3 * ι.p) - valueOf γ ι x t) * (wq γ q * (1 / √2 * y)) by simp only [y, Fin.val_one, Nat.cast_one]; ring, abs_mul, abs_of_pos h7]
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
    have h7 : |t| ≤ C * (y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p))) := by
      refine le_of_mul_le_mul_left ((hC h).trans ?_) h0
      rw [h6, h2, show √(2 ^ (ι.m + 1)) * (C * (y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p)))) = C * (√(2 ^ (ι.m + 1)) * y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p))) by ring]
      gcongr
    rw [Fin.val_zero, Nat.cast_zero, zero_mul, zero_mul, zero_sub, abs_neg]
    calc _ ≤ C * (y * ((2 ^ (-(γ / 2))) ^ q.natAbs * (1 / 2 ^ ι.p))) := h7
      _ = C / 2 ^ ι.p * (y * (2 ^ (-(γ / 2))) ^ q.natAbs) := by ring
      _ ≤ _ := by gcongr; linarith

/-! ### The layer with the digits for any list of functions that is available at the beginning -/

/-- **The layer with the digits**, if the functions of a list `L` are available at the beginning -/
lemma avail_l₅_of {m p M K cL : ℕ} (C : ℕ) {L : List (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)}
    (hL : Comp (wires (Fin (m + 2) ⊕ Fin (m + 1))) cL {f | f ∈ L}) (hcL : cL ≤ 30 * K * (m + 1 + p)) (hlen : L.length ≤ 30 * K * (m + 1 + p))
    (hCK : C + 1 ≤ K) (hp : 1 ≤ p) {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2} (hδ : δ ∈ L)
    {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {G : Set (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)} (hζ : Has G ζ)
    (hG : Reach (C * p ^ 2) {f | f ∈ L} (C * p ^ 3) (C * p ^ 2) G) {S : Finset (Fin (m + 1) × Fin (m + 2))} (φ : Fin (m + 1) → ℝ)
    (ψ : S → Fin 2 → ℝ) (Φ : ℝ) :
    Avail M {f | ∃ q ∈ l₅ φ ψ Φ (digitCtrl (3 * p) ζ δ), f = q.1}
      ((3000 * K * (m + p ^ 3 + S.card) : ℕ) : ℝ) (3000 * K * (m + p ^ 2 + S.card)) (3000 * K * (m + p ^ 2)) := by
  let π (z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m (3 * p) S)) : Bits (Fin (m + 2) ⊕ Fin (m + 1)) := z ∘ .inl
  have h1 : (· ∘ π) '' wires (Fin (m + 2) ⊕ Fin (m + 1)) ⊆ wires _ := by
    rintro _ ⟨_, ⟨q, rfl⟩ | rfl | rfl, rfl⟩
    exacts [.inl ⟨.inl q, rfl⟩, .inr (.inl rfl), .inr (.inr rfl)]
  have h2 := (hL.comp π).mono h1 le_rfl subset_rfl
  have h3 := (Avail.base (m := M)).stage h2 (L.map (· ∘ π)) fun f hf => .inr (by simpa using hf)
  obtain ⟨G', h4, h5, h6⟩ := (hG.comp π).mono_left (W := cL + C * p ^ 2) (F' := wires _ ∪ {f | f ∈ L.map (· ∘ π)}) (by omega)
    (by rintro _ ⟨f, hf, rfl⟩; exact .inr (List.mem_map.2 ⟨f, hf, rfl⟩))
  have h7 := ((h3.mono subset_rfl le_rfl le_rfl (max_le (Nat.zero_le _) (Nat.le_add_right _ _))).reach h4).comp
    (comp_digits (Set.subset_union_left.trans h6) (fun j => h5 ⟨_, hζ j, rfl⟩) (h6 (.inr (List.mem_map.2 ⟨δ, hδ, rfl⟩))) φ ψ Φ)
  rw [List.length_map] at h7
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have hK1 (q : ℕ) : C * q ≤ K * q := Nat.mul_le_mul_right _ (by omega)
  have hK2 (q : ℕ) : q ≤ K * q := Nat.le_mul_of_pos_left _ (by omega)
  have h8 := Nat.mul_le_mul_left K hp2
  have h9 := Nat.mul_le_mul_left K hp3
  have h10 := Nat.mul_le_mul_left K hp
  have h11 := hK1 p
  have h12 := hK1 (p ^ 2)
  have h13 := hK1 (p ^ 3)
  have h14 := hK2 m
  have h15 := hK2 p
  have h16 := hK2 S.card
  have h17 : 1 ≤ K := by omega
  refine h7.mono subset_rfl ?_ ?_ ?_
  · norm_cast
    simp only [mul_add, mul_assoc] at *
    omega
  · simp only [mul_add, mul_assoc] at *
    omega
  · simp only [mul_add, mul_assoc] at *
    omega

/-- **The size of one step**, if the functions of a list `L` are available at the beginning -/
lemma exact_step_of {m p K cL : ℕ} (C : ℕ) {L : List (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)}
    (hL : Comp (wires (Fin (m + 2) ⊕ Fin (m + 1))) cL {f | f ∈ L}) (hcL : cL ≤ 30 * K * (m + 1 + p)) (hlen : L.length ≤ 30 * K * (m + 1 + p))
    (hCK : C + 1 ≤ K) (hp : 1 ≤ p) {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2} (hδ : δ ∈ L)
    {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {G : Set (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)} (hζ : Has G ζ)
    (hG : Reach (C * p ^ 2) {f | f ∈ L} (C * p ^ 3) (C * p ^ 2) G) {S : Finset (Fin (m + 1) × Fin (m + 2))} (hS : S.card ≤ (p + 1) ^ 2)
    (A : unitaryGroup (Fin 2) ℂ) (φ : Fin (m + 2) → ℝ) (φ' : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) :
    Exact (m + 2) (blocks (oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ (digitCtrl (3 * p) ζ δ)))) 1
      ((200000 * K * (m + p ^ 3) : ℕ) : ℝ) (30000 * K * (m + p ^ 2)) := by
  have h5 := avail_l₅_of (M := m + 2) C hL hcL hlen hCK hp hδ hζ hG φ' ψ Φ
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have hc1 (q : ℕ) : q ≤ K * q := Nat.le_mul_of_pos_left _ (by omega)
  have h1 := hc1 m
  have h2 := hc1 S.card
  have h3 := Nat.mul_le_mul_left K hp2
  have h4 := Nat.mul_le_mul_left K hp3
  have h6 := Nat.mul_le_mul_left K hp
  have h7 : K * S.card ≤ 4 * (K * p ^ 2) := by nlinarith [Nat.mul_le_mul_left K hS]
  have h8 {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} {G : Set (Bits κ → Fin 2)} (h : Comp (wires κ) k G) (hk : k ≤ 20 * (m + 3) + S.card) :
      Avail (m + 2) G ((3000 * K * (m + p ^ 3 + S.card) : ℕ) : ℝ) (3000 * K * (m + p ^ 2 + S.card)) (3000 * K * (m + p ^ 2)) := by
    refine (Avail.of_comp h).mono subset_rfl ?_ ?_ (Nat.zero_le _)
    · norm_cast; simp only [mul_add, mul_assoc] at *; omega
    · simp only [mul_add, mul_assoc] at *; omega
  refine (exact_oneStep A (h8 comp_f₁ (by omega)) (h8 comp_f₂ (by omega)) (h8 (comp_l₃ φ) (by omega)) (h8 comp_f₄ (by omega)) h5 (h8 comp_f₆ (by omega))).mono ?_ ?_
  · rw [length_l₃, length_l₅, Fintype.card_fin]
    norm_cast; simp only [mul_add, mul_assoc] at *; omega
  · simp only [mul_add, mul_assoc] at *; omega

/-! ### The labels with the free digits set to zero -/

lemma size_canD {C : ℕ} (hC : 1 ≤ C) (k : ℕ) : (canD C (keyD C k)).size = k.size := congrArg Prod.fst (keyD_canD hC k)

lemma size_canP {C : ℕ} (hC : 1 ≤ C) (i : ℕ) : (canP C (keyP C i)).size = i.size := congrArg Prod.fst (keyP_canP hC i)

namespace Idx

/-- The labels with the free digits set to zero: the smallest labels of their classes -/
def mask (C : ℕ) (ι : Idx) : Idx where
  m := ι.m
  p := ι.p
  one_le := ι.one_le
  X := ι.X
  k x := canD C (keyD C (ι.k x))
  i x := canP C (keyP C (ι.i x))
  e := ι.e
  k_lt x := (canD_le C _).trans_lt (ι.k_lt x)
  i_lt x := (canP_le C _).trans_lt (ι.i_lt x)

lemma near_mask {C₀ C : ℕ} (hC : 1 ≤ C) (ι : Idx) (x : ι.X) : (mask C ι).near C₀ x ↔ ι.near C₀ x := by
  simp only [near, mask, size_canD hC, size_canP hC]

/-- The indicator of the window -/
def winD (Cw : ℕ) (ι : Idx) (x : ι.X) : Fin 2 := if Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size then 1 else 0

/-- The functions of the labels with the free digits set to zero -/
def maskList (C₀ Cc C : ℕ) (ι : Idx) : List (ι.X → Fin 2) := (mask Cc ι).list C₀ C

/-- The functions that are available at the beginning for Theorem 6: those of the labels, those of the labels with the free
digits set to zero, and the indicator of the window -/
def list6 (C₀ Cc Cw C : ℕ) (ι : Idx) : List (ι.X → Fin 2) := ι.list C₀ C ++ maskList C₀ Cc C ι ++ [winD Cw ι]

/-- The setting of Theorem 6 -/
def setting6 (C₀ Cc Cw : ℕ) : Setting fun ι : Idx => ι.X where
  p ι := ι.p
  F C ι := {f | f ∈ list6 C₀ Cc Cw C ι}
  one_le ι := ι.one_le
  mono {C C'} h ι f hf := by
    simp only [list6, Set.mem_ofPred_eq, List.mem_append, List.mem_singleton] at hf ⊢
    rcases hf with (hf | hf) | hf
    · exact .inl (.inl ((setting C₀).mono h ι hf))
    · exact .inl (.inr ((setting C₀).mono h (mask Cc ι) hf))
    · exact .inr hf
  const C ι := ⟨by simp [list6, list], by simp [list6, list]⟩

end Idx

open Idx

lemma Good.mono_setting {I : Type*} {X : I → Type*} {S S' : Setting X} (hp : ∀ i, S.p i = S'.p i) (hF : ∀ C i, S.F C i ⊆ S'.F C i)
    {D : ∀ i, Set (X i)} {f : ∀ i, X i → ℕ → ℝ} (h : Good S D f) : Good S' D f := fun A => by
  obtain ⟨C, hC⟩ := h A
  refine ⟨C, fun i => ?_⟩
  obtain ⟨z, G, h1, h2⟩ := hC i
  obtain ⟨G', h3, h4, -⟩ := h1.mono_left le_rfl (hF C i)
  rw [hp] at h3 h2
  exact ⟨z, G', h3, fun m hm => by obtain ⟨h5, h6, h7⟩ := h2 m hm; exact ⟨h5.mono h4, h6, h7⟩⟩

/-- The functions of the labels are available in the setting of Theorem 6. -/
lemma Good.to_setting6 {C₀ Cc Cw : ℕ} {D : ∀ ι : Idx, Set ι.X} {f : ∀ ι : Idx, ι.X → ℕ → ℝ} (h : Good (setting C₀) D f) :
    Good (setting6 C₀ Cc Cw) D f :=
  Good.mono_setting (S := setting C₀) (S' := setting6 C₀ Cc Cw) (fun _ => rfl) (fun C ι f hf => by
    simp only [setting6, list6, Set.mem_ofPred_eq, List.mem_append]; exact .inl (.inl hf)) h

/-- The functions of the labels with the free digits set to zero are available in the setting of Theorem 6. -/
lemma Good.of_mask {C₀ Cc Cw : ℕ} (hCc : 1 ≤ Cc) {f : ∀ ι : Idx, ι.X → ℕ → ℝ} (h : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) f) :
    Good (setting6 C₀ Cc Cw) (fun ι => {x | ι.near C₀ x}) fun ι x m => f (mask Cc ι) x m := fun A => by
  obtain ⟨C, hC⟩ := h A
  refine ⟨C, fun ι => ?_⟩
  obtain ⟨z, G, h1, h2⟩ := hC (mask Cc ι)
  obtain ⟨G', h3, h4, -⟩ := h1.mono_left le_rfl (F' := (setting6 C₀ Cc Cw).F C ι) fun f hf => by
    simp only [setting6, list6, Set.mem_ofPred_eq, List.mem_append]; exact .inl (.inr hf)
  exact ⟨z, G', h3, fun m hm => by
    obtain ⟨h5, h6, h7⟩ := h2 m hm
    exact ⟨h5.mono h4, h6, fun x hx => h7 x ((near_mask hCc ι x).2 hx)⟩⟩

/-! ### The entries of the rest as numbers that can be computed -/

namespace Idx

variable (α β : ℝ)

/-- The rest `R` at the labels of `ι`, with the correction of the row `k = 0` -/
def entryR (ι : Idx) (x : ι.X) : ℝ :=
  ι.entry α β x + if ι.k x = 0 then (1 - 1 / √2) * (if ι.e x = 1 then Ln β α (2 ^ (ι.m + 1)) 0 (ι.i x) else Ln α β (2 ^ (ι.m + 1)) 0 (ι.i x)) else 0

/-- The number for the branch of the ends in Theorem 6: the rest minus the rest at the smallest labels of the classes in the
window -/
def entryE (Cc Cw : ℕ) (ι : Idx) (x : ι.X) : ℝ := entryR α β ι x - (winD Cw ι x).val * entryR α β (mask Cc ι) x

/-- The number that the digits give in Theorem 6 -/
def value6 (cE : ℝ) (Cc Cw : ℕ) (γ : ℝ) (ι : Idx) (x : ι.X) : ℝ := valueOf γ ι x (cE * entryE α β Cc Cw ι x)

variable {α β} {C₀ : ℕ}

lemma ge_mem (ι : Idx) : ge ι.k 1 ∈ ι.list C₀ 1 := by
  simp only [list, List.mem_append, List.mem_flatMap, List.mem_range, List.mem_cons]
  exact .inr ⟨1, by have := ι.one_le; omega, by simp⟩

lemma good_entryR (hα : -1 < α) (hβ : -1 < β) :
    Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => √(2 ^ (ι.m + 1)) * entryR α β ι x := by
  have hz : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => if ι.k x = 0 then 1 else 0 :=
    ((Good.real 1).sub (Good.bits (v := fun ι _ => ge ι.k 1) fun A => ⟨1, fun ι _ _ => ge_mem ι⟩)).congr fun ι x _ _ => by
      by_cases h : ι.k x = 0
      · simp [h, ge]
      · have h1 : 1 ≤ (ι.k x).size := Nat.size_pos.2 (Nat.pos_of_ne_zero h)
        simp [h, ge, h1]
  have he : Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => if ι.e x = 1 then 1 else 0 :=
    (Good.bits (v := fun ι _ => ι.e) fun A => ⟨A, fun ι _ _ => by simp [setting, list]⟩).congr fun ι x _ _ => by
      generalize ι.e x = b; fin_cases b <;> simp
  have hL := he.ite ((pair.entry_L hβ hα).mono fun ι x hx => hx.1) ((pair.entry_L hα hβ).mono fun ι x hx => hx.1)
  refine ((good_entry hα hβ).add ((hz.mul hL).const_mul (1 - 1 / √2))).congr fun ι x _ _ => ?_
  rw [entryR, mul_add]
  by_cases h1 : ι.k x = 0 <;> by_cases h2 : ι.e x = 1 <;> simp only [h1, h2, ite_true, ite_false] <;> ring

lemma good_table {γ : ℝ} (hγ : 0 < γ) :
    Good (setting C₀) (fun ι => {x | ι.near C₀ x}) fun ι x _ => √2 * 2 ^ ((ι.gap x : ℝ) / 2) / wq γ (ι.gap x) := by
  refine .int_table good_size size_bound (fun _ q _ => √2 * 2 ^ ((q : ℝ) / 2) / wq γ q) fun A => ?_
  have h0 : (0 : ℝ) < (1 - 2 ^ (-γ)) ^ 2 / 2 := by
    have : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : (0 : ℝ) < 1 - 2 ^ (-γ) := by linarith
    positivity
  set c₁ := √2 / ((1 - (2 : ℝ) ^ (-γ)) ^ 2 / 2)
  have hc₁ : 0 < c₁ := by positivity
  refine ⟨⌈c₁⌉₊ + ⌈(1 / 2 + γ) * (C₀ + 2 : ℕ)⌉₊, fun ι q hq m _ => ?_⟩
  have h2 : |(q : ℝ)| ≤ (C₀ + 2 : ℕ) * ι.p := by exact_mod_cast hq
  have h3 := wq_pos hγ q
  have h4 : (2 : ℝ) ^ ((q : ℝ) / 2) ≤ 2 ^ (|(q : ℝ)| / 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_abs_self (q : ℝ)])
  have h5 : (1 : ℝ) ≤ ι.p := by exact_mod_cast ι.one_le
  rw [abs_of_nonneg (by positivity)]
  calc √2 * 2 ^ ((q : ℝ) / 2) / wq γ q ≤ √2 * 2 ^ (|(q : ℝ)| / 2) / ((1 - 2 ^ (-γ)) ^ 2 / 2 * 2 ^ (-(γ * |(q : ℝ)|))) := by gcongr; exact le_wq γ q
    _ = c₁ * (2 : ℝ) ^ ((1 / 2 + γ) * |(q : ℝ)|) := by
      rw [Real.rpow_neg two_pos.le (γ * _), add_mul, Real.rpow_add two_pos, show 1 / 2 * |(q : ℝ)| = |(q : ℝ)| / 2 by ring]
      simp only [c₁]; field_simp
    _ ≤ (2 : ℝ) ^ (⌈c₁⌉₊ * ι.p) * (2 : ℝ) ^ ((⌈(1 / 2 + γ) * (C₀ + 2 : ℕ)⌉₊ * ι.p : ℕ) : ℝ) := by
      gcongr
      · exact (Nat.le_ceil _).trans (Good.le_two_pow_mul (S := setting C₀) _ ι)
      · exact one_le_two
      · push_cast
        calc (1 / 2 + γ) * |(q : ℝ)| ≤ (1 / 2 + γ) * ((C₀ + 2 : ℕ) * ι.p) := by gcongr
          _ = (1 / 2 + γ) * (C₀ + 2 : ℕ) * ι.p := by ring
          _ ≤ _ := by gcongr; exact_mod_cast Nat.le_ceil _
    _ = _ := by rw [Real.rpow_natCast, ← pow_add, ← add_mul]; rfl

lemma good_entryE (hα : -1 < α) (hβ : -1 < β) {Cc Cw : ℕ} (hCc : 1 ≤ Cc) :
    Good (setting6 C₀ Cc Cw) (fun ι => {x | ι.near C₀ x}) fun ι x _ => √(2 ^ (ι.m + 1)) * entryE α β Cc Cw ι x := by
  have h1 := (good_entryR hα hβ (C₀ := C₀)).to_setting6 (Cc := Cc) (Cw := Cw)
  have h2 := (good_entryR hα hβ (C₀ := C₀)).of_mask (Cw := Cw) hCc
  have h3 : Good (setting6 C₀ Cc Cw) (fun ι => {x | ι.near C₀ x}) fun ι x _ => ((winD Cw ι x).val : ℝ) :=
    Good.bits (v := fun ι _ => winD Cw ι) fun A => ⟨0, fun ι _ _ => by simp [setting6, list6]⟩
  refine (h1.sub (h3.mul h2)).congr fun ι x _ _ => ?_
  simp only [entryE]
  change _ - _ * (√(2 ^ (ι.m + 1)) * _) = _
  ring

lemma good_value6 (hα : -1 < α) (hβ : -1 < β) {Cc Cw : ℕ} (hCc : 1 ≤ Cc) {γ : ℝ} (hγ : 0 < γ) (cE : ℝ) :
    Good (setting6 C₀ Cc Cw) (fun ι => {x | ι.near C₀ x}) fun ι x _ => value6 α β cE Cc Cw γ ι x := by
  refine (((Good.real cE).mul (good_entryE hα hβ hCc)).mul (good_table hγ).to_setting6).congr fun ι x _ _ => ?_
  simp only [value6, valueOf]
  ring

end Idx

end Jacobi

/-! ### The functions of Theorem 6 that are available at the beginning, computed from the wires -/

namespace Jacobi

lemma testBit_canD (C K j : ℕ) : (canD C (keyD C K)).testBit j = (decide (j = 0 ∨ K.size ≤ j + C) && K.testBit j) := by
  unfold canD keyD
  simp only
  split_ifs with h
  · rw [Nat.sub_eq_zero_of_le h, pow_zero, Nat.div_one]
    simp [show K.size ≤ j + C by omega]
  · push Not at h
    have hd : 2 ≤ 2 ^ (K.size - C) := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
    rw [mul_comm, Nat.testBit_two_pow_mul_add _ ((Nat.mod_lt _ two_pos).trans_le hd)]
    split_ifs with hj
    · rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp [Nat.testBit_zero]
      · have h2 : K % 2 < 2 ^ j := (Nat.mod_lt _ two_pos).trans_le (by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ _ := Nat.pow_le_pow_right two_pos hj0)
        rw [Nat.testBit_lt_two_pow h2]
        simp [hj0.ne', show ¬K.size ≤ j + C by omega]
    · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
      simp [show K.size ≤ j + C by omega]

lemma testBit_canP (C I j : ℕ) : (canP C (keyP C I)).testBit j = (decide (I.size ≤ j + C) && I.testBit j) := by
  unfold canP keyP
  simp only
  rw [Nat.testBit_mul_two_pow]
  by_cases h : I.size - C ≤ j
  · rw [Nat.testBit_div_two_pow, Nat.sub_add_cancel h]
    simp [h, show I.size ≤ j + C by omega]
  · simp [h, show ¬I.size ≤ j + C by omega]

lemma ofNat_div_eq (n b : ℕ) : (Fin.ofNat 2 (n / 2 ^ b) : Fin 2) = if n.testBit b then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ b) with h | h <;> simp [h, Fin.ext_iff]

end Jacobi

namespace Jacobi

namespace Idx

lemma bit_mask_k (C : ℕ) (ι : Idx) (b : ℕ) (x : ι.X) :
    bit (mask C ι).k b x = (if b = 0 then 1 else 1 + th (ι.k x).size (b + C + 1)) * bit ι.k b x := by
  change Fin.ofNat 2 (canD C (keyD C (ι.k x)) / 2 ^ b) = _ * Fin.ofNat 2 (ι.k x / 2 ^ b)
  rw [ofNat_div_eq, ofNat_div_eq, testBit_canD]
  have h' : b + C + 1 ≤ (ι.k x).size ↔ ¬(ι.k x).size ≤ b + C := by omega
  unfold th
  by_cases hb : b = 0 <;> by_cases h : (ι.k x).size ≤ b + C <;> by_cases ht : (ι.k x).testBit b <;>
    simp [hb, h, ht, h']

lemma bit_mask_i (C : ℕ) (ι : Idx) (b : ℕ) (x : ι.X) :
    bit (mask C ι).i b x = (1 + th (ι.i x).size (b + C + 1)) * bit ι.i b x := by
  change Fin.ofNat 2 (canP C (keyP C (ι.i x)) / 2 ^ b) = _ * Fin.ofNat 2 (ι.i x / 2 ^ b)
  rw [ofNat_div_eq, ofNat_div_eq, testBit_canP]
  have h' : b + C + 1 ≤ (ι.i x).size ↔ ¬(ι.i x).size ≤ b + C := by omega
  unfold th
  by_cases h : (ι.i x).size ≤ b + C <;> by_cases ht : (ι.i x).testBit b <;>
    simp [h, ht, h']

lemma th_add_th (s a : ℕ) : th s a + th s (a + 1) = if s = a then 1 else 0 := by
  unfold th; split_ifs <;> first | rfl | omega

lemma sum_th {M s : ℕ} (hs : s < M) (v : ℕ → Fin 2) : ∑ a ∈ range M, (th s a + th s (a + 1)) * v a = v s := by
  simp only [th_add_th, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (mem_range.2 hs)]

lemma winD_eq (Cw : ℕ) (ι : Idx) (x : ι.X) : winD Cw ι x =
    (∑ a ∈ range (ι.m + 2), (th (ι.k x).size a + th (ι.k x).size (a + 1)) * th (ι.i x).size (ι.m + 1 - Cw - a)) *
      (1 + ∑ a ∈ range (ι.m + 2), (th (ι.k x).size a + th (ι.k x).size (a + 1)) * th (ι.i x).size (ι.m + 1 + Cw + 1 - a)) := by
  have hs : (ι.k x).size < ι.m + 2 := Nat.lt_succ_of_le (ι.size_k x)
  rw [sum_th hs, sum_th hs]
  simp only [winD, Win, th]
  split_ifs <;> first | decide | omega


lemma comp_mask_k (C : ℕ) (ι : Idx) {F : Set (ι.X → Fin 2)} (h : HasConst F) (hk : ∀ a, (fun x => th (ι.k x).size a) ∈ F)
    (hb : ∀ b, bit ι.k b ∈ F) : Comp F ((ι.m + 1) * 2) {g | ∃ b < ι.m + 1, g = bit (mask C ι).k b} :=
  Comp.family (ι.m + 1) fun b _ => by
    by_cases hb0 : b = 0
    · rw [show bit (mask C ι).k b = bit ι.k b from funext fun x => (bit_mask_k C ι b x).trans (by rw [ite_eq_left hb0, one_mul])]
      exact (Comp.var (hb b)).mono subset_rfl (Nat.zero_le _) subset_rfl
    · rw [show bit (mask C ι).k b = fun x => (1 + th (ι.k x).size (b + C + 1)) * bit ι.k b x from
        funext fun x => (bit_mask_k C ι b x).trans (by rw [ite_eq_right hb0])]
      exact Comp.mul h (Comp.add h (.var h.2) (.var (hk _))) (.var (hb b))

lemma comp_mask_i (C : ℕ) (ι : Idx) {F : Set (ι.X → Fin 2)} (h : HasConst F) (hi : ∀ a, (fun x => th (ι.i x).size a) ∈ F)
    (hb : ∀ b, bit ι.i b ∈ F) : Comp F (ι.m * 2) {g | ∃ b < ι.m, g = bit (mask C ι).i b} :=
  Comp.family ι.m fun b _ => by
    rw [show bit (mask C ι).i b = fun x => (1 + th (ι.i x).size (b + C + 1)) * bit ι.i b x from funext fun x => bit_mask_i C ι b x]
    exact Comp.mul h (Comp.add h (.var h.2) (.var (hi _))) (.var (hb b))

lemma bit_mask_k_mem (C : ℕ) (ι : Idx) {F : Set (ι.X → Fin 2)} (h : HasConst F) (b : ℕ) :
    bit (mask C ι).k b ∈ F ∪ {g | ∃ b < ι.m + 1, g = bit (mask C ι).k b} := by
  rcases lt_or_ge b (ι.m + 1) with hb | hb
  · exact .inr ⟨b, hb, rfl⟩
  · refine .inl ?_
    rw [show bit (mask C ι).k b = fun _ => 0 from funext fun x => by
      rw [bit, Nat.div_eq_of_lt (((mask C ι).k_lt x).trans_le (Nat.pow_le_pow_right two_pos hb))]; rfl]
    exact h.1

lemma bit_mask_i_mem (C : ℕ) (ι : Idx) {F : Set (ι.X → Fin 2)} (h : HasConst F) (b : ℕ) :
    bit (mask C ι).i b ∈ F ∪ {g | ∃ b < ι.m, g = bit (mask C ι).i b} := by
  rcases lt_or_ge b ι.m with hb | hb
  · exact .inr ⟨b, hb, rfl⟩
  · refine .inl ?_
    rw [show bit (mask C ι).i b = fun _ => 0 from funext fun x => by
      rw [bit, Nat.div_eq_of_lt (((mask C ι).i_lt x).trans_le (Nat.pow_le_pow_right two_pos hb))]; rfl]
    exact h.1

lemma comp_winD (Cw : ℕ) (ι : Idx) {F : Set (ι.X → Fin 2)} (h : HasConst F) (hk : ∀ a, (fun x => th (ι.k x).size a) ∈ F)
    (hi : ∀ a, (fun x => th (ι.i x).size a) ∈ F) : Comp F (3 * (ι.m + 2) + 2) {winD Cw ι} := by
  have h1 : Comp F ((ι.m + 2) * 1) {g | ∃ a < ι.m + 2, g = fun x => th (ι.k x).size a + th (ι.k x).size (a + 1)} :=
    Comp.family _ fun a _ => (Comp.add h (.var (hk a)) (.var (hk (a + 1)))).mono subset_rfl (by norm_num) subset_rfl
  refine (h1.bind (k' := 2 * (ι.m + 2) + 2) fun F' hF hG => ?_).mono subset_rfl (by omega) subset_rfl
  have h' := h.mono hF
  have hA := Comp.sum h' (u := fun a x => th (ι.k x).size a + th (ι.k x).size (a + 1))
    (v := fun a x => th (ι.i x).size (ι.m + 1 - Cw - a)) (ι.m + 2) (fun a ha => hG ⟨a, ha, rfl⟩) fun a _ => hF (hi _)
  have hB := Comp.sum h' (u := fun a x => th (ι.k x).size a + th (ι.k x).size (a + 1))
    (v := fun a x => th (ι.i x).size (ι.m + 1 + Cw + 1 - a)) (ι.m + 2) (fun a ha => hG ⟨a, ha, rfl⟩) fun a _ => hF (hi _)
  rw [show winD Cw ι = _ from funext (winD_eq Cw ι)]
  exact (Comp.mul h' hA (Comp.add h' (.var h'.2) hB)).mono subset_rfl (by omega) subset_rfl

end Idx

open Idx in
/-- The functions that are available at the beginning in Theorem 6, computed from the wires -/
lemma comp_list6 (Cn Cc Cw C : ℕ) {m p : ℕ} (hp : 1 ≤ p) :
    Comp (wires (Fin (m + 2) ⊕ Fin (m + 1))) (100 * (Cn + C + 1) * (m + 1 + p)) {f | f ∈ list6 Cn Cc Cw C (wireIdx m p hp)} := by
  set ι := wireIdx m p hp
  have h0 := wires_const (Fin (m + 2) ⊕ Fin (m + 1))
  have hbk : ∀ b, bit ι.k b ∈ wires _ := bit_label_mem h0 fun t => wire _
  have hbi : ∀ b, bit ι.i b ∈ wires _ := bit_label_mem h0 fun t => wire _
  have hA := ι.comp_list (C₀ := Cn) C h0 (wire _) hbk hbi
  have hT := (comp_th h0 (l := fun x : Bits (Fin (m + 2) ⊕ Fin (m + 1)) => fun t : Fin (m + 1) => x (.inl t.castSucc)) fun t => wire _).union
    (comp_th h0 (l := fun x : Bits (Fin (m + 2) ⊕ Fin (m + 1)) => fun t : Fin m => x (.inr t.castSucc)) fun t => wire _)
  have hB : Comp (wires _) ((m + 1) * 3 + m * 3 + (((m + 1) * 2 + m * 2 + (3 * (m + 2) + 2)) + 30 * (Cn + C + 1) * (m + 1 + p)))
      ({winD Cw ι} ∪ {f | f ∈ maskList Cn Cc C ι}) := by
    refine hT.bind fun F₁ g₁ e₁ => ?_
    have h1 := h0.mono g₁
    have hk (a : ℕ) : (fun x => th (ι.k x).size a) ∈ F₁ := e₁ (.inl ⟨a, rfl⟩)
    have hi (a : ℕ) : (fun x => th (ι.i x).size a) ∈ F₁ := e₁ (.inr ⟨a, rfl⟩)
    have h2 := ((comp_mask_k Cc ι h1 hk fun b => g₁ (hbk b)).union (comp_mask_i Cc ι h1 hi fun b => g₁ (hbi b))).union (comp_winD Cw ι h1 hk hi)
    refine (h2.trans ((mask Cc ι).comp_list (C₀ := Cn) C (h1.mono Set.subset_union_left) (.inl (g₁ (wire _)))
      (fun b => ?_) fun b => ?_)).mono subset_rfl le_rfl ?_
    · rcases bit_mask_k_mem Cc ι h1 b with h | h
      exacts [.inl h, .inr (.inl (.inl h))]
    · rcases bit_mask_i_mem Cc ι h1 b with h | h
      exacts [.inl h, .inr (.inl (.inr h))]
    · rintro f (hf | hf)
      exacts [.inl (.inr hf), .inr hf]
  refine (hA.union hB).mono subset_rfl ?_ ?_
  · have h1 : 3 * (m + 2) + 2 ≤ 8 * (m + 1 + p) := by omega
    have h2 : (m + 1) * 3 + m * 3 + ((m + 1) * 2 + m * 2) ≤ 10 * (m + 1 + p) := by omega
    have h3 : 18 * (m + 1 + p) ≤ 40 * (Cn + C + 1) * (m + 1 + p) := Nat.mul_le_mul_right _ (by omega)
    change 30 * (Cn + C + 1) * (m + 1 + p) + ((m + 1) * 3 + m * 3 + (((m + 1) * 2 + m * 2 + (3 * (m + 2) + 2)) + 30 * (Cn + C + 1) * (m + 1 + p))) ≤ _
    nlinarith
  · intro f hf
    change f ∈ list6 Cn Cc Cw C ι at hf
    rw [list6, List.mem_append, List.mem_append, List.mem_singleton] at hf
    rcases hf with (hf | hf) | rfl
    exacts [.inl hf, .inr (.inr hf), .inr (.inl rfl)]

/-! ### The bounds on the numbers of the branch of the ends -/

section Bounds

variable {α β : ℝ}

lemma R_lab_Rp {N : ℕ} (k : Fin N) (e : Fin 2) (i : Fin (N / 2)) :
    R α β N k (lab N e i) = (Rp α β N k 0 i + (-1) ^ (e : ℕ) * Rp α β N k 1 i) / √2 := by
  have h2 : √2 ^ 2 = 2 := Real.sq_sqrt two_pos.le
  have h3 : √2 ≠ 0 := by positivity
  unfold Rp
  fin_cases e <;> field_simp <;> simp <;> ring

namespace Idx

lemma i_lt_half (ι : Idx) (x : ι.X) : ι.i x < 2 ^ (ι.m + 1) / 2 := by
  rw [pow_succ, Nat.mul_div_cancel _ two_pos]; exact ι.i_lt x

lemma entryR_eq (hα : -1 < α) (hβ : -1 < β) (ι : Idx) (x : ι.X) :
    entryR α β ι x = R α β (2 ^ (ι.m + 1)) ⟨ι.k x, ι.k_lt x⟩ (lab _ (ι.e x) ⟨ι.i x, ι.i_lt_half x⟩) := by
  rw [R_lab hα hβ, entryR, entry]

lemma entryR_mask_eq (hα : -1 < α) (hβ : -1 < β) (C : ℕ) (ι : Idx) (x : ι.X) :
    entryR α β (mask C ι) x = R α β (2 ^ (ι.m + 1)) (cK C ⟨ι.k x, ι.k_lt x⟩) (lab _ (ι.e x) (cI C ⟨ι.i x, ι.i_lt_half x⟩)) :=
  entryR_eq hα hβ (mask C ι) x

/-- In the window, the number for the branch of the ends is small. -/
lemma entryE_win (hα : -1 < α) (hβ : -1 < β) (Cw : ℕ) {η : ℝ} (hη : 0 < η) : ∃ C₁ : ℕ, 1 ≤ C₁ ∧ ∀ Cc, C₁ ≤ Cc → ∀ (ι : Idx) (x : ι.X),
    Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size → √(2 ^ (ι.m + 1)) * |entryE α β Cc Cw ι x| ≤ 2 * η := by
  obtain ⟨C₁, h1, h2⟩ := smooth_Rc hα hβ Cw hη
  refine ⟨C₁, h1, fun Cc hCc ι x hw => ?_⟩
  set k : Fin (2 ^ (ι.m + 1)) := ⟨ι.k x, ι.k_lt x⟩
  set i : Fin (2 ^ (ι.m + 1) / 2) := ⟨ι.i x, ι.i_lt_half x⟩
  have h3 (σ : Fin 2) : |Rp α β (2 ^ (ι.m + 1)) (cK Cc k) σ (cI Cc i) - Rp α β (2 ^ (ι.m + 1)) k σ i| ≤ η / √(2 ^ (ι.m + 1)) := by
    rw [← Rc_key]; exact h2 Cc hCc (ι.m + 1) (by omega) k σ i hw
  have h4 : winD Cw ι x = 1 := ite_eq_left hw
  have h5 : |(-1 : ℝ) ^ (ι.e x : ℕ)| = 1 := by rw [abs_pow, abs_neg, abs_one, one_pow]
  have h6 : (0 : ℝ) < √(2 ^ (ι.m + 1)) := by positivity
  have h7 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 one_le_two
  rw [entryE, h4, entryR_eq hα hβ, entryR_mask_eq hα hβ, R_lab_Rp, R_lab_Rp, Fin.val_one, Nat.cast_one, one_mul]
  have h8 := h3 0
  have h9 := h3 1
  generalize Rp α β (2 ^ (ι.m + 1)) (cK Cc k) 0 (cI Cc i) = a' at h8 ⊢
  generalize Rp α β (2 ^ (ι.m + 1)) (cK Cc k) 1 (cI Cc i) = b' at h9 ⊢
  generalize Rp α β (2 ^ (ι.m + 1)) k 0 i = a at h8 ⊢
  generalize Rp α β (2 ^ (ι.m + 1)) k 1 i = b at h9 ⊢
  generalize (-1 : ℝ) ^ (ι.e x : ℕ) = c at h5 ⊢
  have h10 : |(a + c * b) / √2 - (a' + c * b') / √2| ≤ |a' - a| + |b' - b| := by
    rw [show (a + c * b) / √2 - (a' + c * b') / √2 = -((a' - a) + c * (b' - b)) / √2 by ring, abs_div, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < √2)]
    calc |(a' - a) + c * (b' - b)| / √2 ≤ |(a' - a) + c * (b' - b)| := div_le_self (abs_nonneg _) h7
      _ ≤ |a' - a| + |c| * |b' - b| := (abs_add_le _ _).trans (by rw [abs_mul])
      _ = _ := by rw [h5, one_mul]
  calc _ ≤ √(2 ^ (ι.m + 1)) * (η / √(2 ^ (ι.m + 1)) + η / √(2 ^ (ι.m + 1))) := by gcongr; linarith
    _ = 2 * η := by field_simp; ring

lemma abs_Ln_le (α β : ℝ) (N k j : ℕ) : |Ln α β N k j| ≤ √(2 / N) := by
  rw [Ln, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one _)

lemma gap_cast (ι : Idx) (x : ι.X) : (ι.gap x : ℝ) = (ι.k x).size + (ι.i x).size - (ι.m + 1) := by
  rw [gap]; push_cast; ring

/-- The bound on the rest with the correction of the row `k = 0` -/
lemma exists_entryR_bound (hα : -1 < α) (hβ : -1 < β) : ∃ γ > 0, γ ≤ 1 / 2 ∧ ∃ C > 0, ∀ ι : Idx, 1 ≤ ι.m → ∀ x,
    √(2 ^ (ι.m + 1)) * |entryR α β ι x| ≤ C * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))) := by
  obtain ⟨γ, hγ, C, hC, h⟩ := exists_entry_bound hα hβ
  refine ⟨min γ (1 / 2), lt_min hγ (by norm_num), min_le_right _ _, C + 2, by linarith, fun ι hm x => ?_⟩
  set q := ι.gap x
  set X := (2 : ℝ) ^ (-((q : ℝ) / 2)) * (2 : ℝ) ^ (-(min γ (1 / 2) * |(q : ℝ)|)) with hXdef
  have hX : 0 < X := by positivity
  have h0 : (0 : ℝ) < √(2 ^ (ι.m + 1)) := by positivity
  have h1 : √(2 ^ (ι.m + 1)) * |ι.entry α β x| ≤ C * X :=
    (h ι hm x).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two
      (by nlinarith [min_le_left γ (1 / 2), abs_nonneg (q : ℝ)])) (by positivity)) hC.le)
  have h2 : √(2 ^ (ι.m + 1)) * |if ι.k x = 0 then (1 - 1 / √2) * (if ι.e x = 1 then Ln β α (2 ^ (ι.m + 1)) 0 (ι.i x)
      else Ln α β (2 ^ (ι.m + 1)) 0 (ι.i x)) else 0| ≤ 2 * X := by
    by_cases hk : ι.k x = 0
    · rw [ite_eq_left hk]
      have h3 : |(if ι.e x = 1 then Ln β α (2 ^ (ι.m + 1)) 0 (ι.i x) else Ln α β (2 ^ (ι.m + 1)) 0 (ι.i x))| ≤ √(2 / (2 ^ (ι.m + 1) : ℕ)) := by
        split_ifs; exacts [abs_Ln_le _ _ _ _ _, abs_Ln_le _ _ _ _ _]
      have h4 : √(2 ^ (ι.m + 1)) * √(2 / (2 ^ (ι.m + 1) : ℕ)) = √2 := by
        rw [← Real.sqrt_mul (by positivity)]; push_cast; congr 1; field_simp
      have h5 : (1 : ℝ) ≤ X := by
        have h6 : (q : ℝ) ≤ -1 := by
          have := Nat.size_le.2 (ι.i_lt x)
          rw [gap_cast, hk, Nat.size_zero]; push_cast
          have : ((ι.i x).size : ℝ) ≤ ι.m := by exact_mod_cast this
          linarith
        rw [hXdef, ← Real.rpow_add two_pos, abs_of_neg (by linarith)]
        exact Real.one_le_rpow one_le_two (by nlinarith [min_le_right γ (1 / 2)])
      have h7 : (0 : ℝ) ≤ 1 - 1 / √2 := by
        rw [sub_nonneg, div_le_one (by positivity)]; exact Real.one_le_sqrt.2 one_le_two
      have h8 : 1 - 1 / √2 ≤ (1 : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / √2 by positivity]
      have h9 : √2 ≤ (2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
      rw [abs_mul, abs_of_nonneg h7]
      calc √(2 ^ (ι.m + 1)) * ((1 - 1 / √2) * |_|) ≤ √(2 ^ (ι.m + 1)) * (1 * √(2 / (2 ^ (ι.m + 1) : ℕ))) := by gcongr
        _ = √2 := by rw [one_mul, h4]
        _ ≤ 2 * X := by nlinarith
    · rw [ite_eq_right hk, abs_zero, mul_zero]; positivity
  calc _ ≤ √(2 ^ (ι.m + 1)) * |ι.entry α β x| + √(2 ^ (ι.m + 1)) * |if ι.k x = 0 then (1 - 1 / √2) *
        (if ι.e x = 1 then Ln β α (2 ^ (ι.m + 1)) 0 (ι.i x) else Ln α β (2 ^ (ι.m + 1)) 0 (ι.i x)) else 0| := by
        rw [← mul_add, entryR]; gcongr; exact abs_add_le _ _
    _ ≤ C * X + 2 * X := add_le_add h1 h2
    _ = (C + 2) * X := by ring

lemma win_iff_abs_gap (ι : Idx) (x : ι.X) (Cw : ℕ) : Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size ↔ |(ι.gap x : ℝ)| ≤ Cw := by
  rw [gap_cast, abs_le, Win]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : ((ι.m + 1 : ℕ) : ℝ) ≤ ((ι.k x).size + (ι.i x).size + Cw : ℕ) := by exact_mod_cast h1
    have h2' : (((ι.k x).size + (ι.i x).size : ℕ) : ℝ) ≤ ((ι.m + 1 + Cw : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    constructor
    · have : ((ι.m + 1 : ℕ) : ℝ) ≤ ((ι.k x).size + (ι.i x).size + Cw : ℕ) := by push_cast; linarith
      exact_mod_cast this
    · have : (((ι.k x).size + (ι.i x).size : ℕ) : ℝ) ≤ ((ι.m + 1 + Cw : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this

lemma not_win (ι : Idx) (x : ι.X) (Cw : ℕ) (h : ¬Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size) : (Cw + 1 : ℝ) ≤ |(ι.gap x : ℝ)| := by
  rw [Win, not_and_or, not_le, not_le] at h
  rw [gap_cast]
  rcases h with h | h
  · have : (((ι.k x).size + (ι.i x).size + Cw + 1 : ℕ) : ℝ) ≤ ((ι.m + 1 : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [abs_of_neg (by linarith)]; linarith
  · have : ((ι.m + 1 + Cw + 1 : ℕ) : ℝ) ≤ (((ι.k x).size + (ι.i x).size : ℕ) : ℝ) := by exact_mod_cast h
    push_cast at this
    rw [abs_of_pos (by linarith)]; linarith

lemma table_le {γ : ℝ} (hγ : 0 < γ) (q : ℤ) :
    √2 * 2 ^ ((q : ℝ) / 2) / wq γ q ≤ √2 / ((1 - 2 ^ (-γ)) ^ 2 / 2) * (2 : ℝ) ^ ((1 / 2 + γ) * |(q : ℝ)|) := by
  have h0 : (0 : ℝ) < (1 - 2 ^ (-γ)) ^ 2 / 2 := by
    have : (2 : ℝ) ^ (-γ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : (0 : ℝ) < 1 - 2 ^ (-γ) := by linarith
    positivity
  have h4 : (2 : ℝ) ^ ((q : ℝ) / 2) ≤ 2 ^ (|(q : ℝ)| / 2) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [le_abs_self (q : ℝ)])
  have h3 := wq_pos hγ q
  calc √2 * 2 ^ ((q : ℝ) / 2) / wq γ q ≤ √2 * 2 ^ (|(q : ℝ)| / 2) / ((1 - 2 ^ (-γ)) ^ 2 / 2 * 2 ^ (-(γ * |(q : ℝ)|))) := by gcongr; exact le_wq γ q
    _ = _ := by
      rw [Real.rpow_neg two_pos.le (γ * _), add_mul, Real.rpow_add two_pos, show 1 / 2 * |(q : ℝ)| = |(q : ℝ)| / 2 by ring]
      field_simp

/-- **The digits can give the number.** -/
lemma abs_value6_le {γ γ' : ℝ} (hγ' : 0 < γ') (hγγ' : γ' ≤ γ) {cE CR η : ℝ} {Cc Cw : ℕ} (ι : Idx) (x : ι.X)
    (hR : √(2 ^ (ι.m + 1)) * |entryR α β ι x| ≤ CR * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))))
    (hE : Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size → √(2 ^ (ι.m + 1)) * |entryE α β Cc Cw ι x| ≤ 2 * η)
    (h1 : |cE| * (2 * η) * (√2 / ((1 - 2 ^ (-γ')) ^ 2 / 2) * 2 ^ ((1 / 2 + γ') * Cw)) ≤ 1 / 2)
    (h2 : |cE| * CR * (√2 / ((1 - 2 ^ (-γ')) ^ 2 / 2)) * 2 ^ (-((γ - γ') * (Cw + 1))) ≤ 1 / 2) :
    |value6 α β cE Cc Cw γ' ι x| ≤ 1 / 2 := by
  set q := ι.gap x
  have h0 : (0 : ℝ) < (1 - 2 ^ (-γ')) ^ 2 / 2 := by
    have : (2 : ℝ) ^ (-γ') < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    have : (0 : ℝ) < 1 - 2 ^ (-γ') := by linarith
    positivity
  have hw := wq_pos hγ' q
  have hN : (0 : ℝ) < √(2 ^ (ι.m + 1)) := by positivity
  have ht : 0 < √2 * 2 ^ ((q : ℝ) / 2) / wq γ' q := by positivity
  rw [value6, valueOf, abs_mul, abs_mul, abs_mul, abs_of_pos hN, abs_of_pos ht]
  by_cases hW : Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size
  · have hq : |(q : ℝ)| ≤ Cw := (win_iff_abs_gap ι x Cw).1 hW
    have h3 : √2 * 2 ^ ((q : ℝ) / 2) / wq γ' q ≤ √2 / ((1 - 2 ^ (-γ')) ^ 2 / 2) * 2 ^ ((1 / 2 + γ') * Cw) :=
      (table_le hγ' q).trans (by gcongr; linarith)
    have hη : 0 ≤ 2 * η := (mul_nonneg hN.le (abs_nonneg _)).trans (hE hW)
    calc _ = |cE| * (√(2 ^ (ι.m + 1)) * |entryE α β Cc Cw ι x|) * (√2 * 2 ^ ((q : ℝ) / 2) / wq γ' q) := by ring
      _ ≤ |cE| * (2 * η) * (√2 / ((1 - 2 ^ (-γ')) ^ 2 / 2) * 2 ^ ((1 / 2 + γ') * Cw)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hE hW) (abs_nonneg _)) h3 ht.le (mul_nonneg (abs_nonneg _) hη)
      _ ≤ 1 / 2 := h1
  · have hE' : entryE α β Cc Cw ι x = entryR α β ι x := by
      rw [entryE, show winD Cw ι x = 0 from ite_eq_right hW]; simp
    have hq := not_win ι x Cw hW
    have hp : (0 : ℝ) < (2 : ℝ) ^ (-((q : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(q : ℝ)|)) := by positivity
    have hCR : 0 ≤ CR := nonneg_of_mul_nonneg_left ((mul_nonneg hN.le (abs_nonneg _)).trans hR) hp
    have h5 : (2 : ℝ) ^ (-((q : ℝ) / 2)) * 2 ^ ((q : ℝ) / 2) = 1 := by rw [← Real.rpow_add two_pos]; simp
    have h6 : (2 : ℝ) ^ (-(γ * |(q : ℝ)|)) / ((1 - 2 ^ (-γ')) ^ 2 / 2 * 2 ^ (-(γ' * |(q : ℝ)|))) =
        2 ^ (-((γ - γ') * |(q : ℝ)|)) / ((1 - 2 ^ (-γ')) ^ 2 / 2) := by
      rw [div_mul_eq_div_div_swap, ← Real.rpow_sub two_pos]; ring_nf
    calc _ = |cE| * (√(2 ^ (ι.m + 1)) * |entryR α β ι x|) * (√2 * 2 ^ ((q : ℝ) / 2) / wq γ' q) := by rw [hE']; ring
      _ ≤ |cE| * (CR * ((2 : ℝ) ^ (-((q : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(q : ℝ)|)))) * (√2 * 2 ^ ((q : ℝ) / 2) / wq γ' q) := by gcongr
      _ = |cE| * CR * √2 * ((2 : ℝ) ^ (-(γ * |(q : ℝ)|)) / wq γ' q) * ((2 : ℝ) ^ (-((q : ℝ) / 2)) * 2 ^ ((q : ℝ) / 2)) := by ring
      _ ≤ |cE| * CR * √2 * ((2 : ℝ) ^ (-(γ * |(q : ℝ)|)) / ((1 - 2 ^ (-γ')) ^ 2 / 2 * 2 ^ (-(γ' * |(q : ℝ)|)))) := by
        rw [h5, mul_one]; gcongr; exact le_wq γ' q
      _ = |cE| * CR * (√2 / ((1 - 2 ^ (-γ')) ^ 2 / 2)) * 2 ^ (-((γ - γ') * |(q : ℝ)|)) := by rw [h6]; ring
      _ ≤ |cE| * CR * (√2 / ((1 - 2 ^ (-γ')) ^ 2 / 2)) * 2 ^ (-((γ - γ') * (Cw + 1))) := by
        gcongr; linarith
      _ ≤ 1 / 2 := h2

/-- The window of the classes lies inside the window of the digits. -/
lemma near_of_win {Cw Cn : ℕ} (hC : Cw + 2 ≤ Cn) (ι : Idx) (x : ι.X) (h : Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size) :
    ι.near Cn x := by
  obtain ⟨h1, h2⟩ := h
  have e1 := Nat.div_le_div_right (c := ι.p) h1
  have e2 := Nat.add_div_le_div_add_div_add_one ((ι.k x).size + (ι.i x).size) Cw ι.p
  have e3 := Nat.add_div_le_div_add_div_add_one (ι.k x).size (ι.i x).size ι.p
  have e4 := Nat.div_le_self Cw ι.p
  have e5 := Nat.div_add_div_le_add_div (x := (ι.k x).size) (y := (ι.i x).size) (z := ι.p)
  have e6 := Nat.div_le_div_right (c := ι.p) h2
  have e7 := Nat.add_div_le_div_add_div_add_one (ι.m + 1) Cw ι.p
  exact ⟨by omega, by omega⟩

/-- **The error of the branch of the ends** in Theorem 6 -/
lemma endsE_error {γ γ' : ℝ} (hγ' : 0 < γ') (hγγ' : γ' ≤ γ) {Cn Cw Cc : ℕ} (hCn : 2 ≤ γ' * (Cn - 1)) (hCw : Cw + 2 ≤ Cn)
    {cE CR : ℝ} (hCR : 0 ≤ CR) (ι : Idx) {ζ : ι.X → ℤ} (x : ι.X)
    (hR : √(2 ^ (ι.m + 1)) * |entryR α β ι x| ≤ CR * ((2 : ℝ) ^ (-((ι.gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |(ι.gap x : ℝ)|))))
    (hζ : ι.near Cn x → |(ζ x + 1) / 2 ^ (3 * ι.p) - value6 α β cE Cc Cw γ' ι x| ≤ 2 / 2 ^ ι.p) :
    |((ι.nearDigit Cn x).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * ι.p)) * (wq γ' (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size *
      (1 / √2) ^ (ι.i x).size)) - cE * entryE α β Cc Cw ι x| ≤
      (2 + |cE| * CR) / 2 ^ ι.p * ((1 / √2) ^ (ι.k x).size * (1 / √2) ^ (ι.i x).size * (2 ^ (-(γ' / 2))) ^ (ι.gap x).natAbs) := by
  refine ends_error_of hγ' hCn (by positivity) ι x _ (fun hn => ?_) hζ
  have hW : ¬Win (ι.m + 1) Cw (ι.k x).size (ι.i x).size := fun hW => hn (near_of_win hCw ι x hW)
  have hE : entryE α β Cc Cw ι x = entryR α β ι x := by
    rw [entryE, show winD Cw ι x = 0 from ite_eq_right hW]; simp
  rw [hE, abs_mul, mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left (hR.trans ?_) (abs_nonneg _)
  gcongr
  exact one_le_two

end Idx

open scoped Matrix.Norms.L2Operator

variable {m p : ℕ}

lemma label_unf_lt (j : Bits (Fin (m + 1))) : label (unf j) < 2 ^ (m + 1) / 2 := by
  rw [pow_succ, Nat.mul_div_cancel _ two_pos]; exact label_lt _

/-- The label of the register of the degrees in terms of its fold -/
lemma fin_lab (j : Bits (Fin (m + 1))) : finFunctionFinEquiv j = lab (2 ^ (m + 1)) (j (Fin.last m)) ⟨label (unf j), label_unf_lt j⟩ := by
  have h1 := congrArg (fun j => (label j : ℝ)) (fold_unf j)
  have h2 := label_unf_lt j
  rw [pow_succ, Nat.mul_div_cancel _ two_pos] at h2
  ext
  change label j = _
  obtain h | h : j (Fin.last m) = 0 ∨ j (Fin.last m) = 1 := by omega
  all_goals rw [h, label_fold] at h1; rw [h]
  · simp only [sg, zero_ne_one, ite_false, one_mul] at h1
    have h3 : (label j : ℝ) = label (unf j) := by linarith
    simp only [lab, ite_true]
    exact_mod_cast h3
  · simp only [sg, ite_true] at h1
    have h3 : (label j : ℝ) + label (unf j) + 1 = 2 ^ (m + 1) := by rw [pow_succ]; linarith
    have h4 : label j + label (unf j) + 1 = 2 ^ (m + 1) := by exact_mod_cast h3
    simp only [lab, one_ne_zero, ite_false]
    omega

/-- The entries of the remainder in terms of the labels in the registers -/
lemma onLabels_R (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (k j : Bits (Fin (m + 1))) :
    onLabels (R α β (2 ^ (m + 1))) k j = (Idx.entryR α β (wireIdx m p hp) (Sum.elim (snoc k) (una j)) : ℂ) := by
  simp only [onLabels, Matrix.map_apply, submatrix_apply]
  congr 1
  rw [Idx.entryR_eq hα hβ (wireIdx m p hp) (Sum.elim (snoc k) (una j)), fin_lab j]
  congr 1
  · exact Fin.ext (wireIdx_k hp k j).symm
  · rw [wireIdx_e]
    exact congrArg _ (Fin.ext (wireIdx_i hp k j).symm)

/-- The entries of the remainder at the smallest labels of the classes -/
lemma entryR_mask_wire (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) (C : ℕ) (k j : Bits (Fin (m + 1))) :
    Idx.entryR α β (Idx.mask C (wireIdx m p hp)) (Sum.elim (snoc k) (una j)) =
      R α β (2 ^ (m + 1)) (cK C (finFunctionFinEquiv k)) (lab (2 ^ (m + 1)) (j (Fin.last m)) (cI C ⟨label (unf j), label_unf_lt j⟩)) := by
  rw [Idx.entryR_mask_eq hα hβ C (wireIdx m p hp) (Sum.elim (snoc k) (una j))]
  congr 1
  · exact congrArg _ (Fin.ext (wireIdx_k hp k j))
  · rw [wireIdx_e]
    exact congrArg _ (congrArg _ (Fin.ext (wireIdx_i hp k j)))

/-- **The error of the branch of the ends in operator norm** -/
lemma norm_endsE_le {γ γ' : ℝ} (hγ' : 0 < γ') (hγγ' : γ' ≤ γ) {Cn Cw Cc : ℕ} (hCn : 2 ≤ γ' * (Cn - 1)) (hCw : Cw + 2 ≤ Cn)
    {cE CR : ℝ} (hCR : 0 ≤ CR) (hp : 1 ≤ p) {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ}
    (hR : ∀ x, √(2 ^ (m + 1)) * |Idx.entryR α β (wireIdx m p hp) x| ≤
      CR * ((2 : ℝ) ^ (-(((wireIdx m p hp).gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |((wireIdx m p hp).gap x : ℝ)|))))
    (hζ : ∀ x, (wireIdx m p hp).near Cn x → |(ζ x + 1) / 2 ^ (3 * p) - Idx.value6 α β cE Cc Cw γ' (wireIdx m p hp) x| ≤ 2 / 2 ^ p) :
    ‖(of fun k j => ((let ι := wireIdx m p hp; let x := Sum.elim (snoc k) (una j);
      ((ι.nearDigit Cn x).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * p)) * (wq γ' (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size *
        (1 / √2) ^ (ι.i x).size)) - cE * Idx.entryE α β Cc Cw ι x : ℝ) : ℂ) : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ)‖ ≤
      2 * ((2 + |cE| * CR) / 2 ^ p) * ∑' q : ℤ, ((2 : ℝ) ^ (-(γ' / 2))) ^ q.natAbs := by
  refine norm_sizes_le (by positivity) (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)) (by positivity) _ fun k j => ?_
  have h := Idx.endsE_error hγ' hγγ' hCn hCw hCR (wireIdx m p hp) (Sum.elim (snoc k) (una j)) (hR _) (hζ _)
  unfold Idx.gap at h
  rw [wireIdx_k, wireIdx_i] at h
  simp only [of_apply]
  rw [Complex.norm_real, Real.norm_eq_abs]
  unfold Idx.gap
  rw [wireIdx_k, wireIdx_i]
  exact h

end Bounds

end Jacobi
