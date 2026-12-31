import Jacobi.Approx
import Jacobi.Reflect

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### The circuit with exact Fourier transforms -/

variable {α β : ℝ}

lemma onLabels_unitary (hα : -1 < α) (hβ : -1 < β) (n : ℕ) : (onLabels (V α β (2 ^ n)))ᴴ * onLabels (V α β (2 ^ n)) = 1 := by
  have h := mul_eq_one_comm.1 (V_mul_transpose hα hβ (N := 2 ^ n))
  have h1 : (onLabels (V α β (2 ^ n)))ᴴ = onLabels (V α β (2 ^ n))ᵀ := by
    ext x y; simp only [onLabels, conjTranspose_apply, map_apply, submatrix_apply, transpose_apply]; exact Complex.conj_ofReal _
  rw [h1]
  refine (Matrix.map_mul (f := Complex.ofRealHom)).symm.trans ?_
  rw [submatrix_mul_equiv, h, submatrix_one_equiv]
  exact Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

variable (α β) in
/-- Circuits for `V` with `M` exact Fourier transforms on the sizes `2^(m+1)` in `𝒩`, whose error falls exponentially with the
parameter `p` -/
def ExactOn (𝒩 : Set ℕ) (M K : ℕ) : Prop :=
  ∀ m p : ℕ, 1 ≤ m → 1 ≤ p → 2 ^ (m + 1) ∈ 𝒩 →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : Fin (m + 1) ↪ κ) (U : Matrix (Bits κ) (Bits κ) ℂ), Fintype.card κ ≤ K * (m + p ^ 2) ∧
      Exact (m + 2) U M ((K * (m + p ^ 3) : ℕ) : ℝ) (K * (m + p ^ 2)) ∧ ‖block e e U - onLabels (V α β (2 ^ (m + 1)))‖ ≤ K / 2 ^ p

/-- There are circuits for `V` with a fixed number of exact Fourier transforms, whose error falls exponentially with the parameter `p`. -/
theorem exists_exact (hα : -1 < α) (hβ : -1 < β) : ∃ M K : ℕ, ExactOn α β Set.univ M K := by
  obtain ⟨s₀, hs₀, h⟩ := exists_step hα hβ
  set r : ℕ := ⌈Real.pi / s₀⌉₊
  set φ : ℝ := Real.pi / 2 / (4 * r + 1)
  have hφ : 0 < φ := by positivity
  have hφ' : (4 * r + 1) * φ = Real.pi / 2 := by simp only [φ]; field_simp
  have h1 : Real.sin φ ≤ s₀ := by
    refine (Real.sin_le hφ.le).trans ?_
    have := (div_le_iff₀' hs₀).1 (Nat.le_ceil (Real.pi / s₀))
    rw [div_le_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  have h2 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by nlinarith [Real.pi_pos, (Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  obtain ⟨K, hK⟩ := h _ h2 h1
  refine ⟨2 * (2 * r) + 1, 13 ^ (2 * r) * (100 * (r + 1) * (K + 1)), fun m p hm hp _ => ?_⟩
  obtain ⟨κ, _, _, e, W, h3, h4, h5⟩ := hK m p hm hp
  refine ⟨κ, inferInstance, inferInstance, e, amplify W (1 - (2 : ℂ) • (basis (load e) * (basis (load e))ᴴ)) (2 * r), ?_, ?_, ?_⟩
  · refine h3.trans (Nat.mul_le_mul_right _ ?_)
    calc K ≤ 1 * (100 * (r + 1) * (K + 1)) := by nlinarith
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by norm_num))
  · have h6 : 1 ≤ m + p ^ 2 := by omega
    have h7 : m + p ^ 2 ≤ m + p ^ 3 := Nat.add_le_add_left (Nat.pow_le_pow_right hp (by omega)) m
    have h8 : 1 ≤ 13 ^ (2 * r) := Nat.one_le_pow _ _ (by norm_num)
    have h9 := ((h4.mono le_rfl (by nlinarith : _ ≤ 2 * (K * (m + p ^ 2)) + 2)).amplify ((exact_reflection e).mono le_rfl (by omega)) (2 * r))
    refine h9.mono ?_ ?_
    · have h10 : 24 * Fintype.card κ + 5 ≤ (24 * K + 5) * (m + p ^ 3) := by nlinarith
      norm_cast
      calc _ ≤ (2 * (2 * r) + 1) * (K * (m + p ^ 3)) + 2 * (2 * r) * ((24 * K + 5) * (m + p ^ 3)) := Nat.add_le_add_left (Nat.mul_le_mul_left _ h10) _
        _ = ((4 * r + 1) * K + 4 * r * (24 * K + 5)) * (m + p ^ 3) := by ring
        _ ≤ 1 * (100 * (r + 1) * (K + 1)) * (m + p ^ 3) := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
    · calc _ ≤ (2 * K + 2) * (m + p ^ 2) := by nlinarith
        _ ≤ 1 * (100 * (r + 1) * (K + 1)) * (m + p ^ 2) := Nat.mul_le_mul_right _ (by nlinarith)
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h8)
  · rw [← block_eq]
    refine (norm_amplify_sub_le (onLabels_unitary hα hβ _) h4.unitary (isometry_basis e) hφ' (η := K / 2 ^ p) (by rwa [block_eq])).trans ?_
    rw [← mul_div_assoc]
    gcongr
    push_cast
    gcongr
    nlinarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r), (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]

/-! ### The data in the first register -/

/-- The first register, if the ancillas are in the second and in the third register -/
abbrev dataReg (ν ω κ : Type*) : ν ↪ (ν ⊕ ω) ⊕ κ := (Function.Embedding.inl : ν ↪ ν ⊕ ω).trans .inl

section

variable {ν ω κ : Type*} [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω] [Fintype κ] [DecidableEq κ] {m M w : ℕ} {g : ℝ}

omit [Fintype ν] [DecidableEq ν] [Fintype ω] [DecidableEq ω] in
lemma load_inl (x : Bits ν) : load (.inl : ν ↪ ν ⊕ ω) x = Sum.elim x 0 := by
  funext q
  rcases q with q | q
  · exact Sum.inl_injective.extend_apply _ _ q
  · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => Sum.inl_ne_inr ha

/-- We can move the data to the first register. -/
lemma Exact.toFirst {U : Matrix (Bits κ) (Bits κ) ℂ} (h : Exact m U M g w) (e : ν ↪ κ) :
    ∃ c : List (Op m (ν ⊕ Fin (Fintype.card κ + w))), fourierCount c = M ∧ furtherGates c ≤ g ∧ block .inl .inl (runExact c) = block e e U := by
  classical
  obtain ⟨c, h1, h2, h3⟩ := h
  let i : ν ↪ κ ⊕ Fin w := e.trans .inl
  let E : κ ⊕ Fin w ≃ Fin (Fintype.card κ + w) := Fintype.equivFinOfCardEq (by simp)
  let σ : κ ⊕ Fin w ↪ ν ⊕ Fin (Fintype.card κ + w) := ⟨fun q => if h : ∃ t, i t = q then .inl h.choose else .inr (E q), fun q q' h => by
    by_cases h4 : ∃ t, i t = q <;> by_cases h5 : ∃ t, i t = q' <;> simp only [h4, h5, dite_true, dite_false] at h
    · rw [← h4.choose_spec, ← h5.choose_spec, Sum.inl_injective h]
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · exact E.injective (Sum.inr_injective h)⟩
  have hσ (x : Bits ν) : Sum.elim x 0 ∘ σ = Sum.elim (load e x) 0 := by
    funext q
    by_cases h4 : ∃ t, i t = q
    · obtain ⟨t, rfl⟩ := h4
      have h5 : ∃ t', i t' = i t := ⟨t, rfl⟩
      have h6 : σ (i t) = .inl t := (dite_eq_left h5).trans (congrArg Sum.inl (i.injective h5.choose_spec))
      rw [Function.comp_apply, h6]
      exact (e.injective.extend_apply _ _ t).symm
    · have h6 : σ q = .inr (E q) := dite_eq_right h4
      rw [Function.comp_apply, h6]
      rcases q with q | q
      · have h7 : load e x q = 0 := Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => h4 ⟨t, congrArg Sum.inl ht⟩
        exact h7.symm
      · rfl
  refine ⟨c.map (Op.map σ), by rw [fourierCount_map, h1], by rwa [furtherGates_map], Matrix.ext fun x y => ?_⟩
  rw [block, submatrix_apply, load_inl, load_inl, runExact_map, onQubits, of_apply, ite_eq_left, hσ, hσ]
  · refine (mul_pad (runExact c) _ (load e y)).symm.trans ?_
    rw [h3, pad_mul]
    exact ite_eq_left fun _ => rfl
  · rintro (q | q) hq
    · exact absurd ((dite_eq_left ⟨q, rfl⟩).trans (congrArg Sum.inl (i.injective (⟨q, rfl⟩ : ∃ t, i t = i q).choose_spec))) (hq (i q))
    · rfl

/-- The error of a circuit in which `G` implements the Fourier transforms -/
lemma implements_runWith {n : ℕ} {G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ} {ε ε₀ : ℝ} (hG : IsFourier G ε) (c : List (Op m (Fin n ⊕ ω)))
    {A : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ} (h : ‖block .inl .inl (runExact c) - onLabels A‖ ≤ ε₀) :
    Implements (dataReg (Fin n) ω κ) (dataReg (Fin n) ω κ) (runWith G c) A (fourierCount c * ε + ε₀) := by
  have h1 (x : Bits (Fin n)) : load (dataReg (Fin n) ω κ) x = Sum.elim (load .inl x) 0 := by
    funext q
    rcases q with (q | q) | q
    · exact ((dataReg (Fin n) ω κ).injective.extend_apply _ _ q).trans (by rw [load_inl]; rfl)
    · exact (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => Sum.inl_ne_inr (Sum.inl_injective ha)).trans (by rw [load_inl]; rfl)
    · exact Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => Sum.inl_ne_inr ha
  have h2 : block (dataReg (Fin n) ω κ) (dataReg (Fin n) ω κ) (runWith G c) - block .inl .inl (runExact c) =
      (runWith G c * pad (Fin n ⊕ ω) κ - pad (Fin n ⊕ ω) κ * runExact c).submatrix (load (dataReg (Fin n) ω κ)) (load .inl) := by
    refine Matrix.ext fun x y => ?_
    rw [Matrix.sub_apply, block, block, submatrix_apply, submatrix_apply, submatrix_apply, Matrix.sub_apply, mul_pad, pad_mul, h1, h1]
    congr 1
    exact (ite_eq_left fun _ => rfl).symm
  rw [Implements, ← sub_add_sub_cancel _ (block .inl .inl (runExact c)), h2]
  refine (norm_add_le _ _).trans (add_le_add ((norm_submatrix_le _ (load_injective _) (load_injective _)).trans (norm_runWith_sub_le hG c)) h)

end

/-- Circuits with an error `ε` from the exact circuits -/
theorem ExactOn.circuit {𝒩 : Set ℕ} {M K : ℕ} (h : ExactOn α β 𝒩 M K) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → 2 ^ n ∈ 𝒩 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧
      furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧ a ≤ C * (n + Real.logb 2 (1 / ε) ^ 2) ∧
        ‖block .inl .inl (runExact c) - onLabels (V α β (2 ^ n))‖ ≤ ε / 2 := by
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set b : ℝ := Real.logb 2 (2 * (K + 1))
  have hb : 0 ≤ b := Real.logb_nonneg one_lt_two (by linarith)
  set L : ℝ := b + 2
  have hL : L ^ 2 ≤ L ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hL1 : 1 ≤ L ^ 2 := one_le_pow₀ (by linarith)
  refine ⟨2 * (M + 1) + 2 * K * L ^ 3, by positivity, fun n hn hN ε hε hε' => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set l := Real.logb 2 (1 / ε)
  have hl : 2 ≤ l := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), le_div_iff₀ hε]; norm_num; linarith
  -- the number of digits
  set p : ℕ := ⌈l + b⌉₊
  have hp0 : l + b ≤ p := Nat.le_ceil _
  have hp : (p : ℝ) ≤ L * l := by
    have := (Nat.ceil_lt_add_one (by linarith : 0 ≤ l + b)).le
    simp only [p, L]; nlinarith
  have hp' : (K : ℝ) / 2 ^ p ≤ ε / 2 := by
    have h1 : (2 * (K + 1)) / ε ≤ 2 ^ p := by
      rw [← Real.rpow_natCast, ← Real.logb_le_iff_le_rpow one_lt_two (by positivity), div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
      linarith
    rw [div_le_iff₀ hε] at h1
    rw [div_le_iff₀ (by positivity)]; linarith
  have hp1 : 1 ≤ p := by exact_mod_cast (by linarith : (1 : ℝ) ≤ p)
  have hp2 : (p : ℝ) ^ 2 ≤ L ^ 3 * l ^ 2 := (pow_le_pow_left₀ (Nat.cast_nonneg p) hp 2).trans (by rw [mul_pow]; gcongr)
  have hp3 : (p : ℝ) ^ 3 ≤ L ^ 3 * l ^ 3 := (pow_le_pow_left₀ (Nat.cast_nonneg p) hp 3).trans (by rw [mul_pow])
  have hm : (m : ℝ) ≤ L ^ 3 * (m + 1) := by nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  obtain ⟨κ₀, _, _, e, U, h1, h2, h3⟩ := h m p (by omega) hp1 hN
  obtain ⟨c, h4, h5, h6⟩ := h2.toFirst e
  refine ⟨_, c, h4, h5.trans ?_, ?_, h6 ▸ h3.trans hp'⟩
  · push_cast
    calc (K : ℝ) * (m + p ^ 3) ≤ K * (L ^ 3 * (m + 1) + L ^ 3 * l ^ 3) := by gcongr
      _ ≤ _ := by nlinarith [(by positivity : 0 ≤ (2 * (M + 1) + K * L ^ 3) * (m + 1 + l ^ 3))]
  · have h7 : ((Fintype.card κ₀ + K * (m + p ^ 2) : ℕ) : ℝ) ≤ (2 * (K * (m + p ^ 2)) : ℕ) := by exact_mod_cast (by omega)
    refine h7.trans ?_
    push_cast
    calc 2 * ((K : ℝ) * (m + p ^ 2)) ≤ 2 * (K * (L ^ 3 * (m + 1) + L ^ 3 * l ^ 2)) := by gcongr
      _ ≤ _ := by nlinarith [(by positivity : 0 ≤ (2 * (M + 1) : ℝ) * (m + 1 + l ^ 2))]

/-- Circuits with an error `ε` from the exact circuits, in which Fourier transforms with an error `ε / C` are enough -/
theorem ExactOn.implements {𝒩 : Set ℕ} {M K : ℕ} (h : ExactOn α β 𝒩 M K) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → 2 ^ n ∈ 𝒩 →
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 → ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧
      furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧ a ≤ C * (n + Real.logb 2 (1 / ε) ^ 2) ∧
        ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix (Bits (Fin (n + 1) ⊕ κ)) (Bits (Fin (n + 1) ⊕ κ)) ℂ),
          IsFourier G (ε / C) → Implements (dataReg (Fin n) (Fin a) κ) (dataReg (Fin n) (Fin a) κ) (runWith G c) (V α β (2 ^ n)) ε := by
  obtain ⟨C, hC, h⟩ := h.circuit
  refine ⟨C + 2 * M, by positivity, fun n hn hN ε hε hε' => ?_⟩
  obtain ⟨a, c, h1, h2, h3, h4⟩ := h n hn hN ε hε hε'
  have hl : 0 ≤ Real.logb 2 (1 / ε) := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε]; linarith)
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine ⟨a, c, h1, h2.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (Nat.cast_nonneg n) (pow_nonneg hl 3))),
    h3.trans (mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (Nat.cast_nonneg n) (pow_nonneg hl 2))),
    fun κ _ _ G hG => (implements_runWith hG c h4).trans ?_⟩
  have h5 : (M : ℝ) * (ε / (C + 2 * M)) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; nlinarith
  rw [h1]; linarith

/-- The circuit of Theorem 1 with exact Fourier transforms -/
theorem exists_circuit (hα : -1 < α) (hβ : -1 < β) : ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧ furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧
      a ≤ C * (n + Real.logb 2 (1 / ε) ^ 2) ∧ ‖block .inl .inl (runExact c) - onLabels (V α β (2 ^ n))‖ ≤ ε / 2 := by
  obtain ⟨M, K, h⟩ := exists_exact hα hβ
  obtain ⟨C, hC, h⟩ := h.circuit
  exact ⟨M, C, hC, fun n hn => h n hn trivial⟩

/-- **Theorem 1 (Jacobi transforms from a constant number of Fourier transforms).** For all real `α, β > -1`, there are constants `M` and `C`
such that the following holds for every `N = 2^n ≥ 4` and `0 < ε ≤ 1/4`. A circuit with error `ε` for the Jacobi transform consists of `M` Fourier
transforms on `n + 1` qubits or their inverses, and at most `C (n + log³(1/ε))` further gates. It is enough to implement each Fourier transform with
an error of `ε / C`. Besides the ancillas of the Fourier transforms, `C (n + log²(1/ε))` ancillas are enough. -/
theorem jacobi_transform (hα : -1 < α) (hβ : -1 < β) : ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (a : ℕ) (c : List (Op (n + 1) (Fin n ⊕ Fin a))), fourierCount c = M ∧ furtherGates c ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) ∧
      a ≤ C * (n + Real.logb 2 (1 / ε) ^ 2) ∧ ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (G : Matrix (Bits (Fin (n + 1) ⊕ κ)) (Bits (Fin (n + 1) ⊕ κ)) ℂ),
        IsFourier G (ε / C) → Implements (dataReg (Fin n) (Fin a) κ) (dataReg (Fin n) (Fin a) κ) (runWith G c) (V α β (2 ^ n)) ε := by
  obtain ⟨M, K, h⟩ := exists_exact hα hβ
  obtain ⟨C, hC, h⟩ := h.implements
  exact ⟨M, C, hC, fun n hn => h n hn trivial⟩

end Jacobi
