import Jacobi.Circuits

open Finset

noncomputable section

namespace Jacobi

variable {α β : ℝ}

/-! ### The smallest normalization -/

/-- The label `j = (e, i)`: `j = i` for `e = 0` and `j = N - 1 - i` for `e = 1` -/
def lab (N : ℕ) (e : Fin 2) (i : Fin (N / 2)) : Fin N :=
  if e = 0 then ⟨i, i.2.trans_le (Nat.div_le_self N 2)⟩ else ⟨N - 1 - i, by have := i.2; omega⟩

/-- `R'_{k,σi} = [R_{k,i} + (-1)^σ R_{k,N-1-i}] / √2` (eq:Rprime) -/
def Rp (α β : ℝ) (N : ℕ) (k : Fin N) (σ : Fin 2) (i : Fin (N / 2)) : ℝ :=
  (R α β N k (lab N 0 i) + (-1) ^ (σ : ℕ) * R α β N k (lab N 1 i)) / √2

/-- The conditions in the definition of `Λ_N` (Appendix F) for a phase encoding `X, Y` (eq:phaseenc) whose index `c` runs
through `ι`: the vectors have finite norms, and the numbers `P, Q` satisfy the conditions of the lemma on one use
(eq:budget) with the normalization `Λ`. -/
def AdmissibleWith (ι : Type) (α β : ℝ) (N : ℕ) (Λ : ℝ) : Prop :=
  ∃ (X Y : Fin N → Fin 2 → ι → ℝ) (P : Fin N → Fin 2 → Fin (N / 2) → ℝ) (Q : Fin 2 → Fin (N / 2) → Fin N → ℝ),
    (∀ k s, Summable fun c => X k s c ^ 2) ∧ (∀ j s, Summable fun c => Y j s c ^ 2) ∧
    (∀ k j, ∑' c, X k 0 c * Y j 0 c = Real.cos (a α β N k * b α β N j) ∧ ∑' c, X k 1 c * Y j 1 c = -Real.sin (a α β N k * b α β N j)) ∧
    (∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp α β N k σ i| ≤ √(P k σ i * Q σ i k)) ∧
    (∀ k, ∑ s, ∑' c, X k s c ^ 2 + ∑ σ, ∑ i, P k σ i ≤ Λ) ∧
    (∀ σ e i, ∑ s, ∑' c, Y (lab N e i) s c ^ 2 + ∑ k, Q σ i k ≤ Λ)

/-- The numbers `Λ` in the definition of `Λ_N`, where the index `c` runs through a finite or countable set -/
def Admissible (α β : ℝ) (N : ℕ) (Λ : ℝ) : Prop := ∃ (ι : Type) (_ : Countable ι), AdmissibleWith ι α β N Λ

/-- `Λ_N(α, β)`, the smallest normalization for the size `N` -/
def LambdaN (α β : ℝ) (N : ℕ) : ℝ := sInf {Λ | Admissible α β N Λ}

/-- The same conditions with the indices `Fin d` and finite sums, as the proof uses them -/
def AdmissibleFin (α β : ℝ) (N : ℕ) (Λ : ℝ) : Prop :=
  ∃ (d : ℕ) (X Y : Fin N → Fin 2 → Fin d → ℝ) (P : Fin N → Fin 2 → Fin (N / 2) → ℝ) (Q : Fin 2 → Fin (N / 2) → Fin N → ℝ),
    (∀ k j, ∑ c, X k 0 c * Y j 0 c = Real.cos (a α β N k * b α β N j) ∧ ∑ c, X k 1 c * Y j 1 c = -Real.sin (a α β N k * b α β N j)) ∧
    (∀ k σ i, 0 ≤ P k σ i ∧ 0 ≤ Q σ i k ∧ |Rp α β N k σ i| ≤ √(P k σ i * Q σ i k)) ∧
    (∀ k, ∑ s, ∑ c, X k s c ^ 2 + ∑ σ, ∑ i, P k σ i ≤ Λ) ∧
    (∀ σ e i, ∑ s, ∑ c, Y (lab N e i) s c ^ 2 + ∑ k, Q σ i k ≤ Λ)

lemma AdmissibleFin.admissible {N : ℕ} {Λ : ℝ} (h : AdmissibleFin α β N Λ) : Admissible α β N Λ := by
  obtain ⟨d, X, Y, P, Q, h1, h2, h3, h4⟩ := h
  refine ⟨Fin d, inferInstance, X, Y, P, Q, fun _ _ => .of_finite, fun _ _ => .of_finite, ?_, h2, ?_, ?_⟩ <;>
    simpa only [tsum_fintype]

/-- The indices `ℕ` are enough: we extend the vectors by zero. -/
lemma AdmissibleWith.nat {ι : Type} [Countable ι] {N : ℕ} {Λ : ℝ} (h : AdmissibleWith ι α β N Λ) : AdmissibleWith ℕ α β N Λ := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat ι
  obtain ⟨X, Y, P, Q, hX, hY, h1, h2, h3, h4⟩ := h
  have hE (g : ι → ℝ) (n : ℕ) (hn : n ∉ Set.range f) : Function.extend f g 0 n = 0 := Function.extend_apply' _ _ _ hn
  have ht {F : ℕ → ℝ} (hF : ∀ n ∉ Set.range f, F n = 0) : ∑' n, F n = ∑' i, F (f i) :=
    (hf.tsum_eq fun n hn => by_contra fun h => hn (hF n h)).symm
  have hs (g : ι → ℝ) (hg : Summable fun c => g c ^ 2) : Summable fun n => Function.extend f g 0 n ^ 2 :=
    (hf.summable_iff fun n hn => by rw [hE g n hn]; norm_num).1 (by simpa only [Function.comp_def, hf.extend_apply] using hg)
  have hm (g g' : ι → ℝ) : ∑' n, Function.extend f g 0 n * Function.extend f g' 0 n = ∑' i, g i * g' i := by
    rw [ht fun n hn => by rw [hE g n hn, zero_mul]]; simp only [hf.extend_apply]
  have hq (g : ι → ℝ) : ∑' n, Function.extend f g 0 n ^ 2 = ∑' i, g i ^ 2 := by
    rw [ht fun n hn => by rw [hE g n hn]; norm_num]; simp only [hf.extend_apply]
  exact ⟨fun k s => Function.extend f (X k s) 0, fun j s => Function.extend f (Y j s) 0, P, Q, fun k s => hs _ (hX k s),
    fun j s => hs _ (hY j s), fun k j => by simpa only [hm] using h1 k j, h2, fun k => by simpa only [hq] using h3 k,
    fun σ e i => by simpa only [hq] using h4 σ e i⟩

/-- Finitely many indices are enough, up to `ς`: we keep the first `c₀` indices, and we write the rest of each sum with `N`
new indices. -/
lemma AdmissibleWith.fin {N : ℕ} {Λ ς : ℝ} (h : AdmissibleWith ℕ α β N Λ) (hς : 0 < ς) : AdmissibleFin α β N (Λ + ς) := by
  obtain ⟨X, Y, P, Q, hX, hY, h1, h2, h3, h4⟩ := h
  set δ : ℝ := ς / (4 * (N + 1))
  have hδ : 0 < δ := by positivity
  have h5 : ∀ᶠ c₀ in Filter.atTop, ∀ s k j, ∑' c, X k s (c + c₀) ^ 2 + ∑' c, Y j s (c + c₀) ^ 2 < δ := by
    simp only [Filter.eventually_all]
    intro s k j
    have h6 := (tendsto_sum_nat_add fun c => X k s c ^ 2).add (tendsto_sum_nat_add fun c => Y j s c ^ 2)
    rw [add_zero] at h6
    exact h6.eventually (gt_mem_nhds hδ)
  obtain ⟨c₀, hc₀⟩ := h5.exists
  have hb (x y : ℝ) : |x * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_mul]; nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y, sq_nonneg (|x| - |y|)]
  have hXY (k s j) : Summable fun c => X k s c * Y j s c :=
    .of_norm_bounded ((hX k s).add (hY j s)) fun c => (Real.norm_eq_abs _).trans_le (hb _ _)
  set T : Fin 2 → Fin N → Fin N → ℝ := fun s k j => ∑' c, X k s (c + c₀) * Y j s (c + c₀)
  have hT (s k j) : |T s k j| ≤ δ := by
    have hA := ((summable_nat_add_iff c₀).2 (hX k s)).add ((summable_nat_add_iff c₀).2 (hY j s))
    have hC := (summable_nat_add_iff c₀).2 (hXY k s j)
    have h6 := hc₀ s k j
    rw [← ((summable_nat_add_iff c₀).2 (hX k s)).tsum_add ((summable_nat_add_iff c₀).2 (hY j s))] at h6
    have h7 := hC.tsum_le_tsum (fun c => (abs_le.1 (hb _ _)).2) hA
    have h8 := hA.neg.tsum_le_tsum (fun c => (abs_le.1 (hb _ _)).1) hC
    rw [tsum_neg] at h8
    exact abs_le.2 ⟨by linarith, by linarith⟩
  set t : ℝ := √(ς / 4)
  have ht : t ^ 2 = ς / 4 := Real.sq_sqrt (by positivity)
  have ht0 : 0 < t := Real.sqrt_pos.2 (by positivity)
  have hNδ : N * δ ^ 2 / t ^ 2 ≤ ς / 4 := by
    have h6 : δ * (N + 1) = ς / 4 := by simp only [δ]; field_simp
    rw [ht, div_le_iff₀ (by positivity), ← h6]
    nlinarith [mul_nonneg (sq_nonneg δ) (by positivity : (0 : ℝ) ≤ N ^ 2 + N + 1)]
  refine ⟨c₀ + N, fun k s => Fin.addCases (fun c => X k s c) (fun r => if r = k then t else 0),
    fun j s => Fin.addCases (fun c => Y j s c) (fun r => T s r j / t), P, Q, fun k j => ?_, h2, fun k => ?_, fun σ e i => ?_⟩
  · have h6 (s) : ∑ c : Fin (c₀ + N), Fin.addCases (fun c : Fin c₀ => X k s c) (fun r => if r = k then t else 0) c *
        Fin.addCases (fun c : Fin c₀ => Y j s c) (fun r => T s r j / t) c = ∑' c, X k s c * Y j s c := by
      rw [Fin.sum_univ_add, ← (hXY k s j).sum_add_tsum_nat_add c₀, ← Fin.sum_univ_eq_sum_range (fun c => X k s c * Y j s c)]
      simp only [Fin.addCases_left, Fin.addCases_right, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [mul_div_cancel₀ _ ht0.ne']
    rw [h6, h6]
    exact h1 k j
  · have h6 (s) : ∑ c : Fin (c₀ + N), Fin.addCases (fun c : Fin c₀ => X k s c) (fun r => if r = k then t else 0) c ^ 2 ≤
        ∑' c, X k s c ^ 2 + ς / 4 := by
      rw [Fin.sum_univ_add, ← (hX k s).sum_add_tsum_nat_add c₀, ← Fin.sum_univ_eq_sum_range (fun c => X k s c ^ 2)]
      simp only [Fin.addCases_left, Fin.addCases_right, ite_pow, (zero_pow two_ne_zero : (0 : ℝ) ^ 2 = 0), Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
      linarith [(tsum_nonneg fun c => sq_nonneg (X k s (c + c₀)) : 0 ≤ ∑' c, X k s (c + c₀) ^ 2)]
    have := h3 k
    rw [Fin.sum_univ_two] at this ⊢
    linarith [h6 0, h6 1]
  · have h6 (s) : ∑ c : Fin (c₀ + N), Fin.addCases (fun c : Fin c₀ => Y (lab N e i) s c) (fun r => T s r (lab N e i) / t) c ^ 2 ≤
        ∑' c, Y (lab N e i) s c ^ 2 + ς / 4 := by
      rw [Fin.sum_univ_add, ← (hY _ s).sum_add_tsum_nat_add c₀, ← Fin.sum_univ_eq_sum_range (fun c => Y (lab N e i) s c ^ 2)]
      simp only [Fin.addCases_left, Fin.addCases_right]
      have h7 : ∑ r : Fin N, (T s r (lab N e i) / t) ^ 2 ≤ ς / 4 := by
        calc _ ≤ ∑ r : Fin N, δ ^ 2 / t ^ 2 := Finset.sum_le_sum fun r _ => by
              rw [div_pow]; gcongr ?_ / _; exact sq_le_sq.2 (by rw [abs_of_pos hδ]; exact hT s r _)
          _ = N * δ ^ 2 / t ^ 2 := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          _ ≤ ς / 4 := hNδ
      linarith [(tsum_nonneg fun c => sq_nonneg (Y (lab N e i) s (c + c₀)) : 0 ≤ ∑' c, Y (lab N e i) s (c + c₀) ^ 2)]
    have := h4 σ e i
    rw [Fin.sum_univ_two] at this ⊢
    linarith [h6 0, h6 1]

/-- The simplest choice: `X(k)` is a unit vector, and `P = Q = |R'|`. -/
lemma exists_admissibleFin (α β : ℝ) (N : ℕ) : ∃ Λ, AdmissibleFin α β N Λ := by
  set T : ℝ := ∑ k, ∑ σ, ∑ i, |Rp α β N k σ i|
  refine ⟨N + 2 + T, N, fun k _ c => if c = k then 1 else 0, fun j s c => if s = 0 then Real.cos (a α β N c * b α β N j) else
    -Real.sin (a α β N c * b α β N j), fun k σ i => |Rp α β N k σ i|, fun σ i k => |Rp α β N k σ i|, fun k j => ⟨?_, ?_⟩,
    fun k σ i => ⟨abs_nonneg _, abs_nonneg _, by rw [Real.sqrt_mul_self (abs_nonneg _)]⟩, fun k => ?_, fun σ e i => ?_⟩
  · simp [ite_mul]
  · simp [ite_mul]
  · have h1 : ∑ s : Fin 2, ∑ c : Fin N, ((if c = k then 1 else 0 : ℝ)) ^ 2 = 2 := by simp [ite_pow]
    have h2 : ∑ σ, ∑ i, |Rp α β N k σ i| ≤ T := Finset.single_le_sum (f := fun k => ∑ σ, ∑ i, |Rp α β N k σ i|)
      (fun k _ => by positivity) (Finset.mem_univ k)
    have h3 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [h1]; linarith
  · have h1 : ∑ s : Fin 2, ∑ c : Fin N, (if s = 0 then Real.cos (a α β N c * b α β N (lab N e i)) else
        -Real.sin (a α β N c * b α β N (lab N e i))) ^ 2 = N := by
      rw [Fin.sum_univ_two, ← Finset.sum_add_distrib]
      simp only [Fin.isValue, ite_true, one_ne_zero, ite_false, neg_sq, Real.cos_sq_add_sin_sq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h2 : ∑ k, |Rp α β N k σ i| ≤ T := by
      calc _ ≤ ∑ k, ∑ σ', |Rp α β N k σ' i| := Finset.sum_le_sum fun k _ =>
            Finset.single_le_sum (f := fun σ' => |Rp α β N k σ' i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
        _ ≤ ∑ k, ∑ σ', ∑ i', |Rp α β N k σ' i'| := Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun σ' _ =>
            Finset.single_le_sum (f := fun i' => |Rp α β N k σ' i'|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
    rw [h1]; linarith

lemma exists_admissible (α β : ℝ) (N : ℕ) : ∃ Λ, Admissible α β N Λ :=
  let ⟨Λ, h⟩ := exists_admissibleFin α β N; ⟨Λ, h.admissible⟩

/-- The admissible numbers are at least `0`, so `Λ_N` is their infimum. -/
lemma LambdaN_le {N : ℕ} (hN : 1 ≤ N) {Λ : ℝ} (h : Admissible α β N Λ) : LambdaN α β N ≤ Λ := by
  refine csInf_le ⟨0, fun Λ' ⟨_, _, X, Y, P, Q, _, _, _, h2, h3, _⟩ => ?_⟩ h
  have h5 := h3 ⟨0, hN⟩
  have h6 : 0 ≤ ∑ σ, ∑ i, P ⟨0, hN⟩ σ i := Finset.sum_nonneg fun σ _ => Finset.sum_nonneg fun i _ => (h2 _ σ i).1
  have h7 : 0 ≤ ∑ s : Fin 2, ∑' c, X ⟨0, hN⟩ s c ^ 2 := Finset.sum_nonneg fun s _ => tsum_nonneg fun c => sq_nonneg _
  linarith

/-- For every `ς > 0`, there is a number below `Λ_N + ς` that is admissible with finitely many indices. -/
lemma exists_admissible_lt (N : ℕ) {ς : ℝ} (hς : 0 < ς) : ∃ Λ < LambdaN α β N + ς, AdmissibleFin α β N Λ := by
  obtain ⟨Λ, ⟨ι, _, h1⟩, h2⟩ := Real.lt_sInf_add_pos (s := {Λ | Admissible α β N Λ}) (exists_admissible α β N) (half_pos hς)
  exact ⟨Λ + ς / 2, by rw [LambdaN]; linarith, h1.nat.fin (half_pos hς)⟩

end Jacobi
