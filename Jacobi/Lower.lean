import Jacobi.FirstRow
import Jacobi.TraceNorm
import Jacobi.OpNorm

open Matrix WithLp
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace Jacobi

variable {α β : ℝ} {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Labels and their bits -/

lemma card_agree (s : Finset (Fin n)) (y : Bits (Fin n)) :
    2 ^ n ≤ 2 ^ s.card * (Finset.univ.filter fun x : Bits (Fin n) => ∀ i ∈ s, x i = y i).card := by
  have h : (Finset.univ.filter fun x : Bits (Fin n) => ∀ i ∈ s, x i = y i) =
      Fintype.piFinset fun i => if i ∈ s then {y i} else Finset.univ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ s <;> simp [hi]
  rw [h, Fintype.card_piFinset]
  have h1 : ∀ i, (if i ∈ s then {y i} else Finset.univ : Finset (Fin 2)).card = if i ∈ s then 1 else 2 := fun i => by
    split_ifs <;> simp
  simp only [h1]
  rw [← Finset.prod_const, ← Fintype.prod_ite_mem, ← Finset.prod_mul_distrib,
    Finset.prod_congr rfl fun i _ => show _ = 2 by split_ifs <;> rfl]
  simp

lemma le_label {x : Bits (Fin n)} {a : Fin n} (h : x a = 1) : 2 ^ (a : ℕ) ≤ (finFunctionFinEquiv x : ℕ) := by
  rw [finFunctionFinEquiv_apply]
  refine le_trans (by simp [h]) (Finset.single_le_sum (f := fun i => (x i : ℕ) * 2 ^ (i : ℕ)) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ a))

lemma label_add_lt {x : Bits (Fin n)} {a : Fin n} (h : x a = 0) : (finFunctionFinEquiv x : ℕ) + 2 ^ (a : ℕ) < 2 ^ n := by
  refine lt_of_eq_of_lt ?_ (finFunctionFinEquiv (Function.update x a 1)).2
  rw [finFunctionFinEquiv_apply, finFunctionFinEquiv_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), h, Function.update_self, Finset.sum_congr rfl fun i hi => by
      rw [← Function.update_of_ne (Finset.ne_of_mem_erase hi) 1 x]]
  simp [add_comm]

/-- In the first row of `V`, the labels for which a given bit is one have a total weight that is bounded from below. -/
lemma exists_first_row (hα : -1 < α) (hβ : -1 < β) : ∃ c > 0, ∀ (n : ℕ) (b : Fin n),
    c ≤ ∑ x : Bits (Fin n), if x b = 1 then V α β (2 ^ n) 0 (finFunctionFinEquiv x) ^ 2 else 0 := by
  obtain ⟨c, hc, N₀, h⟩ := exists_first_row_ge hα hβ
  -- the finitely many small sizes
  have h1 : ∀ m, ∃ c' > 0, ∀ n < m, ∀ b : Fin n,
      c' ≤ ∑ x : Bits (Fin n), if x b = 1 then V α β (2 ^ n) 0 (finFunctionFinEquiv x) ^ 2 else 0 := by
    intro m
    induction m with
    | zero => exact ⟨1, one_pos, by simp⟩
    | succ m ih =>
      obtain ⟨c₁, hc₁, h₁⟩ := ih
      have h2 : ∃ c₂ > 0, ∀ b : Fin m,
          c₂ ≤ ∑ x : Bits (Fin m), if x b = 1 then V α β (2 ^ m) 0 (finFunctionFinEquiv x) ^ 2 else 0 := by
        rcases isEmpty_or_nonempty (Fin m) with hm | hm
        · exact ⟨1, one_pos, fun b => hm.elim b⟩
        obtain ⟨b₀, hb₀⟩ := Finite.exists_min fun b : Fin m =>
          ∑ x : Bits (Fin m), if x b = 1 then V α β (2 ^ m) 0 (finFunctionFinEquiv x) ^ 2 else 0
        refine ⟨_, ?_, hb₀⟩
        refine Finset.sum_pos' (fun x _ => by split_ifs <;> positivity) ⟨fun _ => 1, Finset.mem_univ _, ?_⟩
        have := V_zero_pos hα hβ (finFunctionFinEquiv fun _ : Fin m => (1 : Fin 2))
        simp only [ite_true]; positivity
      obtain ⟨c₂, hc₂, h₂⟩ := h2
      refine ⟨min c₁ c₂, lt_min hc₁ hc₂, fun n hn b => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hn with hn | rfl
      · exact (min_le_left _ _).trans (h₁ n hn b)
      · exact (min_le_right _ _).trans (h₂ b)
  obtain ⟨c', hc', h'⟩ := h1 (N₀ + 2)
  refine ⟨min (c / 8) c', lt_min (by positivity) hc', fun n b => ?_⟩
  rcases lt_or_ge n (N₀ + 2) with hn | hn
  · exact (min_le_right _ _).trans (h' n hn b)
  refine (min_le_left _ _).trans ?_
  -- we fix the two leading bits and the bit `b`
  let a₁ : Fin n := ⟨n - 1, by omega⟩
  let a₂ : Fin n := ⟨n - 2, by omega⟩
  have ha : a₁ ≠ a₂ := by simp only [a₁, a₂, ne_eq, Fin.mk.injEq]; omega
  let y : Bits (Fin n) := fun i => if i = b then 1 else if b = a₂ then 0 else if i = a₂ then 0 else 1
  set T := Finset.univ.filter fun x : Bits (Fin n) => ∀ i ∈ ({b, a₁, a₂} : Finset (Fin n)), x i = y i with hT
  have hcard : (2 : ℝ) ^ n ≤ 8 * T.card := by
    have h2 := card_agree {b, a₁, a₂} y
    have h3 : 2 ^ ({b, a₁, a₂} : Finset (Fin n)).card ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos Finset.card_le_three
    exact_mod_cast h2.trans (Nat.mul_le_mul_right _ h3)
  have hx : ∀ x ∈ T, c / 2 ^ n ≤ if x b = 1 then V α β (2 ^ n) 0 (finFunctionFinEquiv x) ^ 2 else 0 := by
    intro x hx
    have h2 := (Finset.mem_filter.1 hx).2
    have hb : x b = 1 := by rw [h2 b (by simp)]; simp [y]
    rw [ite_eq_left hb]
    have h3 := h2 a₁ (by simp)
    have h4 := h2 a₂ (by simp)
    have h5 : (2 : ℕ) ^ n = 4 * 2 ^ (n - 2) := by rw [← pow_mul_pow_sub 2 (by omega : 2 ≤ n)]; norm_num
    have h6 : (2 : ℕ) ^ (n - 1) = 2 * 2 ^ (n - 2) := by rw [← pow_succ']; congr 1; omega
    -- one of the leading bits is one and the other one is zero
    have h7 : 2 ^ (n - 2) ≤ (finFunctionFinEquiv x : ℕ) ∧ (finFunctionFinEquiv x : ℕ) + 2 ^ (n - 2) < 2 ^ n := by
      by_cases hb2 : b = a₂
      · have h8 := le_label (hb2 ▸ hb)
        have h9 := label_add_lt (h3.trans (by simp [y, hb2, ha]))
        simp only [a₁, a₂] at h8 h9
        omega
      · have h8 := label_add_lt (h4.trans (by simp [y, hb2, Ne.symm hb2]))
        have h9 := le_label (h3.trans (by simp [y, hb2, ha]))
        simp only [a₁, a₂] at h8 h9
        omega
    refine le_of_eq_of_le (by push_cast; rfl) (h (2 ^ n) ?_ (finFunctionFinEquiv x) ?_)
    · calc N₀ ≤ n := by omega
        _ ≤ 2 ^ n := Nat.lt_two_pow_self.le
    · have h8 : ((2 ^ (n - 2) : ℕ) : ℝ) ≤ (finFunctionFinEquiv x : ℕ) := by exact_mod_cast h7.1
      have h9 : ((finFunctionFinEquiv x : ℕ) : ℝ) + (2 ^ (n - 2) : ℕ) ≤ (2 ^ n : ℕ) := by exact_mod_cast h7.2.le
      have h10 : ((2 ^ n : ℕ) : ℝ) = 4 * (2 ^ (n - 2) : ℕ) := by exact_mod_cast h5
      exact le_min (by linarith) (by linarith)
  calc c / 8 = c / (8 * 2 ^ n) * 2 ^ n := by field_simp
    _ ≤ c / (8 * 2 ^ n) * (8 * T.card) := by gcongr
    _ = ∑ x ∈ T, c / 2 ^ n := by rw [Finset.sum_const, nsmul_eq_mul]; field_simp
    _ ≤ ∑ x ∈ T, if x b = 1 then V α β (2 ^ n) 0 (finFunctionFinEquiv x) ^ 2 else 0 := Finset.sum_le_sum hx
    _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun x => by split_ifs <;> positivity

/-! ### The lower bound -/

/-- The probability that the qubit `q` starts with the wrong value for the bit `b` of the output, if the
input is the row `k` of `V` and the exact output is `|k⟩` -/
def wrong (α β : ℝ) (i : Fin n ↪ ι) (q : ι) (b : Fin n) (k : Bits (Fin n)) : ℝ :=
  ∑ y : Bits (Fin n), if load i y q = k b then 0 else V α β (2 ^ n) (finFunctionFinEquiv k) (finFunctionFinEquiv y) ^ 2

lemma sum_V_mul (hα : -1 < α) (hβ : -1 < β) (k x : Bits (Fin n)) :
    ∑ y : Bits (Fin n), V α β (2 ^ n) (finFunctionFinEquiv x) (finFunctionFinEquiv y) *
      V α β (2 ^ n) (finFunctionFinEquiv k) (finFunctionFinEquiv y) = if x = k then 1 else 0 := by
  have h := congrFun (congrFun (V_mul_transpose (N := 2 ^ n) hα hβ) (finFunctionFinEquiv x)) (finFunctionFinEquiv k)
  simp only [Matrix.mul_apply, Matrix.one_apply, transpose_apply, EmbeddingLike.apply_eq_iff_eq] at h
  rw [← h]
  exact finFunctionFinEquiv.sum_comp fun y => V α β (2 ^ n) (finFunctionFinEquiv x) y * V α β (2 ^ n) (finFunctionFinEquiv k) y

/-- For every qubit of the output, there is an input for which this qubit starts with the wrong value with a
probability that is bounded from below. -/
lemma exists_wrong (hα : -1 < α) (hβ : -1 < β) : ∃ c > 0, ∀ (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (i : Fin n ↪ ι) (q : ι) (b : Fin n), ∃ k, c ≤ wrong α β i q b k := by
  obtain ⟨c, hc, h⟩ := exists_first_row hα hβ
  refine ⟨min c 1, lt_min hc one_pos, fun n ι _ _ i q b => ?_⟩
  by_cases hq : q ∈ Set.range i
  · obtain ⟨b', rfl⟩ := hq
    refine ⟨0, (min_le_left _ _).trans ((h n b').trans (le_of_eq ?_))⟩
    have h0 : (finFunctionFinEquiv (0 : Bits (Fin n)) : Fin (2 ^ n)) = 0 := by
      ext; simp
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [load, i.injective.extend_apply, h0]
    have : y b' = 0 ∨ y b' = 1 := by omega
    rcases this with h | h <;> simp [h]
  · refine ⟨fun _ => 1, (min_le_right _ _).trans (le_of_eq ?_)⟩
    have h1 := sum_V_mul hα hβ (fun _ : Fin n => (1 : Fin 2)) fun _ => 1
    rw [ite_eq_left rfl] at h1
    rw [wrong, ← h1]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [load, Function.extend_apply' _ _ _ (by simpa using hq)]
    simp [sq]

/-- With measurements, the probability of a wrong value is at most the error in diamond norm. -/
lemma wrong_le_of_diamond (hα : -1 < α) (hβ : -1 < β) {i o : Fin n ↪ ι} {l : List (Step ι)} {ε : ℝ}
    (h : ImplementsDiamond i o l (V α β (2 ^ n)) ε) {b : Fin n} (hb : o b ∉ touched l) (k : Bits (Fin n)) :
    wrong α β i (o b) b k ≤ ε := by
  set φ : Bits (Fin n) → ℂ := fun y => V α β (2 ^ n) (finFunctionFinEquiv k) (finFunctionFinEquiv y) with hφ
  have h1 : (vecMulVec φ (star φ)).trace = 1 := by
    have := sum_V_mul hα hβ k k
    rw [ite_eq_left rfl] at this
    simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply, hφ, RCLike.star_def, Complex.conj_ofReal]
    exact_mod_cast this
  have h2 := h.norm_prob_sub_le (posSemidef_vecMulVec_self_star φ) h1 b (k b + 1)
  -- the circuit
  have h3 : prob (channel i o l (vecMulVec φ (star φ))) b (k b + 1) = (wrong α β i (o b) b k : ℂ) := by
    rw [prob_channel i o l b hb, wrong, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have h4 : load i y (o b) = k b + 1 ↔ load i y (o b) ≠ k b := by
      generalize load i y (o b) = u; generalize k b = v; revert u v; decide
    by_cases h5 : load i y (o b) = k b
    · simp [h5]
    · simp [h4, h5, vecMulVec_apply, hφ, sq]
  -- the exact transform
  have h4 : onLabels (V α β (2 ^ n)) *ᵥ φ = Pi.single k 1 := by
    ext x
    have := sum_V_mul hα hβ k x
    simp only [mulVec, dotProduct, onLabels, map_apply, submatrix_apply, hφ, ← Complex.ofReal_mul, ← Complex.ofReal_sum, this,
      Pi.single_apply]
    split_ifs <;> simp
  have h5 : prob (onLabels (V α β (2 ^ n)) * vecMulVec φ (star φ) * (onLabels (V α β (2 ^ n)))ᴴ) b (k b + 1) = 0 := by
    rw [mul_vecMulVec, vecMulVec_mul, ← star_mulVec, h4, prob, proj, trace]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [diag_apply, diagonal_mul, vecMulVec_apply, Pi.single_apply]
    split_ifs with h6 h7 <;> simp_all
  rw [h3, h5, sub_zero, Complex.norm_real, Real.norm_eq_abs] at h2
  exact (le_abs_self _).trans h2

/-- Without measurements, the probability of a wrong value is at most twice the error in operator norm. -/
lemma wrong_le_of_norm (hα : -1 < α) (hβ : -1 < β) {i o : Fin n ↪ ι} {U : Matrix (Bits ι) (Bits ι) ℂ} (hU : ‖U‖ ≤ 1) {ε : ℝ}
    (h : Implements i o U (V α β (2 ^ n)) ε) {b : Fin n} (hb : Fixes (o b) U) (k : Bits (Fin n)) :
    wrong α β i (o b) b k ≤ 2 * ε := by
  set φ : Bits (Fin n) → ℝ := fun y => V α β (2 ^ n) (finFunctionFinEquiv k) (finFunctionFinEquiv y) with hφ
  have hsum : ∑ y, φ y ^ 2 = 1 := by simpa [sq] using sum_V_mul hα hβ k k
  set good : ℝ := ∑ y, if load i y (o b) = k b then φ y ^ 2 else 0 with hgood
  have h1 : wrong α β i (o b) b k = 1 - good := by
    rw [← hsum, hgood, ← Finset.sum_sub_distrib, wrong]
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> simp [hφ]
  -- the rows of `U` have at most the norm one
  have h2 (r : Bits ι) : ∑ y, ‖U r (load i y)‖ ^ 2 ≤ 1 := by
    have h3 : ∑ x, ‖U r x‖ ^ 2 ≤ 1 := by
      have h4 : ((∑ x, ‖U r x‖ ^ 2 : ℝ) : ℂ) = (U * Uᴴ) r r := by
        rw [Matrix.mul_apply, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun x _ => by rw [conjTranspose_apply, RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h5 : ‖(U * Uᴴ) r r‖ ≤ 1 := (norm_apply_le_l2_opNorm _ _ _).trans ((l2_opNorm_mul _ _).trans
        (by rw [l2_opNorm_conjTranspose]; nlinarith [norm_nonneg U]))
      rw [← h4, Complex.norm_real, Real.norm_eq_abs] at h5
      exact (le_abs_self _).trans h5
    rw [← Finset.sum_image (s := Finset.univ) (g := load i) (f := fun x => ‖U r x‖ ^ 2) fun _ _ _ _ h => load_injective i h]
    exact (Finset.sum_le_univ_sum_of_nonneg fun _ => by positivity).trans h3
  -- the amplitude of the exact output
  have h3 : ‖(block i o U *ᵥ fun y => (φ y : ℂ)) k‖ ^ 2 ≤ good := by
    have h4 : (block i o U *ᵥ fun y => (φ y : ℂ)) k =
        ∑ y, U (load o k) (load i y) * (if load i y (o b) = k b then φ y else 0 : ℝ) := by
      rw [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [block, submatrix_apply]
      split_ifs with h5
      · rfl
      · rw [fixes_iff.1 hb _ _ (by rw [load, o.injective.extend_apply]; exact Ne.symm h5), zero_mul, zero_mul]
    rw [h4]
    calc _ ≤ (∑ y, ‖U (load o k) (load i y)‖ * |if load i y (o b) = k b then φ y else 0|) ^ 2 := by
          gcongr; exact norm_sum_le_of_le _ fun y _ => by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      _ ≤ (∑ y, ‖U (load o k) (load i y)‖ ^ 2) * ∑ y, |if load i y (o b) = k b then φ y else 0| ^ 2 :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ 1 * good := by
          gcongr
          · exact h2 _
          · refine le_of_eq (Finset.sum_congr rfl fun y _ => ?_)
            rw [sq_abs]; split_ifs <;> simp
      _ = good := one_mul _
  have h4 : ‖(block i o U *ᵥ fun y => (φ y : ℂ)) k - 1‖ ≤ ε := by
    have h5 : (onLabels (V α β (2 ^ n)) *ᵥ fun y => (φ y : ℂ)) k = 1 := by
      have := sum_V_mul hα hβ k k
      rw [ite_eq_left rfl] at this
      simp only [mulVec, dotProduct, onLabels, map_apply, submatrix_apply, hφ, ← Complex.ofReal_mul, ← Complex.ofReal_sum, this,
        Complex.ofReal_one]
    have h6 : ‖toLp 2 fun y => (φ y : ℂ)‖ = 1 := by
      rw [EuclideanSpace.norm_eq]; simp [hsum]
    rw [← h5, ← Pi.sub_apply, ← sub_mulVec]
    refine (PiLp.norm_apply_le (toLp 2 ((block i o U - onLabels (V α β (2 ^ n))) *ᵥ fun y => (φ y : ℂ))) k).trans
      ((l2_opNorm_mulVec _ _).trans ?_)
    rw [h6, mul_one]; exact h
  have h5 : 1 - ε ≤ ‖(block i o U *ᵥ fun y => (φ y : ℂ)) k‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - (block i o U *ᵥ fun y => (φ y : ℂ)) k)
    rw [norm_one, sub_sub_cancel, norm_sub_rev] at this; linarith
  rw [h1]
  rcases le_total ε 1 with h6 | h6
  · nlinarith [(pow_le_pow_left₀ (by linarith : 0 ≤ 1 - ε) h5 2).trans h3, sq_nonneg ε]
  · have : 0 ≤ good := Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
    linarith

/-- A gate as a step of a circuit with measurements -/
def Gate.toStep (g : Gate ι) : Step ι :=
  .gate (fun _ => g) g.support
    (by cases g with
      | single U t => simp [support]
      | cnot c t h => exact Finset.card_le_two.trans (by norm_num)
      | toffoli c d t _ _ _ => exact Finset.card_le_three) fun _ => subset_rfl

lemma kraus_toStep : ∀ (l : List (Gate ι)) (r : List (Fin 2)), kraus (l.map Gate.toStep) r = [run l]
  | [], _ => by simp [kraus, run]
  | g :: l, r => by simp [kraus, Gate.toStep, kraus_toStep l, run]

lemma gateCount_toStep : ∀ l : List (Gate ι), gateCount (l.map Gate.toStep) = l.length
  | [] => rfl
  | _ :: l => congrArg (· + 1) (gateCount_toStep l)

/-- If gates act on all output qubits, then there are at least `n / 3` gates. -/
lemma div_three_le_gateCount (o : Fin n ↪ ι) (l : List (Step ι)) (h : ∀ b, o b ∈ touched l) : (n : ℝ) / 3 ≤ gateCount l := by
  have h1 : n ≤ (touched l).card := by
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ) o (fun b _ => h b) o.injective.injOn
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast (h1.trans (card_touched l)).trans_eq (mul_comm _ _)

/-- **A linear count is necessary.** Every circuit for `V` with an error below `ε₀` has at least `n / 3` gates. This
also holds for circuits with measurements and for the error in diamond norm. -/
theorem lower_bound (hα : -1 < α) (hβ : -1 < β) : ∃ ε₀ > 0, ∀ (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι]
    (i o : Fin n ↪ ι) (ε : ℝ), ε < ε₀ →
      (∀ l : List (Gate ι), Implements i o (run l) (V α β (2 ^ n)) ε → (n : ℝ) / 3 ≤ l.length) ∧
      (∀ l : List (Step ι), ImplementsDiamond i o l (V α β (2 ^ n)) ε → (n : ℝ) / 3 ≤ gateCount l) := by
  obtain ⟨c, hc, h⟩ := exists_wrong hα hβ
  refine ⟨c / 2, by positivity, fun n ι _ _ i o ε hε => ⟨fun l hl => ?_, fun l hl => ?_⟩⟩
  · rw [← gateCount_toStep]
    refine div_three_le_gateCount o _ fun b => by_contra fun hb => ?_
    obtain ⟨k, hk⟩ := h n ι i (o b) b
    have h1 := kraus_sum (l.map Gate.toStep) []
    have h2 := kraus_fixes _ [] hb (run l) (by simp [kraus_toStep])
    rw [kraus_toStep] at h1
    linarith [wrong_le_of_norm hα hβ (norm_le_one_of_unitary (by simpa using h1)) hl h2 k]
  · refine div_three_le_gateCount o _ fun b => by_contra fun hb => ?_
    obtain ⟨k, hk⟩ := h n ι i (o b) b
    linarith [wrong_le_of_diamond hα hβ hl hb k]

end Jacobi
