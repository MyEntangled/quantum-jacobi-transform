import Jacobi.Rest
import Jacobi.Fourier

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {n : ℕ}

/-! ### Signs and phases -/

/-- The sign `(-1)^b` -/
def sg (b : Fin 2) : ℝ := if b = 1 then -1 else 1

lemma sg_eq (b : Fin 2) : sg b = 1 - 2 * b.val := by fin_cases b <;> norm_num [sg]

lemma sg_add (b c : Fin 2) : sg (b + c) = sg b * sg c := by fin_cases b <;> fin_cases c <;> norm_num [sg]

lemma sg_eq_or (b : Fin 2) : sg b = 1 ∨ sg b = -1 := by fin_cases b <;> simp [sg]

lemma label_eq (x : Bits (Fin n)) : (label x : ℝ) = ∑ t, ((x t).val : ℝ) * 2 ^ (t : ℕ) := by
  rw [label, finFunctionFinEquiv_apply]; push_cast; rfl

lemma sum_two_pow (n : ℕ) : ∑ t : Fin n, (2 : ℝ) ^ (t : ℕ) = 2 ^ n - 1 := by
  rw [Fin.sum_univ_eq_sum_range fun t => (2 : ℝ) ^ t, geom_sum_eq (by norm_num)]; norm_num

lemma sum_sg (x : Bits (Fin n)) : ∑ t : Fin n, 2 ^ (t : ℕ) * sg (x t) = 2 ^ n - 1 - 2 * label x := by
  rw [label_eq, ← sum_two_pow, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun t _ => by rw [sg_eq]; ring

lemma norm_phases_le (M : Matrix κ ι ℂ) {f : κ → ℂ} {g : ι → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (hg : ∀ y, ‖g y‖ ≤ 1) :
    ‖(of fun x y => f x * M x y * g y : Matrix κ ι ℂ)‖ ≤ ‖M‖ := by
  have h1 : (of fun x y => f x * M x y * g y : Matrix κ ι ℂ) = diagonal f * M * diagonal g := by
    ext x y; rw [mul_diagonal, diagonal_mul]; rfl
  have h2 : ‖diagonal f‖ ≤ 1 := by rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hf
  have h3 : ‖diagonal g‖ ≤ 1 := by rw [l2_opNorm_diagonal]; exact (pi_norm_le_iff_of_nonneg zero_le_one).2 hg
  rw [h1]
  calc _ ≤ ‖diagonal f‖ * ‖M‖ * ‖diagonal g‖ := (l2_opNorm_mul _ _).trans (by gcongr; exact l2_opNorm_mul _ _)
    _ ≤ 1 * ‖M‖ * 1 := by gcongr
    _ = _ := by ring

/-- Each entry of `M` gets the phase `ψ q` for each pair `q` of qubits in `S`, with the sign of these two qubits. -/
def twist (S : Finset (κ × ι)) (ψ : κ × ι → ℝ) (M : Matrix (Bits κ) (Bits ι) ℂ) : Matrix (Bits κ) (Bits ι) ℂ :=
  .of fun k x => (∏ q ∈ S, Complex.exp ((ψ q * (sg (k q.1) * sg (x q.2)) : ℝ) * Complex.I)) * M k x

/-- Small phases change the matrix by a small amount. -/
lemma norm_twist_sub_le (S : Finset (κ × ι)) (ψ : κ × ι → ℝ) (M : Matrix (Bits κ) (Bits ι) ℂ) :
    ‖twist S ψ M - M‖ ≤ (Real.exp (2 * ∑ q ∈ S, |ψ q|) - 1) * ‖M‖ := by
  classical
  induction S using Finset.induction with
  | empty => rw [show twist ∅ ψ M = M from Matrix.ext fun k x => by simp [twist]]; simp
  | insert q S hq ih =>
    set T := twist S ψ M
    set E := Real.exp (2 * ∑ q ∈ S, |ψ q|)
    have h1 : twist (insert q S) ψ M - M = (T - M) + (((Real.cos (ψ q) - 1 : ℝ) : ℂ) • T +
        (Real.sin (ψ q) * Complex.I) • (of fun k x => ((sg (k q.1) : ℝ) : ℂ) * T k x * (sg (x q.2) : ℝ) : Matrix _ _ ℂ)) := by
      refine Matrix.ext fun k x => ?_
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
      rw [show twist (insert q S) ψ M k x = Complex.exp ((ψ q * (sg (k q.1) * sg (x q.2)) : ℝ) * Complex.I) * T k x by
        rw [twist, of_apply, Finset.prod_insert hq, mul_assoc]; rfl]
      have h2 : Complex.exp ((ψ q * (sg (k q.1) * sg (x q.2)) : ℝ) * Complex.I) =
          Real.cos (ψ q) + Real.sin (ψ q) * Complex.I * (sg (k q.1) * sg (x q.2)) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rcases sg_eq_or (k q.1) with h | h <;> rcases sg_eq_or (x q.2) with h' | h' <;> rw [h, h'] <;> norm_num [Real.cos_neg, Real.sin_neg] 
      rw [h2]; push_cast; ring
    have h2 (b : Fin 2) : ‖((sg b : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; rcases sg_eq_or b with h | h <;> rw [h] <;> norm_num
    have h3 : |Real.cos (ψ q) - 1| ≤ |ψ q| := by
      have := (Complex.abs_re_le_norm _).trans (Real.norm_exp_I_mul_ofReal_sub_one_le (x := ψ q))
      rwa [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.norm_eq_abs] at this
    have h4 : ‖T‖ ≤ E * ‖M‖ := by
      calc ‖T‖ = ‖(T - M) + M‖ := by rw [sub_add_cancel]
        _ ≤ (E - 1) * ‖M‖ + ‖M‖ := (norm_add_le _ _).trans (by gcongr)
        _ = _ := by ring
    have h5 : 1 + 2 * |ψ q| ≤ Real.exp (2 * |ψ q|) := by linarith [Real.add_one_le_exp (2 * |ψ q|)]
    rw [h1, Finset.sum_insert hq, mul_add, Real.exp_add]
    calc _ ≤ (E - 1) * ‖M‖ + (|ψ q| * ‖T‖ + |ψ q| * ‖T‖) := by
          refine (norm_add_le _ _).trans (add_le_add ih ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; gcongr
          · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul Real.abs_sin_le_abs (norm_phases_le T (fun k => h2 _) fun x => h2 _) (norm_nonneg _) (abs_nonneg _)
      _ ≤ (E - 1) * ‖M‖ + 2 * |ψ q| * (E * ‖M‖) := by nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg (ψ q))]
      _ = ((1 + 2 * |ψ q|) * E - 1) * ‖M‖ := by ring
      _ ≤ _ := by gcongr

/-! ### The wave part with finitely many phases -/

/-- The digits of the numbers `j` (for `s = 0`) and `2N - 1 - j` (for `s = 1`) -/
def fold (s : Fin 2) (j : Bits (Fin n)) : Bits (Fin (n + 1)) := Fin.snoc (α := fun _ => Fin 2) (fun t => j t + s) s

/-- One more digit `0` -/
def snoc (k : Bits (Fin n)) : Bits (Fin (n + 1)) := Fin.snoc (α := fun _ => Fin 2) k 0

lemma fold_injective (s : Fin 2) : Function.Injective (fold (n := n) s) := fun x y h => funext fun t => by
  have := congrFun h t.castSucc
  simpa [fold] using this

lemma snoc_injective : Function.Injective (snoc (n := n)) := fun x y h => funext fun t => by
  have := congrFun h t.castSucc
  simpa [snoc] using this

lemma label_snoc (k : Bits (Fin n)) : (label (snoc k) : ℝ) = label k := by
  rw [label_eq, label_eq, Fin.sum_univ_castSucc]; simp [snoc]

lemma sum_fold (s : Fin 2) (j : Bits (Fin n)) (f : Fin (n + 1) → ℝ) :
    ∑ t, f t * sg (fold s j t) = sg s * (∑ t : Fin n, f t.castSucc * sg (j t) + f (Fin.last n)) := by
  rw [Fin.sum_univ_castSucc, mul_add, Finset.mul_sum]
  simp only [fold, Fin.snoc_castSucc, Fin.snoc_last, sg_add]
  congr 1
  · exact Finset.sum_congr rfl fun t _ => by ring
  · ring

lemma sum_two_pow_le (m n p : ℕ) : ∑ u : Fin m, (if u + p < n then (2 : ℝ) ^ (u : ℕ) / 2 ^ n else 0) ≤ 1 / 2 ^ p := by
  rw [Fin.sum_univ_eq_sum_range fun u => if u + p < n then (2 : ℝ) ^ u / 2 ^ n else 0, ← Finset.sum_filter, ← Finset.sum_div]
  rcases le_total n p with h | h
  · rw [Finset.filter_false_of_mem fun u _ => by omega]; simp
  · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h
    have h1 : ∑ u ∈ Finset.range m with u + p < p + q, (2 : ℝ) ^ u ≤ 2 ^ q := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range q) (fun u hu => ?_) fun _ _ _ => by positivity).trans ?_
      · simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; omega
      · rw [geom_sum_eq (by norm_num)]; norm_num
    rw [div_le_div_iff₀ (by positivity) (by positivity), pow_add, one_mul, mul_comm]
    gcongr

variable (α β : ℝ) (n)

/-- The coefficients of `a k` with respect to the signs of the digits of `k` -/
def au (u : Fin n) : ℝ := 2 ^ (u : ℕ) / (2 * ν α β (2 ^ n : ℕ))

/-- The coefficients of `b j` with respect to the signs of the digits of `j` -/
def bt : Fin (n + 1) → ℝ := Fin.snoc (α := fun _ => ℝ) (fun t : Fin n => -(Real.pi * ρ α β) / 2 * (2 ^ (t : ℕ) / 2 ^ n)) (Real.pi * ρ α β / 2 - χ α)

variable {α β n}

lemma sum_au (hν : ν α β (2 ^ n : ℕ) ≠ 0) (k : Bits (Fin n)) :
    ∑ u, au n α β u * sg (k u) = a α β (2 ^ n) (label k) - (2 ^ n + 1) / (2 * ν α β (2 ^ n : ℕ)) := by
  simp only [au, div_mul_eq_mul_div]
  rw [← Finset.sum_div, sum_sg, a]
  push_cast; field_simp; ring

lemma sum_bt (s : Fin 2) (j : Bits (Fin n)) : ∑ t, bt n α β t * sg (fold s j t) = sg s * b α β (2 ^ n) (label j) := by
  have h1 : ∑ t : Fin n, -(Real.pi * ρ α β) / 2 * (2 ^ (t : ℕ) / 2 ^ n) * sg (j t) =
      -(Real.pi * ρ α β) / 2 / 2 ^ n * (2 ^ n - 1 - 2 * label j) := by
    rw [← sum_sg, Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
  rw [sum_fold]
  simp only [bt, Fin.snoc_castSucc, Fin.snoc_last]
  rw [h1, b]
  push_cast; field_simp; ring

lemma label_fold (s : Fin 2) (j : Bits (Fin n)) : (label (fold s j) : ℝ) = 2 ^ n - 1 / 2 + sg s * (label j + 1 / 2 - 2 ^ n) := by
  have h1 := sum_sg (fold s j)
  rw [sum_fold (f := fun t => 2 ^ (t : ℕ))] at h1
  simp only [Fin.val_castSucc, Fin.val_last, sum_sg] at h1
  rw [pow_succ] at h1
  linarith

/-- With all pairs of qubits, we get exactly the wave part. -/
lemma sum_twist (hν : ν α β (2 ^ n : ℕ) ≠ 0) (k j : Bits (Fin n)) : ∑ s : Fin 2, Complex.exp (((2 ^ n + 1) / (2 * ν α β (2 ^ n : ℕ)) * ∑ t, bt n α β t * sg (fold s j t) +
      ∑ u : Fin n, Real.pi * 2 ^ (u : ℕ) / 2 ^ (n + 1) * ((k u).val : ℝ) : ℝ) * Complex.I) *
      twist Finset.univ (fun q => au n α β q.1 * bt n α β q.2) ((fourier (n + 1)).submatrix snoc id) k (fold s j) = (Ln α β (2 ^ n) (label k) (label j) : ℝ) := by
  set θ : ℝ := Real.pi * label k * (label j + 1 / 2) / 2 ^ n + a α β (2 ^ n) (label k) * b α β (2 ^ n) (label j)
  have h1 (s : Fin 2) : Complex.exp (((2 ^ n + 1) / (2 * ν α β (2 ^ n : ℕ)) * ∑ t, bt n α β t * sg (fold s j t) +
      ∑ u : Fin n, Real.pi * 2 ^ (u : ℕ) / 2 ^ (n + 1) * ((k u).val : ℝ) : ℝ) * Complex.I) *
      twist Finset.univ (fun q => au n α β q.1 * bt n α β q.2) ((fourier (n + 1)).submatrix snoc id) k (fold s j) =
      (1 / √(2 ^ (n + 1)) : ℝ) * Complex.exp ((sg s * (θ - label k * Real.pi) + label k * Real.pi : ℝ) * Complex.I) := by
    have h2 : ∑ q : Fin n × Fin (n + 1), au n α β q.1 * bt n α β q.2 * (sg (k q.1) * sg (fold s j q.2)) =
        (∑ u, au n α β u * sg (k u)) * ∑ t, bt n α β t * sg (fold s j t) := by
      rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun t _ => by ring
    have h3 : ∑ u : Fin n, Real.pi * 2 ^ (u : ℕ) / 2 ^ (n + 1) * ((k u).val : ℝ) = Real.pi / 2 ^ (n + 1) * label k := by
      rw [label_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => by ring
    have h4 {x y z w : ℝ} {r : ℂ} (h : x + y + z = w) : Complex.exp (x * Complex.I) * (Complex.exp (y * Complex.I) * (r * Complex.exp (z * Complex.I))) =
        r * Complex.exp (w * Complex.I) := by
      rw [← h, Complex.ofReal_add, Complex.ofReal_add, add_mul, add_mul, Complex.exp_add, Complex.exp_add]; ring
    rw [twist, of_apply, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, h2, h3, sum_au hν, sum_bt, submatrix_apply, fourier, of_apply,
      label_snoc, id, label_fold]
    refine h4 ?_
    simp only [θ, pow_succ]
    field_simp
    ring
  rw [Fin.sum_univ_two, h1, h1]
  have h2 : Complex.exp ((sg 1 * (θ - label k * Real.pi) + label k * Real.pi : ℝ) * Complex.I) = Complex.exp (-(θ * Complex.I)) := by
    rw [show ((sg 1 * (θ - label k * Real.pi) + label k * Real.pi : ℝ) * Complex.I) = -(θ * Complex.I) + (label k : ℕ) * (2 * Real.pi * Complex.I) by
      simp only [sg]; push_cast; simp; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have h3 : (sg 0 * (θ - label k * Real.pi) + label k * Real.pi : ℝ) = θ := by simp [sg]
  have h4 : (1 / √(2 ^ (n + 1)) : ℝ) * 2 = √(2 / (2 ^ n : ℕ)) := by
    push_cast
    rw [pow_succ, Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity)]
    have := Real.mul_self_sqrt (zero_le_two (α := ℝ))
    field_simp
    linarith
  rw [h2, h3, ← mul_add, Ln, ← h4, ← neg_mul, ← Complex.two_cos]
  push_cast
  simp only [θ]
  push_cast
  ring

lemma norm_twist_le (S : Finset (κ × ι)) (ψ : κ × ι → ℝ) (M : Matrix (Bits κ) (Bits ι) ℂ) :
    ‖twist S ψ M‖ ≤ Real.exp (2 * ∑ q ∈ S, |ψ q|) * ‖M‖ := by
  calc _ = ‖(twist S ψ M - M) + M‖ := by rw [sub_add_cancel]
    _ ≤ (Real.exp (2 * ∑ q ∈ S, |ψ q|) - 1) * ‖M‖ + ‖M‖ := (norm_add_le _ _).trans (by gcongr; exact norm_twist_sub_le S ψ M)
    _ = _ := by ring

lemma card_le_succ {m n p : ℕ} (hm : m ≤ n + 1) : (Finset.univ.filter fun u : Fin m => n ≤ u + p).card ≤ p + 1 := by
  refine (Finset.card_le_card_of_injOn (t := Finset.range (p + 1)) (fun u : Fin m => (u : ℕ) + p - n) (fun u hu => ?_) fun u hu v hv h => ?_).trans
    (by simp)
  · simp only [Finset.coe_range, Set.mem_Iio]; omega
  · simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
    dsimp only at h
    exact Fin.ext (by omega)

/-- **The wave part.** Up to a small error, the phases of single qubits and of at most `(p + 1)^2` pairs of qubits are enough. -/
theorem exists_waves (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n p : ℕ, ∃ S : Finset (Fin n × Fin (n + 1)),
    S.card ≤ (p + 1) ^ 2 ∧ ∑ q ∈ S, |au n α β q.1 * bt n α β q.2| ≤ C ∧
    ‖(of fun k j => ∑ s : Fin 2, Complex.exp (((2 ^ n + 1) / (2 * ν α β (2 ^ n : ℕ)) * ∑ t, bt n α β t * sg (fold s j t) +
      ∑ u : Fin n, Real.pi * 2 ^ (u : ℕ) / 2 ^ (n + 1) * ((k u).val : ℝ) : ℝ) * Complex.I) *
      twist S (fun q => au n α β q.1 * bt n α β q.2) ((fourier (n + 1)).submatrix snoc id) k (fold s j) : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) -
      onLabels (of fun k j : Fin (2 ^ n) => Ln α β (2 ^ n) k j)‖ ≤ C / 2 ^ p := by
  set K := Real.pi * |ρ α β| + |χ α|
  have hK : 0 ≤ K := by positivity
  refine ⟨2 * K + 12 * K * Real.exp (10 * K), by positivity, fun n p => ?_⟩
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have hν : (2 : ℝ) ^ n / 2 ≤ ν α β (2 ^ n : ℕ) := by simpa using ν_ge hα hβ (N := 2 ^ n) Nat.one_le_two_pow
  have hν0 : ν α β (2 ^ n : ℕ) ≠ 0 := by linarith
  set ψ : Fin n × Fin (n + 1) → ℝ := fun q => au n α β q.1 * bt n α β q.2
  let S : Finset (Fin n × Fin (n + 1)) := (Finset.univ.filter fun u : Fin n => n ≤ u + p) ×ˢ (Finset.univ.filter fun t : Fin (n + 1) => n ≤ t + p)
  have hψ (q : Fin n × Fin (n + 1)) : |ψ q| ≤ 2 ^ (q.1 : ℕ) / 2 ^ n * (K * (2 ^ (q.2 : ℕ) / 2 ^ n)) := by
    rw [abs_mul]
    refine mul_le_mul ?_ ?_ (abs_nonneg _) (by positivity)
    · rw [au, abs_of_nonneg (by have := hN.trans_le (by linarith : (2 : ℝ) ^ n ≤ 2 * ν α β (2 ^ n : ℕ)); positivity)]
      gcongr; linarith
    · refine Fin.lastCases ?_ (fun t => ?_) q.2
      · have h1 : |Real.pi * ρ α β / 2| ≤ Real.pi * |ρ α β| := by
          rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_two]; have : 0 ≤ Real.pi * |ρ α β| := by positivity
          linarith
        rw [bt, Fin.snoc_last, Fin.val_last, div_self hN.ne', mul_one]
        exact (abs_sub _ _).trans (add_le_add h1 le_rfl)
      · rw [bt, Fin.snoc_castSucc, Fin.val_castSucc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (t : ℕ) / 2 ^ n)]
        gcongr
        rw [abs_div, abs_neg, abs_mul, abs_of_pos Real.pi_pos, abs_two]
        have : 0 ≤ Real.pi * |ρ α β| := by positivity
        have := abs_nonneg (χ α)
        simp only [K]; linarith
  have hA : ∑ u : Fin n, (2 : ℝ) ^ (u : ℕ) / 2 ^ n ≤ 1 := by
    rw [← Finset.sum_div, sum_two_pow, div_le_one hN]; linarith
  have hB : ∑ t : Fin (n + 1), K * ((2 : ℝ) ^ (t : ℕ) / 2 ^ n) ≤ 2 * K := by
    rw [← Finset.mul_sum, ← Finset.sum_div, sum_two_pow, pow_succ, mul_comm 2 K]
    gcongr; rw [div_le_iff₀ hN]; linarith
  have h1 : ∑ q ∈ S, |ψ q| ≤ 2 * K := by
    calc _ ≤ ∑ q, |ψ q| := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => abs_nonneg _
      _ ≤ ∑ q : Fin n × Fin (n + 1), 2 ^ (q.1 : ℕ) / 2 ^ n * (K * (2 ^ (q.2 : ℕ) / 2 ^ n)) := Finset.sum_le_sum fun q _ => hψ q
      _ = (∑ u : Fin n, (2 : ℝ) ^ (u : ℕ) / 2 ^ n) * ∑ t : Fin (n + 1), K * ((2 : ℝ) ^ (t : ℕ) / 2 ^ n) := by rw [Finset.sum_mul_sum, Fintype.sum_prod_type]
      _ ≤ 1 * (2 * K) := mul_le_mul hA hB (by positivity) zero_le_one
      _ = _ := one_mul _
  have h2 : ∑ q ∈ Finset.univ \ S, |ψ q| ≤ 3 * K / 2 ^ p := by
    calc _ ≤ ∑ q ∈ Finset.univ \ S, ((if (q.1 : ℕ) + p < n then 2 ^ (q.1 : ℕ) / 2 ^ n else 0) * (K * (2 ^ (q.2 : ℕ) / 2 ^ n)) +
          2 ^ (q.1 : ℕ) / 2 ^ n * (K * (if (q.2 : ℕ) + p < n then 2 ^ (q.2 : ℕ) / 2 ^ n else 0))) := Finset.sum_le_sum fun q hq => ?_
      _ ≤ ∑ q : Fin n × Fin (n + 1), ((if (q.1 : ℕ) + p < n then 2 ^ (q.1 : ℕ) / 2 ^ n else 0) * (K * (2 ^ (q.2 : ℕ) / 2 ^ n)) +
          2 ^ (q.1 : ℕ) / 2 ^ n * (K * (if (q.2 : ℕ) + p < n then 2 ^ (q.2 : ℕ) / 2 ^ n else 0))) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by split_ifs <;> positivity
      _ = (∑ u : Fin n, if (u : ℕ) + p < n then (2 : ℝ) ^ (u : ℕ) / 2 ^ n else 0) * (∑ t : Fin (n + 1), K * ((2 : ℝ) ^ (t : ℕ) / 2 ^ n)) +
          (∑ u : Fin n, (2 : ℝ) ^ (u : ℕ) / 2 ^ n) * ∑ t : Fin (n + 1), K * if (t : ℕ) + p < n then (2 : ℝ) ^ (t : ℕ) / 2 ^ n else 0 := by
        rw [Finset.sum_add_distrib, Finset.sum_mul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
      _ ≤ 1 / 2 ^ p * (2 * K) + 1 * (K * (1 / 2 ^ p)) := by
        refine add_le_add (mul_le_mul (sum_two_pow_le n n p) hB (by positivity) (by positivity)) (mul_le_mul hA ?_ ?_ zero_le_one)
        · rw [← Finset.mul_sum]; gcongr; exact sum_two_pow_le (n + 1) n p
        · exact Finset.sum_nonneg fun t _ => by split_ifs <;> positivity
      _ = _ := by ring
    refine (hψ q).trans ?_
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_product, Finset.mem_filter, not_and_or, not_le] at hq
    rcases hq with h | h
    · rw [ite_eq_left h]; exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · rw [ite_eq_left h]; exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  refine ⟨S, ?_, h1.trans (le_add_of_nonneg_right (by positivity)), ?_⟩
  · rw [Finset.card_product, sq]; exact Nat.mul_le_mul (card_le_succ (by omega)) (card_le_succ le_rfl)
  let M : Matrix (Bits (Fin n)) (Bits (Fin (n + 1))) ℂ := .of fun k x =>
    Complex.exp ((∑ u : Fin n, Real.pi * 2 ^ (u : ℕ) / 2 ^ (n + 1) * ((k u).val : ℝ) : ℝ) * Complex.I) * (fourier (n + 1)).submatrix snoc id k x *
      Complex.exp (((2 ^ n + 1) / (2 * ν α β (2 ^ n : ℕ)) * ∑ t, bt n α β t * sg (x t) : ℝ) * Complex.I)
  have hM : ‖M‖ ≤ 1 := (norm_phases_le _ (fun _ => (Complex.norm_exp_ofReal_mul_I _).le) fun _ => (Complex.norm_exp_ofReal_mul_I _).le).trans
    ((norm_submatrix_le _ snoc_injective Function.injective_id).trans (norm_le_one_of_unitary (fourier_unitary _)))
  have h3 (S' : Finset (Fin n × Fin (n + 1))) : (of fun k j => ∑ s : Fin 2, Complex.exp (((2 ^ n + 1) / (2 * ν α β (2 ^ n : ℕ)) *
      ∑ t, bt n α β t * sg (fold s j t) + ∑ u : Fin n, Real.pi * 2 ^ (u : ℕ) / 2 ^ (n + 1) * ((k u).val : ℝ) : ℝ) * Complex.I) *
      twist S' ψ ((fourier (n + 1)).submatrix snoc id) k (fold s j) : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) =
      ∑ s, (twist S' ψ M).submatrix id (fold s) := by
    refine Matrix.ext fun k j => ?_
    rw [of_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [submatrix_apply, twist, of_apply, M, id]
    rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have h4 : onLabels (of fun k j : Fin (2 ^ n) => Ln α β (2 ^ n) k j) = ∑ s, (twist Finset.univ ψ M).submatrix id (fold s) := by
    rw [← h3]; exact Matrix.ext fun k j => (sum_twist hν0 k j).symm
  have h5 : twist Finset.univ ψ M = twist (Finset.univ \ S) ψ (twist S ψ M) := Matrix.ext fun k x => by
    simp only [twist, of_apply]; rw [← mul_assoc, Finset.prod_sdiff (Finset.subset_univ S)]
  have h6 : ‖twist S ψ M - twist Finset.univ ψ M‖ ≤ 6 * K * Real.exp (10 * K) / 2 ^ p := by
    have h7 : Real.exp (2 * (3 * K / 2 ^ p)) - 1 ≤ 6 * K / 2 ^ p * Real.exp (6 * K) := by
      have h8 : (0 : ℝ) ≤ 6 * K / 2 ^ p := by positivity
      have h9 : 6 * K / 2 ^ p ≤ 6 * K := div_le_self (by positivity) (one_le_pow₀ (by norm_num))
      have h10 := Real.add_one_le_exp (-(6 * K / 2 ^ p))
      have h11 : Real.exp (6 * K / 2 ^ p) * Real.exp (-(6 * K / 2 ^ p)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [show 2 * (3 * K / 2 ^ p) = 6 * K / 2 ^ p by ring]
      nlinarith [Real.exp_pos (6 * K / 2 ^ p), mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h9) h8]
    calc _ = ‖twist (Finset.univ \ S) ψ (twist S ψ M) - twist S ψ M‖ := by rw [h5, norm_sub_rev]
      _ ≤ (Real.exp (2 * (3 * K / 2 ^ p)) - 1) * (Real.exp (2 * (2 * K)) * 1) := by
        refine (norm_twist_sub_le _ _ _).trans (mul_le_mul (by gcongr) ((norm_twist_le _ _ _).trans (by gcongr)) (norm_nonneg _) ?_)
        linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 * (3 * K / 2 ^ p))]
      _ ≤ 6 * K / 2 ^ p * Real.exp (6 * K) * (Real.exp (2 * (2 * K)) * 1) := by gcongr
      _ = _ := by rw [show 10 * K = 6 * K + 2 * (2 * K) by ring, Real.exp_add]; ring
  rw [h3, h4, ← Finset.sum_sub_distrib]
  calc _ ≤ ∑ s : Fin 2, 6 * K * Real.exp (10 * K) / 2 ^ p :=
        norm_sum_le_of_le _ fun s _ => (norm_submatrix_le _ Function.injective_id (fold_injective s)).trans h6
    _ = 12 * K * Real.exp (10 * K) / 2 ^ p := by rw [Fin.sum_univ_two]; ring
    _ ≤ _ := by gcongr; linarith

end Jacobi
