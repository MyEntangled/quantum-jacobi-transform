import Jacobi.Phase

open Polynomial Set

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The differential equation -/

lemma D_C_mul (a : ℝ) (f : ℝ[X]) : D α β (C a * f) = C a * D α β f := by
  simp only [D, derivative_C_mul]; ring

lemma derivative_D (f : ℝ[X]) :
    derivative (D α β f) = D (α + 1) (β + 1) (derivative f) - C (α + β + 2) * f := by
  simp only [D, derivative_mul, derivative_add, derivative_sub, derivative_one, derivative_X_pow,
    derivative_C, derivative_X, C_add, C_sub, Nat.cast_ofNat]
  simp only [C_ofNat, C_1]
  ring

lemma D_P (k : ℕ) (α β : ℝ) :
    D α β (P k (α + 1) (β + 1)) = C (-(2 * ((k : ℝ) + 1))) * P (k + 1) α β := by
  rw [P, ← mul_assoc, ← C_mul, show -(2 * ((k : ℝ) + 1)) * (-1 / (2 * (k + 1))) = 1 by field_simp,
    C_1, one_mul]

lemma derivative_P (k : ℕ) (α β : ℝ) :
    derivative (P (k + 1) α β) = C ((k + α + β + 2) / 2) * P k (α + 1) (β + 1) := by
  induction k generalizing α β with
  | zero =>
    rw [show P (0 + 1) α β = C ((-1 : ℝ) / (2 * ((0 : ℕ) + 1))) * D α β 1 from rfl, derivative_C_mul, derivative_D]
    simp only [P, derivative_one, D, derivative_zero, mul_zero, add_zero, zero_sub, mul_one, ← C_neg, ← C_mul]
    congr 1; push_cast; ring
  | succ k ih =>
    rw [P, derivative_C_mul, derivative_D, ih, D_C_mul, D_P, ← mul_assoc, ← C_mul, ← sub_mul, ← C_sub,
      ← mul_assoc, ← C_mul]
    congr 2; push_cast; field_simp; ring

/-- The differential equation of the Jacobi polynomials. -/
lemma D_derivative_P (k : ℕ) (α β : ℝ) :
    D α β (derivative (P k α β)) = C (-((k : ℝ) * (k + α + β + 1))) * P k α β := by
  rcases k with _ | k
  · simp [P, D]
  · rw [derivative_P, D_C_mul, D_P, ← mul_assoc, ← C_mul]
    congr 2; push_cast; ring

/-! ### Derivatives at the nodes -/

lemma P_node (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    P N α β = (X - C (x α β N j)) * dq (x α β N j) (P N α β) := by
  conv_lhs => rw [dq_spec (x α β N j) (P N α β), x, eval_P_node hα hβ j]
  simp [x]

lemma dq_node (hα : -1 < α) (hβ : -1 < β) (i j : Fin N) :
    (dq (x α β N j) (P N α β)).eval (x α β N i) =
      if i = j then (derivative (P N α β)).eval (x α β N j) else 0 := by
  split_ifs with h
  · conv_rhs => rw [P_node hα hβ j]
    simp [h]
  · have h1 := congrArg (eval (x α β N i)) (P_node hα hβ j)
    rw [x, eval_P_node hα hβ i, ← x, eval_mul, eq_comm, mul_eq_zero] at h1
    refine h1.resolve_left ?_
    simpa [sub_eq_zero] using (x_injective hα hβ).ne h

/-- `λ_j P_N'(x_j)² (1 - x_j²)` does not depend on `j`. -/
lemma lam_mul_sq (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    lam α β N j * (derivative (P N α β)).eval (x α β N j) ^ 2 * (1 - x α β N j ^ 2) =
      2 * ν α β N * h α β N := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_add_of_le' (by have := j.2; omega)
  have hP := natDegree_P_le (m + 1) α β
  have hP' : (derivative (P (m + 1) α β)).natDegree ≤ m := (natDegree_derivative_le _).trans (by omega)
  set g := dq (x α β (m + 1) j) (P (m + 1) α β) with hg
  have hgm : g.natDegree ≤ m := natDegree_dq hP _
  set q := (1 - X ^ 2) * derivative (P (m + 1) α β) + C ((m : ℝ) + 1) * (X * P (m + 1) α β) with hq
  have hX : (1 - X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
  have hqm : q.natDegree ≤ m + 1 := by
    have h1 : q.natDegree ≤ m + 2 := (natDegree_add_le _ _).trans (max_le
      (natDegree_mul_le.trans (by omega)) ((natDegree_C_mul_le _ _).trans
        (natDegree_mul_le.trans (by rw [natDegree_X]; omega))))
    refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
    rcases (show m + 2 ≤ i from hi).eq_or_lt with rfl | hi
    · rw [hq, sub_mul, one_mul, coeff_add, coeff_sub, coeff_X_pow_mul, coeff_C_mul, coeff_X_mul,
        coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (by omega : _ < m + 2 + 1)]
      ring
    · exact coeff_eq_zero_of_natDegree_lt (h1.trans_lt hi)
  have hgq : g * q = D α β (g * P (m + 1) α β) +
      P (m + 1) α β * (C ((m : ℝ) + 1) * (X * g) - D α β g) := by rw [D_mul, hq]; ring
  have h1 : (C ((m : ℝ) + 1) * (X * g) - D α β g).natDegree ≤ m + 1 :=
    (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by rw [natDegree_X]; omega))) (natDegree_D_le hgm))
  have h2 := isWeights_lam hα hβ m.succ_pos (g * q) (natDegree_mul_le.trans (by omega))
  rw [← Int, hgq, Int_add hα hβ, Int_D hα hβ, Int_P_mul _ hα hβ h1, coeff_sub, coeff_C_mul, coeff_X_mul,
    coeff_D hgm, coeff_dq hP, ← hgq, Finset.sum_eq_single j] at h2
  · have h3 := Int_P_sq (m + 1) hα hβ
    rw [Int_P_mul _ hα hβ hP] at h3
    rw [← x, eval_mul, hg, dq_node hα hβ, ite_eq_left rfl, hq] at h2
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_pow, eval_X, eval_C] at h2
    rw [x, eval_P_node hα hβ j, ← x] at h2
    rw [← h3, show 2 * ν α β (m + 1 : ℕ) = 2 * m + α + β + 3 by rw [ν, ρ]; push_cast; ring]
    linear_combination h2
  · intro i _ hij
    rw [← x, eval_mul, hg, dq_node hα hβ, ite_eq_right hij, zero_mul, mul_zero]
  · simp

lemma x_strictAnti (hα : -1 < α) (hβ : -1 < β) : StrictAnti (x α β N) := fun i j hij =>
  Real.strictAntiOn_cos (Ioo_subset_Icc_self (θ_mem hα hβ i)) (Ioo_subset_Icc_self (θ_mem hα hβ j))
    ((isNodes_θ hα hβ N).1 hij)

/-- The sign of `P_N'` alternates at the nodes. -/
lemma derivative_P_node_pos (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    0 < (-1) ^ (j : ℕ) * (derivative (P N α β)).eval (x α β N j) := by
  have hx := x_strictAnti (N := N) hα hβ
  obtain ⟨a, ha, h⟩ := P_eq_nodal hα hβ N
  have h1 : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by ext i; simp [lt_or_lt_iff_ne]
  have h2 : (-1 : ℝ) ^ (j : ℕ) = ∏ _i ∈ Finset.Iio j, (-1) := by simp
  rw [h, derivative_C_mul, eval_C_mul, Lagrange.eval_nodal_derivative_eval_node_eq (Finset.mem_univ j),
    Lagrange.eval_nodal, h1, Finset.prod_union (Finset.disjoint_left.2 fun i hi hi' => by
      simp at hi hi'; exact hi.asymm hi'), h2, mul_left_comm, ← mul_assoc (∏ _i ∈ _, _), ← Finset.prod_mul_distrib]
  refine mul_pos ha (mul_pos (Finset.prod_pos fun i hi => ?_) (Finset.prod_pos fun i hi => ?_))
  · linarith [hx (Finset.mem_Iio.1 hi)]
  · linarith [hx (Finset.mem_Ioi.1 hi)]

lemma derivative_P_node_ne (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    (derivative (P N α β)).eval (x α β N j) ≠ 0 := fun h => by
  simpa [h] using derivative_P_node_pos hα hβ j

/-- `√λ_j P_N'(x_j) sin θ_j = ± const` with alternating signs. -/
lemma sqrt_lam_mul (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    √(lam α β N j) * (derivative (P N α β)).eval (x α β N j) * Real.sin (θ α β N j) =
      (-1) ^ (j : ℕ) * √(2 * ν α β N * h α β N) := by
  have h1 := derivative_P_node_pos hα hβ j
  have h2 := Real.sin_pos_of_mem_Ioo (θ_mem hα hβ j)
  have h3 : ((-1 : ℝ) ^ (j : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h4 : √(2 * ν α β N * h α β N) = √(lam α β N j) *
      ((-1) ^ (j : ℕ) * (derivative (P N α β)).eval (x α β N j)) * Real.sin (θ α β N j) := by
    rw [← lam_mul_sq hα hβ j, ← Real.sqrt_sq (by positivity : 0 ≤ √(lam α β N j) * _ * _), mul_pow, mul_pow,
      mul_pow, Real.sq_sqrt (lam_pos hα hβ j).le, h3, one_mul, Real.sin_sq, x]
  rw [h4]; linear_combination -√(lam α β N j) * (derivative (P N α β)).eval (x α β N j) *
    Real.sin (θ α β N j) * h3

lemma lam_mul_sum' (hα : -1 < α) (hβ : -1 < β) (i j : Fin N) :
    lam α β N i * ∑ k : Fin N, (p α β k).eval (x α β N i) * (p α β k).eval (x α β N j) =
      if i = j then 1 else 0 := by
  have := congr($(mul_eq_one_comm.1 (W_mul (N := N) hα hβ)) i j)
  rw [Matrix.one_apply, Matrix.mul_apply] at this
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [Matrix.diagonal_mul, W]; ring

/-- The derivative of the kernel `∑ p_k(x_i) p_k(y)` at another node. -/
lemma sum_mul_derivative (hα : -1 < α) (hβ : -1 < β) {i j : Fin N} (hij : i ≠ j) :
    lam α β N i * (derivative (P N α β)).eval (x α β N i) * (x α β N j - x α β N i) *
      ∑ k : Fin N, (p α β k).eval (x α β N i) * (derivative (p α β k)).eval (x α β N j) =
        (derivative (P N α β)).eval (x α β N j) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := Nat.exists_eq_add_of_le' (by have := j.2; omega)
  have hP := natDegree_P_le (m + 1) α β
  have hd {f : ℝ[X]} (hf : f.natDegree ≤ m) : f.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hf).trans_lt (by exact_mod_cast m.lt_succ_self)
  have h1 : C (lam α β (m + 1) i * (derivative (P (m + 1) α β)).eval (x α β (m + 1) i)) *
      ∑ k : Fin (m + 1), C ((p α β k).eval (x α β (m + 1) i)) * p α β k =
        dq (x α β (m + 1) i) (P (m + 1) α β) := by
    refine eq_of_degrees_lt_of_eval_index_eq (s := Finset.univ) (v := x α β (m + 1))
      (x_injective hα hβ).injOn (hd ?_) (hd (natDegree_dq hP _)) fun l _ => ?_
    · refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k _ => ?_)
      exact (natDegree_C_mul_le _ _).trans (by rw [(isOrthonormal_p hα hβ).natDegree]; omega)
    · rw [dq_node hα hβ, eval_C_mul, eval_finsetSum, mul_right_comm]
      simp only [eval_C_mul]
      rw [lam_mul_sum' hα hβ]
      rcases eq_or_ne i l with rfl | h
      · simp
      · simp [h, h.symm]
  have h2 := congrArg (fun f => (derivative f).eval (x α β (m + 1) j)) h1
  have h3 := congrArg (fun f => (derivative f).eval (x α β (m + 1) j)) (P_node hα hβ i)
  simp only [derivative_C_mul, derivative_sum, eval_C_mul, eval_finsetSum] at h2
  simp only [derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul, eval_add, eval_mul,
    eval_sub, eval_X, eval_C, dq_node hα hβ, ite_eq_right hij.symm, zero_add] at h3
  rw [h3, ← h2]; ring

end Jacobi
