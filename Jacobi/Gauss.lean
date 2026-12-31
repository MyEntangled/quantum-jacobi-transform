import Jacobi.Basic

open Polynomial Set MeasureTheory

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The Gauss nodes -/

lemma eval_p (hα : -1 < α) (hβ : -1 < β) (k : ℕ) (x : ℝ) :
    (p α β k).eval x = (P k α β).eval x / √(h α β k) := by
  rw [p_eq hα hβ, eval_C_mul]; ring

lemma eval_p_eq_zero (hα : -1 < α) (hβ : -1 < β) {k : ℕ} {x : ℝ} :
    (p α β k).eval x = 0 ↔ (P k α β).eval x = 0 := by
  rw [eval_p hα hβ, div_eq_zero_iff, or_iff_left (Real.sqrt_pos.2 (h_pos k hα hβ)).ne']

lemma cos_mem {t : ℝ} (ht : t ∈ Ioo 0 Real.pi) : Real.cos t ∈ Ioo (-1 : ℝ) 1 := by
  constructor
  · simpa using Real.strictAntiOn_cos (Ioo_subset_Icc_self ht) (right_mem_Icc.2 Real.pi_pos.le) ht.2
  · simpa using Real.strictAntiOn_cos (left_mem_Icc.2 Real.pi_pos.le) (Ioo_subset_Icc_self ht) ht.1

lemma isNodes_θ (hα : -1 < α) (hβ : -1 < β) (N : ℕ) : IsNodes α β N (θ α β N) := by
  refine Classical.epsilon_spec (p := IsNodes α β N)
    ⟨fun j => Real.arccos ((Z N α β).orderEmbOfFin (card_Z N hα hβ) j.rev), fun i j hij => ?_,
      fun j => ?_⟩
  all_goals have hZ := fun j => (mem_Z hα hβ).1 ((Z N α β).orderEmbOfFin_mem (card_Z N hα hβ) j)
  · exact Real.strictAntiOn_arccos (Ioo_subset_Icc_self (hZ _).2) (Ioo_subset_Icc_self (hZ _).2)
      ((OrderEmbedding.strictMono _) (Fin.rev_lt_rev.2 hij))
  · refine ⟨⟨Real.arccos_pos.2 (hZ _).2.2, Real.arccos_lt_pi.2 (hZ _).2.1⟩, ?_⟩
    rw [Real.cos_arccos (hZ _).2.1.le (hZ _).2.2.le, eval_p_eq_zero hα hβ]
    exact (hZ _).1

lemma θ_mem (hα : -1 < α) (hβ : -1 < β) (j : Fin N) : θ α β N j ∈ Ioo 0 Real.pi :=
  ((isNodes_θ hα hβ N).2 j).1

lemma eval_P_node (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    (P N α β).eval (Real.cos (θ α β N j)) = 0 :=
  (eval_p_eq_zero hα hβ).1 ((isNodes_θ hα hβ N).2 j).2

lemma IsNodes.cos_injective {t : Fin N → ℝ} (ht : IsNodes α β N t) :
    Function.Injective fun j => Real.cos (t j) := fun i j hij =>
  ht.1.injective (Real.injOn_cos (Ioo_subset_Icc_self (ht.2 i).1) (Ioo_subset_Icc_self (ht.2 j).1) hij)

lemma IsNodes.image (hα : -1 < α) (hβ : -1 < β) {t : Fin N → ℝ} (ht : IsNodes α β N t) :
    Finset.univ.image (fun j => Real.cos (t j)) = Z N α β := by
  refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact (mem_Z hα hβ).2 ⟨(eval_p_eq_zero hα hβ).1 (ht.2 j).2, cos_mem (ht.2 j).1⟩
  · rw [card_Z N hα hβ, Finset.card_image_of_injective _ ht.cos_injective]; simp

/-- Every zero is a node. -/
lemma IsNodes.exists_eq (hα : -1 < α) (hβ : -1 < β) {t : Fin N → ℝ} (ht : IsNodes α β N t) {s : ℝ}
    (hs : s ∈ Ioo 0 Real.pi) (h0 : (P N α β).eval (Real.cos s) = 0) : ∃ j, t j = s := by
  have := (mem_Z hα hβ).2 ⟨h0, cos_mem hs⟩
  rw [← ht.image hα hβ] at this
  obtain ⟨j, -, hj⟩ := Finset.mem_image.1 this
  exact ⟨j, Real.injOn_cos (Ioo_subset_Icc_self (ht.2 j).1) (Ioo_subset_Icc_self hs) hj⟩

/-- The list of the nodes is unique. -/
lemma IsNodes.eq (hα : -1 < α) (hβ : -1 < β) {t : Fin N → ℝ} (ht : IsNodes α β N t) :
    t = θ α β N := by
  refine (ht.1.range_inj_of_wellFoundedLT (isNodes_θ hα hβ N).1).1 ?_
  ext s
  constructor
  · rintro ⟨j, rfl⟩
    exact (isNodes_θ hα hβ N).exists_eq hα hβ (ht.2 j).1 ((eval_p_eq_zero hα hβ).1 (ht.2 j).2)
  · rintro ⟨j, rfl⟩
    exact ht.exists_eq hα hβ (θ_mem hα hβ j) (eval_P_node hα hβ j)

/-- `x_j = cos θ_j` -/
def x (α β : ℝ) (N : ℕ) (j : Fin N) : ℝ := Real.cos (θ α β N j)

lemma x_mem (hα : -1 < α) (hβ : -1 < β) (j : Fin N) : x α β N j ∈ Ioo (-1 : ℝ) 1 :=
  cos_mem (θ_mem hα hβ j)

lemma x_injective (hα : -1 < α) (hβ : -1 < β) : Function.Injective (x α β N) :=
  (isNodes_θ hα hβ N).cos_injective

lemma P_eq_nodal (hα : -1 < α) (hβ : -1 < β) (N : ℕ) :
    ∃ a > 0, P N α β = C a * Lagrange.nodal Finset.univ (x α β N) := by
  have ha := coeff_P_pos N hα hβ
  have h0 : P N α β ≠ 0 := fun h => ha.ne' (by simp [h])
  refine ⟨_, ha, eq_of_degree_sub_lt_of_eval_index_eq (s := Finset.univ)
    (x_injective (N := N) hα hβ).injOn ?_ fun j hj => ?_⟩
  · have hd : (P N α β).degree = N := by rw [degree_eq_natDegree h0, natDegree_P N hα hβ]
    rw [Finset.card_univ, Fintype.card_fin, ← hd]
    refine degree_sub_lt_left ?_ h0 ?_
    · rw [hd, degree_C_mul ha.ne', Lagrange.degree_nodal]; simp
    · rw [leadingCoeff_mul, leadingCoeff_C, Lagrange.nodal_monic.leadingCoeff, mul_one, leadingCoeff,
        natDegree_P N hα hβ]
  · rw [eval_C_mul, Lagrange.eval_nodal_at_node hj, mul_zero]; exact eval_P_node hα hβ j

/-! ### The Gauss weights -/

lemma Int_sum (hα : -1 < α) (hβ : -1 < β) {ι : Type*} (s : Finset ι) (f : ι → ℝ[X]) :
    Int α β (∑ i ∈ s, f i) = ∑ i ∈ s, Int α β (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Int_add hα hβ, ih]

lemma isWeights_lam (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) : IsWeights α β N (lam α β N) := by
  refine Classical.epsilon_spec (p := IsWeights α β N)
    ⟨fun j => Int α β (Lagrange.basis Finset.univ (x α β N) j), fun f hf => ?_⟩
  set n := Lagrange.nodal Finset.univ (x α β N) with hn
  have hm : n.Monic := Lagrange.nodal_monic
  have hdeg : n.natDegree = N := by rw [Lagrange.natDegree_nodal]; simp
  have h1 : Int α β (n * (f /ₘ n)) = 0 := by
    obtain ⟨a, ha, h⟩ := P_eq_nodal hα hβ N
    have : n * (f /ₘ n) = C a⁻¹ * (P N α β * (f /ₘ n)) := by
      rw [h, ← mul_assoc, ← mul_assoc, ← C_mul, inv_mul_cancel₀ ha.ne', C_1, one_mul]
    have hq : (f /ₘ n).natDegree < N := by rw [natDegree_divByMonic f hm, hdeg]; omega
    rw [this, Int_C_mul, Int_P_mul N hα hβ hq.le, coeff_eq_zero_of_natDegree_lt hq]; simp
  have h2 : f %ₘ n = ∑ j, C (f.eval (x α β N j)) * Lagrange.basis Finset.univ (x α β N) j := by
    rw [← Lagrange.interpolate_apply]
    refine Lagrange.eq_interpolate_of_eval_eq _ (x_injective hα hβ).injOn ?_ fun j hj => ?_
    · refine (degree_modByMonic_lt f hm).trans_eq ?_
      rw [Lagrange.degree_nodal]
    · conv_rhs => rw [← modByMonic_add_div f n]
      simp [hn, Lagrange.eval_nodal_at_node hj]
  change _ = Int α β f
  conv_rhs => rw [← modByMonic_add_div f n, Int_add hα hβ, h1, h2, Int_sum hα hβ, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [Int_C_mul, x, mul_comm]

/-- The Gauss weights are unique. -/
lemma IsWeights.eq (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) {l : Fin N → ℝ}
    (hl : IsWeights α β N l) : l = lam α β N := by
  ext j
  have hd : (Lagrange.basis Finset.univ (x α β N) j).natDegree ≤ 2 * N - 1 := by
    rw [Lagrange.natDegree_basis (x_injective hα hβ).injOn (Finset.mem_univ j)]; simp; omega
  have key : ∀ {l : Fin N → ℝ}, IsWeights α β N l →
      l j = Int α β (Lagrange.basis Finset.univ (x α β N) j) := fun {l} hl => by
    rw [Int, ← hl _ hd, Finset.sum_eq_single j]
    · rw [← x, Lagrange.eval_basis_self (x_injective hα hβ).injOn (Finset.mem_univ j), mul_one]
    · intro i _ hij
      rw [← x, Lagrange.eval_basis_of_ne hij.symm (Finset.mem_univ i), mul_zero]
    · simp
  rw [key hl, key (isWeights_lam hα hβ hN)]

/-- The matrix `p_k(x_j)`. -/
def W (α β : ℝ) (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := .of fun k j => (p α β k).eval (x α β N j)

lemma W_mul (hα : -1 < α) (hβ : -1 < β) :
    W α β N * (Matrix.diagonal (lam α β N) * (W α β N).transpose) = 1 := by
  ext k l
  have hd : (p α β k * p α β l).natDegree ≤ 2 * N - 1 := by
    refine (natDegree_mul_le_of_le ((isOrthonormal_p hα hβ).natDegree k).le
      ((isOrthonormal_p hα hβ).natDegree l).le).trans (by omega)
  have := (isWeights_lam hα hβ (by have := k.2; omega)) _ hd
  rw [← Int, (isOrthonormal_p hα hβ).Int_mul] at this
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [Matrix.diagonal_mul, W, x, Matrix.transpose_apply, Matrix.of_apply, ← Fin.val_inj]
  rw [← this]
  exact Finset.sum_congr rfl fun j _ => by rw [eval_mul]; ring

/-- `λ_j ∑_{k<N} p_k(x_j)² = 1` -/
lemma lam_mul_sum (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    lam α β N j * ∑ k : Fin N, (p α β k).eval (x α β N j) ^ 2 = 1 := by
  have := congr($(mul_eq_one_comm.1 (W_mul (N := N) hα hβ)) j j)
  rw [Matrix.one_apply_eq, Matrix.mul_apply] at this
  rw [← this, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by simp [Matrix.diagonal_mul, W]; ring

lemma lam_pos (hα : -1 < α) (hβ : -1 < β) (j : Fin N) : 0 < lam α β N j :=
  pos_of_mul_pos_left (by rw [lam_mul_sum hα hβ j]; exact one_pos)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma V_eq :
    V α β N = W α β N * Matrix.diagonal fun j => √(lam α β N j) := by
  ext k j; simp [V, W, x, mul_comm]

/-- The Jacobi transform is orthogonal. -/
theorem V_mul_transpose (hα : -1 < α) (hβ : -1 < β) : V α β N * (V α β N).transpose = 1 := by
  rw [V_eq, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.diagonal _), Matrix.diagonal_mul_diagonal, ← W_mul hα hβ]
  simp only [Real.mul_self_sqrt (lam_pos hα hβ _).le]

end Jacobi
