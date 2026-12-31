import Jacobi.Kernel
import Jacobi.Branch

open Polynomial Set Filter Topology

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The polynomials and the nodes are smooth functions of the parameters -/

lemma contDiff_coeff_P {n : WithTop ℕ∞} (k : ℕ) : ∀ i, ContDiff ℝ n fun q : ℝ × ℝ => (P k q.1 q.2).coeff i := by
  induction k with
  | zero => intro i; simp only [P]; fun_prop
  | succ k ih =>
    intro i
    have h (i : ℕ) : ContDiff ℝ n fun q : ℝ × ℝ => (P k (q.1 + 1) (q.2 + 1)).coeff i :=
      (ih i).comp (f := fun q : ℝ × ℝ => (q.1 + 1, q.2 + 1)) (by fun_prop)
    have h1 : ContDiff ℝ n fun q : ℝ × ℝ => (X * P k (q.1 + 1) (q.2 + 1)).coeff i := by
      rcases i with _ | i
      · simpa using contDiff_const
      · simpa only [coeff_X_mul] using h i
    have h2 : ContDiff ℝ n fun q : ℝ × ℝ => (X ^ 2 * derivative (P k (q.1 + 1) (q.2 + 1))).coeff i := by
      simp only [coeff_X_pow_mul', coeff_derivative]
      split_ifs <;> fun_prop
    simp only [P, D, sub_mul, add_mul, one_mul, coeff_C_mul, coeff_add, coeff_sub, mul_assoc, coeff_derivative]
    fun_prop

lemma contDiff_eval_P {n : WithTop ℕ∞} (k : ℕ) :
    ContDiff ℝ n fun q : (ℝ × ℝ) × ℝ => (P k q.1.1 q.1.2).eval q.2 := by
  simp only [fun q : (ℝ × ℝ) × ℝ => eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_P_le k q.1.1 q.1.2)) q.2]
  exact ContDiff.sum fun i _ =>
    ((contDiff_coeff_P k i).comp (f := fun q : (ℝ × ℝ) × ℝ => q.1) (by fun_prop)).mul (by fun_prop)

/-- By the implicit function theorem, the nodes are smooth functions of `(α, β)`. -/
lemma contDiffAt_θ (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => θ q.1 q.2 N j) (α, β) := by
  have key (j : Fin N) : ∃ ψ : ℝ × ℝ → ℝ, ContDiffAt ℝ 1 ψ (α, β) ∧ ψ (α, β) = x α β N j ∧
      ∀ᶠ q in 𝓝 (α, β), (P N q.1 q.2).eval (ψ q) = 0 := by
    have h1 : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => (P N q.1.1 q.1.2).eval q.2) ((α, β), x α β N j) :=
      (contDiff_eval_P N).contDiffAt
    have h2 := (h1.differentiableAt one_ne_zero).hasFDerivAt.comp (x α β N j)
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (α, β) (x α β N j))
    have h3 : (fderiv ℝ (fun q : (ℝ × ℝ) × ℝ => (P N q.1.1 q.1.2).eval q.2) ((α, β), x α β N j) ∘L
        .inr ℝ (ℝ × ℝ) ℝ).IsInvertible :=
      ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (.mk0 _ (derivative_P_node_ne hα hβ j)), by
        rw [h2.unique ((P N α β).hasDerivAt _).hasFDerivAt]; ext; simp⟩
    refine ⟨h1.implicitFunction one_ne_zero h3, h1.contDiffAt_implicitFunction one_ne_zero h3,
      h1.implicitFunction_apply_self one_ne_zero h3, ?_⟩
    filter_upwards [h1.eventually_apply_implicitFunction one_ne_zero h3] with q hq
    rw [hq, x, eval_P_node hα hβ j]
  choose ψ h1 h2 h3 using key
  have h4 : ∀ᶠ q in 𝓝 (α, β), -1 < q.1 ∧ -1 < q.2 ∧ ∀ j, ψ j q ∈ Ioo (-1 : ℝ) 1 := by
    refine (continuousAt_fst.eventually (lt_mem_nhds hα)).and
      ((continuousAt_snd.eventually (lt_mem_nhds hβ)).and (eventually_all.2 fun j => ?_))
    exact (h1 j).continuousAt.eventually (by rw [h2]; exact Ioo_mem_nhds (x_mem hα hβ j).1 (x_mem hα hβ j).2)
  have h5 : ∀ᶠ q in 𝓝 (α, β), ∀ i j, i < j → ψ j q < ψ i q := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    by_cases hij : i < j
    · refine ((h1 j).continuousAt.eventually_lt (h1 i).continuousAt ?_).mono fun q hq _ => hq
      rw [h2, h2]
      exact x_strictAnti hα hβ hij
    · exact .of_forall fun q h => absurd h hij
  have h6 : (fun q : ℝ × ℝ => θ q.1 q.2 N j) =ᶠ[𝓝 (α, β)] fun q => Real.arccos (ψ j q) := by
    filter_upwards [h4, h5, eventually_all.2 h3] with q ⟨hq1, hq2, hq3⟩ hq4 hq5
    have : IsNodes q.1 q.2 N fun j => Real.arccos (ψ j q) := by
      refine ⟨fun i j hij => ?_, fun j => ⟨⟨Real.arccos_pos.2 (hq3 j).2, Real.arccos_lt_pi.2 (hq3 j).1⟩, ?_⟩⟩
      · exact Real.strictAntiOn_arccos (Ioo_subset_Icc_self (hq3 _)) (Ioo_subset_Icc_self (hq3 _)) (hq4 i j hij)
      · rw [Real.cos_arccos (hq3 j).1.le (hq3 j).2.le, eval_p_eq_zero hq1 hq2, hq5 j]
    exact congrFun (this.eq hq1 hq2).symm j
  refine ContDiffAt.congr_of_eventuallyEq ?_ h6
  have h7 := x_mem hα hβ j
  refine ContDiffAt.comp (α, β) (g := Real.arccos) ?_ (h1 j)
  rw [h2]
  exact Real.contDiffAt_arccos h7.1.ne' h7.2.ne

end Jacobi
