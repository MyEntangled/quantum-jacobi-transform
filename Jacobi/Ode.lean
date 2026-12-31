import Mathlib

/-! # Linear differential equations with finitely many jumps -/

open Set MeasureTheory Filter Topology intervalIntegral

noncomputable section

namespace Jacobi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Let `A` be bounded on `S ⊆ (0, 1)` and continuous there, and let `(0, 1) \ S` be finite. Then
`u' = A u` on `S` has a continuous solution for every initial value. -/
theorem exists_linear_ode {A : ℝ → E →L[ℝ] E} {S T : Set ℝ} (hT : T.Finite) (hS : S = Ioo 0 1 \ T) {K : ℝ}
    (hK : ∀ s ∈ S, ‖A s‖ ≤ K) (hA : ContinuousOn A S) (u₀ : E) :
    ∃ u : ℝ → E, Continuous u ∧ u 0 = u₀ ∧ ∀ s ∈ S, HasDerivAt u (A s (u s)) s := by
  wlog hK0 : 0 < K generalizing K
  · exact this (K := max K 1) (fun s hs => (hK s hs).trans (le_max_left _ _)) (by positivity)
  have hSo : IsOpen S := hS ▸ isOpen_Ioo.sdiff hT.isClosed
  let g (v : C(Icc (0 : ℝ) 1, E)) : ℝ → E :=
    S.indicator fun s => Real.exp (2 * K * s) • A s (IccExtend zero_le_one v s)
  have hv (v : C(Icc (0 : ℝ) 1, E)) : Continuous (IccExtend zero_le_one v) := v.continuous.Icc_extend'
  have hg (v) (s) (hs : s ∈ S) : ContinuousAt (g v) s := by
    refine ContinuousAt.congr ?_ ((eqOn_indicator (s := S)).symm.eventuallyEq_of_mem (hSo.mem_nhds hs))
    exact (Continuous.continuousAt (by fun_prop)).smul
      ((hA.continuousAt (hSo.mem_nhds hs)).clm_apply (hv v).continuousAt)
  have hgn (v w) (s : ℝ) : ‖g v s - g w s‖ ≤ Real.exp (2 * K * s) * (K * dist v w) := by
    by_cases hs : s ∈ S
    · simp only [g, indicator_of_mem hs, ← smul_sub, ← map_sub, norm_smul, Real.norm_eq_abs, Real.abs_exp]
      refine mul_le_mul_of_nonneg_left (((A s).le_opNorm _).trans (mul_le_mul (hK s hs) ?_ (norm_nonneg _) hK0.le))
        (Real.exp_pos _).le
      rw [← dist_eq_norm]; exact ContinuousMap.dist_apply_le_dist _
    · simp only [g, indicator_of_notMem hs, sub_self, norm_zero]; positivity
  have hgm (v) : AEStronglyMeasurable (g v) := by
    refine (aestronglyMeasurable_indicator_iff hSo.measurableSet).2 (ContinuousOn.aestronglyMeasurable ?_ hSo.measurableSet)
    exact (Continuous.continuousOn (by fun_prop)).smul (hA.clm_apply (hv v).continuousOn)
  have hgi (v) (a b : ℝ) : IntervalIntegrable (g v) volume a b := by
    refine IntervalIntegrable.mono_fun' (g := fun s => Real.exp (2 * K * s) * (K * dist v 0))
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hgm v).restrict (.of_forall fun s => ?_)
    have h0 : g 0 s = 0 := indicator_apply_eq_zero.2 fun _ => by change _ • A s 0 = 0; simp
    simpa [h0] using hgn v 0 s
  let F (v : C(Icc (0 : ℝ) 1, E)) : C(Icc (0 : ℝ) 1, E) :=
    ⟨fun t => Real.exp (-(2 * K * t)) • (u₀ + ∫ s in (0 : ℝ)..t, g v s), by
      have := continuous_primitive (hgi v) 0
      fun_prop⟩
  have hF : ContractingWith (1 / 2) F := by
    refine ⟨by norm_num, .of_dist_le_mul fun v w => (ContinuousMap.dist_le (by positivity)).2 fun ⟨t, ht⟩ => ?_⟩
    have h1 : ‖∫ s in (0 : ℝ)..t, (g v s - g w s)‖ ≤ (Real.exp (2 * K * t) - 1) / 2 * dist v w := by
      refine (norm_integral_le_of_norm_le ht.1 (.of_forall fun s _ => hgn v w s)
        (Continuous.intervalIntegrable (by fun_prop) _ _)).trans_eq ?_
      rw [integral_eq_sub_of_hasDerivAt (f := fun s => Real.exp (2 * K * s) / 2 * dist v w) (fun s _ => ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      · simp; ring
      · exact (((((hasDerivAt_id s).const_mul (2 * K)).exp.div_const 2).mul_const _)).congr_deriv (by simp; ring)
    simp only [F, ContinuousMap.coe_mk]
    rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, ← integral_sub (hgi v _ _) (hgi w _ _), norm_smul,
      Real.norm_eq_abs, Real.abs_exp, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)]
    refine h1.trans ?_
    push_cast
    nlinarith [dist_nonneg (x := v) (y := w)]
  obtain ⟨v, hv0, -⟩ := hF.exists_fixedPoint 0 (edist_ne_top _ _)
  have h1 (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : u₀ + ∫ s in (0 : ℝ)..t, g v s =
      Real.exp (2 * K * t) • IccExtend zero_le_one v t := by
    rw [IccExtend_of_mem _ _ ht]
    conv_rhs => rw [← hv0]
    simp only [F, ContinuousMap.coe_mk, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
  refine ⟨fun t => u₀ + ∫ s in (0 : ℝ)..t, g v s, continuous_const.add (continuous_primitive (hgi v) 0),
    by simp, fun s hs => ?_⟩
  have h2 := (integral_hasDerivAt_right (hgi v 0 s) ((hgm v).stronglyMeasurableAtFilter) (hg v s hs)).const_add u₀
  refine h2.congr_deriv ?_
  dsimp only
  rw [h1 s (Ioo_subset_Icc_self (hS ▸ hs).1), map_smul]
  exact indicator_of_mem hs _

end Jacobi
