import Jacobi.Cosine
import Jacobi.Phase

open Set MeasureTheory Filter Topology Complex Metric Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### Continuity of a phase -/

/-- A continuous phase with positive cosine stays in `(-π/2, π/2)`. -/
lemma abs_lt_of_cos_pos {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f : X → ℝ}
    (hf : ContinuousOn f s) (hc : ∀ x ∈ s, 0 < Real.cos (f x)) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h0 : |f x₀| < Real.pi / 2) {x : X} (hx : x ∈ s) : |f x| < Real.pi / 2 := by
  by_contra! h
  obtain ⟨y, hy, h1 : |f y| = _⟩ := hs.intermediate_value hx₀ hx hf.abs ⟨h0.le, h⟩
  have := hc y hy
  rw [← Real.cos_abs, h1, Real.cos_pi_div_two] at this
  exact this.false

lemma eq_zero_of_exp_eq_one {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsPreconnected s) {f : X → ℝ}
    (hf : ContinuousOn f s) (hc : ∀ x ∈ s, exp (f x * I) = 1) {x₀ : X} (hx₀ : x₀ ∈ s)
    (h0 : f x₀ = 0) {x : X} (hx : x ∈ s) : f x = 0 := by
  have h1 (x) (hx : x ∈ s) : Real.cos (f x) = 1 := by simpa using congrArg re (hc x hx)
  have h2 : Real.sin (f x) = 0 := by simpa using congrArg im (hc x hx)
  have h3 := abs_lt.1 (abs_lt_of_cos_pos hs hf (fun x hx => by rw [h1 x hx]; exact one_pos) hx₀
    (by rw [h0, abs_zero]; exact Real.pi_div_two_pos) hx)
  have := Real.pi_pos
  exact (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1 h2

/-- A phase whose signal turns counterclockwise is strictly increasing. -/
lemma strictMonoOn_phase {U : ℝ → ℂ} {Ψ : ℝ → ℝ} {a b : ℝ} (hΨ : ContinuousOn Ψ (Ioo a b))
    (hU : ∀ t ∈ Ioo a b, U t = ‖U t‖ * exp (Ψ t * I))
    (hd : ∀ t ∈ Ioo a b, ∃ U', HasDerivAt U U' t ∧ 0 < (starRingEnd ℂ (U t) * U').im) :
    StrictMonoOn Ψ (Ioo a b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioo a b) hΨ fun t ht => ?_
  rw [interior_Ioo] at ht
  obtain ⟨U', h1, h2⟩ := hd t ht
  have h0 : U t ≠ 0 := fun h => by simp [h] at h2
  have h3 : HasDerivAt (fun s => (log (U s / U t)).im + Ψ t) (U' / U t).im t := by
    have := imCLM.hasFDerivAt.comp_hasDerivAt t ((h1.div_const (U t)).clog_real (by simp [h0]))
    simpa [h0] using this.add_const (Ψ t)
  have h4 : Ψ =ᶠ[𝓝 t] fun s => (log (U s / U t)).im + Ψ t := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2, h1.continuousAt.eventually_ne h0,
      (hΨ.continuousAt (Ioo_mem_nhds ht.1 ht.2)).eventually (ball_mem_nhds (Ψ t) Real.pi_pos)] with s hs h5 h6
    have h7 : U s / U t = (‖U s‖ / ‖U t‖ : ℝ) * exp ((Ψ s - Ψ t : ℝ) * I) := by
      rw [hU s hs, hU t ht, ofReal_sub, sub_mul, exp_sub]
      simp only [norm_mul, norm_real, norm_norm, norm_exp_ofReal_mul_I, mul_one]
      push_cast; field_simp
    rw [Real.dist_eq, abs_lt] at h6
    rw [log_im, h7, arg_ofReal_mul (div_pos (norm_pos_iff.2 h5) (norm_pos_iff.2 h0)), exp_mul_I,
      arg_cos_add_sin_mul_I ⟨h6.1, h6.2.le⟩]
    ring
  rw [(h3.congr_of_eventuallyEq h4).deriv, div_im, ← sub_div]
  refine div_pos ?_ (normSq_pos.2 h0)
  simpa [mul_comm, sub_eq_add_neg] using h2

/-! ### Continuity of the polynomials in the parameters -/

lemma continuous_coeff_P (k : ℕ) : ∀ i, Continuous fun q : ℝ × ℝ => (P k q.1 q.2).coeff i := by
  induction k with
  | zero => intro i; simp only [P]; fun_prop
  | succ k ih =>
    intro i
    have h (i : ℕ) : Continuous fun q : ℝ × ℝ => (P k (q.1 + 1) (q.2 + 1)).coeff i :=
      (ih i).comp (f := fun q : ℝ × ℝ => (q.1 + 1, q.2 + 1)) (by fun_prop)
    have h1 : Continuous fun q : ℝ × ℝ => (X * P k (q.1 + 1) (q.2 + 1)).coeff i := by
      rcases i with _ | i
      · simpa using continuous_const
      · simpa only [coeff_X_mul] using h i
    have h2 : Continuous fun q : ℝ × ℝ => (X ^ 2 * derivative (P k (q.1 + 1) (q.2 + 1))).coeff i := by
      simp only [coeff_X_pow_mul', coeff_derivative]
      split_ifs <;> fun_prop
    simp only [P, D, sub_mul, add_mul, one_mul, coeff_C_mul, coeff_add, coeff_sub, mul_assoc, coeff_derivative]
    fun_prop

lemma continuous_eval_P (k : ℕ) : Continuous fun q : ℝ × ℝ × ℝ => (P k q.1 q.2.1).eval q.2.2 := by
  simp only [fun q : ℝ × ℝ × ℝ => eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_P_le k q.1 q.2.1)) q.2.2]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_coeff_P k i).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop)).mul (by fun_prop)

lemma eval_one_P_succ (k : ℕ) (α β : ℝ) :
    (P (k + 1) α β).eval 1 = (α + 1) / (k + 1) * (P k (α + 1) (β + 1)).eval 1 := by
  simp only [P, D, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_pow, eval_one]
  field_simp; ring

lemma eval_one_P_pos (k : ℕ) : ∀ {α : ℝ}, -1 < α → ∀ β, 0 < (P k α β).eval 1 := by
  induction k with
  | zero => intros; simp [P]
  | succ k ih =>
    intro α hα β
    rw [eval_one_P_succ]
    have := ih (by linarith : -1 < α + 1) (β + 1)
    have : 0 < α + 1 := by linarith
    positivity

/-! ### The branch of `arg F_N` -/

/-- `φ` is the branch of `arg F_N(θ)` that is continuous in `(α, β, θ)` and vanishes at
`α = β = -1/2`. -/
structure IsArgF (N : ℕ) (φ : ℝ × ℝ × ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn φ Dom
  eq (p : ℝ × ℝ × ℝ) (hp : p ∈ Dom) : F p.1 p.2.1 N p.2.2 = ‖F p.1 p.2.1 N p.2.2‖ * exp (φ p * I)
  zero (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : φ (-1 / 2, -1 / 2, θ) = 0

lemma convex_Dom : Convex ℝ Dom := (convex_Ioi _).prod ((convex_Ioi _).prod (convex_Ioo _ _))

lemma isOpen_Dom : IsOpen Dom := isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioo)

lemma mem_Dom_neg_half {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) : (-1 / 2, -1 / 2, θ) ∈ Dom :=
  ⟨by norm_num, by norm_num, hθ⟩

/-- The branch exists. -/
lemma exists_isArgF (hN : 1 ≤ N) : ∃ φ, IsArgF N φ := by
  have hπ := Real.pi_pos
  have h0 : (-1 / 2, -1 / 2, Real.pi / 2) ∈ Dom := mem_Dom_neg_half ⟨by linarith, by linarith⟩
  have hsc : IsSimplyConnected Dom := by
    have := convex_Dom.contractibleSpace ⟨_, h0⟩
    exact SimplyConnectedSpace.ofContractible _
  have hG (p) (hp : p ∈ Dom) : F p.1 p.2.1 N p.2.2 = c p.1 p.2.1 N * G N p := F_eq_G hp.2.2 N
  obtain ⟨f, hf, hfG⟩ := exists_continuousOn_eqOn_exp_comp hsc isOpen_Dom
    (fun p hp => (continuousAt_G hp N).continuousWithinAt) (g := G N) (by
      rintro ⟨p, hp, h⟩
      exact F_ne_zero hp.1 hp.2.1 hp.2.2 hN (by rw [hG p hp, h, mul_zero]))
  -- the polar form that belongs to the logarithm `f`
  have h1 (p) (hp : p ∈ Dom) : F p.1 p.2.1 N p.2.2 = ‖F p.1 p.2.1 N p.2.2‖ * exp ((f p).im * I) := by
    have h2 : F p.1 p.2.1 N p.2.2 = (c p.1 p.2.1 N * Real.exp (f p).re : ℝ) * exp ((f p).im * I) := by
      rw [hG p hp, ← hfG hp, Function.comp, ofReal_mul, ofReal_exp, mul_assoc, ← exp_add, re_add_im]
    have h3 := c_pos hp.1 hp.2.1 N
    conv_rhs => rw [h2]
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    exact h2
  have h2 : exp ((f (-1 / 2, -1 / 2, Real.pi / 2)).im * I) = 1 := by
    have := h1 _ h0
    rwa [F_neg_half h0.2.2 hN, norm_one, ofReal_one, one_mul, eq_comm] at this
  have h3 (p) (hp : p ∈ Dom) : F p.1 p.2.1 N p.2.2 = ‖F p.1 p.2.1 N p.2.2‖ *
      exp (((f p).im - (f (-1 / 2, -1 / 2, Real.pi / 2)).im : ℝ) * I) := by
    rw [ofReal_sub, sub_mul, exp_sub, h2, div_one]
    exact h1 p hp
  have h4 : ContinuousOn (fun p => (f p).im - (f (-1 / 2, -1 / 2, Real.pi / 2)).im) Dom :=
    (continuous_im.comp_continuousOn hf).sub continuousOn_const
  refine ⟨_, h4, h3, fun θ hθ => ?_⟩
  refine eq_zero_of_exp_eq_one isPreconnected_Ioo (f := fun θ => (f (-1 / 2, -1 / 2, θ)).im - _)
    (h4.comp (f := fun θ : ℝ => ((-1 / 2 : ℝ), (-1 / 2 : ℝ), θ)) (by fun_prop) fun θ hθ => mem_Dom_neg_half hθ)
    (fun t ht => ?_) h0.2.2 (sub_self _) hθ
  have := h3 _ (mem_Dom_neg_half ht)
  rwa [F_neg_half ht hN, norm_one, ofReal_one, one_mul, eq_comm] at this

/-- The branch is unique. -/
lemma IsArgF.eqOn (hN : 1 ≤ N) {φ ψ : ℝ × ℝ × ℝ → ℝ} (hφ : IsArgF N φ) (hψ : IsArgF N ψ) : EqOn φ ψ Dom := by
  intro p hp
  have h0 := mem_Dom_neg_half hp.2.2
  refine sub_eq_zero.1 (eq_zero_of_exp_eq_one convex_Dom.isPreconnected
    (hφ.continuousOn.sub hψ.continuousOn) (fun q hq => ?_) h0 ?_ hp)
  · have h1 := (hφ.eq q hq).symm.trans (hψ.eq q hq)
    have h2 := F_ne_zero hq.1 hq.2.1 hq.2.2 hN
    rw [Pi.sub_apply, ofReal_sub, sub_mul, exp_sub, mul_left_cancel₀ (by simpa using h2) h1, div_self (exp_ne_zero _)]
  · rw [Pi.sub_apply, hφ.zero _ hp.2.2, hψ.zero _ hp.2.2, sub_zero]

/-- the branch of `arg F_N(θ)` of the manuscript -/
def argF (N : ℕ) : ℝ × ℝ × ℝ → ℝ := Classical.epsilon (IsArgF N)

lemma isArgF_argF (hN : 1 ≤ N) : IsArgF N (argF N) := Classical.epsilon_spec (exists_isArgF hN)

/-! ### The phase at the nodes -/

/-- the phase of the signal `e^{i(νθ - χ)} F_N(θ)` -/
def Φ (α β : ℝ) (N : ℕ) (θ : ℝ) : ℝ := ν α β N * θ + argF N (α, β, θ) - χ α

lemma U_polar (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    U α β N θ = ‖U α β N θ‖ * exp (Φ α β N θ * I) := by
  have h1 := (isArgF_argF hN).eq (α, β, θ) ⟨hα, hβ, hθ⟩
  simp only at h1
  rw [U, norm_mul, norm_exp_ofReal_mul_I, one_mul]
  conv_lhs => rw [h1]
  rw [mul_left_comm, ← exp_add]
  congr 2; rw [Φ]; push_cast; ring

lemma continuousOn_Φ (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) : ContinuousOn (Φ α β N) (Ioo 0 Real.pi) :=
  ((by fun_prop : Continuous fun θ => ν α β N * θ).continuousOn.add
    ((isArgF_argF hN).continuousOn.comp (f := fun θ : ℝ => (α, β, θ)) (by fun_prop)
      fun _ hθ => ⟨hα, hβ, hθ⟩)).sub continuousOn_const

lemma strictMonoOn_Φ (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) : StrictMonoOn (Φ α β N) (Ioo 0 Real.pi) :=
  strictMonoOn_phase (continuousOn_Φ hα hβ hN) (fun _ ht => U_polar hα hβ hN ht) fun t ht => by
    obtain ⟨U', h1, h2⟩ := exists_deriv_U hα hβ ht hN
    exact ⟨U', h1, h2 ▸ ν_pos hα hβ hN⟩

/-- The cosine of the phase has the sign of the polynomial. -/
lemma cos_Φ (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) :
    ∃ a > 0, Real.cos (Φ α β N θ) = a * (P N α β).eval (Real.cos θ) := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have hw := w_cos_pos (α := α) (β := β) hθ
  have hh := h_pos N hα hβ
  have hπ := Real.pi_pos
  have h1 : 0 < ‖U α β N θ‖ := norm_pos_iff.2 (U_ne_zero hα hβ hθ hN)
  have h2 := S_eq hα hβ hθ N
  rw [← U, U_polar hα hβ hN hθ, re_ofReal_mul, exp_ofReal_mul_I_re, S, eval_p hα hβ] at h2
  refine ⟨√(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) / (√(h α β N) * ‖U α β N θ‖), by positivity, ?_⟩
  generalize √(Real.pi / 2 * w α β (Real.cos θ) * Real.sin θ) = A at h2 ⊢
  have := Real.sqrt_pos.2 hh
  field_simp at h2 ⊢
  linarith

lemma cos_Φ_node (hα : -1 < α) (hβ : -1 < β) (j : Fin N) : Real.cos (Φ α β N (θ α β N j)) = 0 := by
  obtain ⟨a, -, ha⟩ := cos_Φ hα hβ j.pos (θ_mem hα hβ j)
  rw [ha, eval_P_node hα hβ, mul_zero]

lemma exists_node (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Ioo 0 Real.pi)
    (h : Real.cos (Φ α β N t) = 0) : ∃ j, θ α β N j = t := by
  obtain ⟨a, ha, h1⟩ := cos_Φ hα hβ hN ht
  rw [h, eq_comm, mul_eq_zero, or_iff_right ha.ne'] at h1
  exact (isNodes_θ hα hβ N).exists_eq hα hβ ht h1

/-- Near `θ = 0` the phase is small. -/
lemma exists_small_Φ (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) :
    ∃ s ∈ Ioo 0 Real.pi, s < t ∧ |Φ α β N s| < Real.pi / 2 := by
  have hπ := Real.pi_pos
  -- the segment from `(-1/2, -1/2)` to `(α, β)`
  let q : ℝ → ℝ × ℝ := fun s => (-1 / 2 + s * (α - -1 / 2), -1 / 2 + s * (β - -1 / 2))
  have hq (s) (hs : s ∈ Icc (0 : ℝ) 1) : -1 < (q s).1 ∧ -1 < (q s).2 :=
    ⟨(convex_Ioi (-1 : ℝ)).add_smul_sub_mem (x := -1 / 2) (by norm_num [mem_Ioi]) hα hs,
      (convex_Ioi (-1 : ℝ)).add_smul_sub_mem (x := -1 / 2) (by norm_num [mem_Ioi]) hβ hs⟩
  have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1, 0 < (P N (q s).1 (q s).2).eval (Real.cos t) := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
    have h2 : Continuous fun z : ℝ × ℝ => (P N (q z.2).1 (q z.2).2).eval (Real.cos z.1) :=
      (continuous_eval_P N).comp (f := fun z : ℝ × ℝ => ((q z.2).1, (q z.2).2, Real.cos z.1)) (by fun_prop)
    refine (h2.tendsto (0, s)).eventually_const_lt ?_
    simp only [Real.cos_zero]
    exact eval_one_P_pos N (hq s hs).1 _
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨s, h2, hs⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT
    (lt_min (lt_min hπ ht) (by positivity : 0 < Real.pi / (2 * N))))).exists
  simp only [lt_min_iff] at hs
  obtain ⟨hs0, ⟨hsπ, hst⟩, hsN⟩ := hs
  refine ⟨s, ⟨hs0, hsπ⟩, hst, ?_⟩
  -- the phase at the angle `s` along the segment
  have h3 : ContinuousOn (fun u => Φ (q u).1 (q u).2 N s) (Icc 0 1) := by
    refine (ContinuousOn.add (by unfold ν ρ; fun_prop) ((isArgF_argF hN).continuousOn.comp
      (f := fun u => ((q u).1, (q u).2, s)) (by fun_prop) fun u hu => ⟨(hq u hu).1, (hq u hu).2, hs0, hsπ⟩)).sub
      (by unfold χ; fun_prop)
  have h4 := abs_lt_of_cos_pos isPreconnected_Icc h3 (fun u hu => ?_) (left_mem_Icc.2 zero_le_one) ?_
    (right_mem_Icc.2 zero_le_one)
  · have h5 : q 1 = (α, β) := Prod.ext (by simp only [q]; ring) (by simp only [q]; ring)
    simpa only [h5] using h4
  · obtain ⟨a, ha, h5⟩ := cos_Φ (hq u hu).1 (hq u hu).2 hN ⟨hs0, hsπ⟩
    rw [h5]; exact mul_pos ha (h2 u hu)
  · have h5 : q 0 = (-1 / 2, -1 / 2) := Prod.ext (by simp [q]) (by simp [q])
    have h6 : Φ (-1 / 2) (-1 / 2) N s = N * s := by
      rw [Φ, (isArgF_argF hN).zero s ⟨hs0, hsπ⟩, ν, ρ, χ]; ring
    rw [lt_div_iff₀ (by positivity)] at hsN
    simp only [h5, h6]
    rw [abs_of_pos (by positivity)]; linarith

/-- If there is no node between `s` and the node `θ_j`, then the phase at `θ_j` is the next zero
of the cosine. -/
lemma Φ_next (hα : -1 < α) (hβ : -1 < β) (j : Fin N) {s : ℝ} (hs : s ∈ Ioo 0 Real.pi) (hsj : s < θ α β N j)
    (hno : ∀ i, s < θ α β N i → θ α β N j ≤ θ α β N i) {m : ℕ} (h1 : Real.pi * (m - 1 / 2) ≤ Φ α β N s)
    (h2 : Φ α β N s < Real.pi * (m + 1 / 2)) : Φ α β N (θ α β N j) = Real.pi * (m + 1 / 2) := by
  have hN : 1 ≤ N := j.pos
  have hj := θ_mem hα hβ j
  have hπ := Real.pi_pos
  have h3 := strictMonoOn_Φ hα hβ hN hs hj hsj
  obtain ⟨n, hn⟩ := Real.cos_eq_zero_iff.1 (cos_Φ_node hα hβ j)
  have h4 : (m : ℝ) ≤ n := by
    have : (m : ℝ) - 1 < n := by
      by_contra! h
      nlinarith
    exact_mod_cast Int.le_of_sub_one_lt (by exact_mod_cast this)
  have hsub : Icc s (θ α β N j) ⊆ Ioo 0 Real.pi := fun t ht => ⟨hs.1.trans_le ht.1, ht.2.trans_lt hj.2⟩
  obtain ⟨t, ht, h5⟩ := intermediate_value_Icc hsj.le ((continuousOn_Φ hα hβ hN).mono hsub)
    ⟨h2.le, by rw [hn]; nlinarith⟩
  obtain ⟨i, rfl⟩ := exists_node hα hβ hN (hsub ht)
    (by rw [h5]; exact Real.cos_eq_zero_iff.2 ⟨m, by push_cast; ring⟩)
  have h6 : s < θ α β N i := ht.1.lt_of_ne fun h => by rw [← h] at h5; exact h2.ne h5
  rw [← h5, le_antisymm (hno i h6) ht.2]

/-- The phase at the nodes. -/
lemma Φ_node (hα : -1 < α) (hβ : -1 < β) (j : Fin N) : Φ α β N (θ α β N j) = Real.pi * (j + 1 / 2) := by
  have hN : 1 ≤ N := j.pos
  have hmono := (isNodes_θ hα hβ N).1
  obtain ⟨j, hj⟩ := j
  induction j with
  | zero =>
    obtain ⟨s, hs, h1, h2⟩ := exists_small_Φ hα hβ hN (θ_mem hα hβ ⟨0, hj⟩).1
    rw [abs_lt] at h2
    refine Φ_next hα hβ ⟨0, hj⟩ hs h1 (fun i _ => hmono.monotone (Fin.mk_le_mk.2 (Nat.zero_le _))) (m := 0) ?_ ?_ <;>
    push_cast <;> linarith
  | succ j ih =>
    have h1 := ih (by omega)
    have hπ := Real.pi_pos
    refine Φ_next hα hβ ⟨j + 1, hj⟩ (θ_mem hα hβ ⟨j, by omega⟩) (hmono (Fin.mk_lt_mk.2 j.lt_succ_self))
      (fun i hi => hmono.monotone (Fin.mk_le_mk.2 (hmono.lt_iff_lt.1 hi))) (m := j + 1) ?_ ?_
    · rw [h1]; push_cast; apply le_of_eq; ring
    · rw [h1]; push_cast; nlinarith

/-- **Theorem 4 (b)** -/
theorem phase (hα : -1 < α) (hβ : -1 < β) (hN : 1 ≤ N) :
    (∀ t ∈ Ioo 0 Real.pi, F α β N t ≠ 0) ∧
    StrictMonoOn (fun t => ν α β N * t + argF N (α, β, t)) (Ioo 0 Real.pi) ∧
    ∀ j : Fin N, ∀ t ∈ Ioo 0 Real.pi,
      ν α β N * t + argF N (α, β, t) = Real.pi * (j + 1 / 2) + χ α ↔ t = θ α β N j := by
  have h1 := strictMonoOn_Φ hα hβ hN
  refine ⟨fun t ht => F_ne_zero hα hβ ht hN, fun s hs t ht hst => ?_, fun j t ht => ?_⟩
  · have := h1 hs ht hst
    simp only [Φ] at this ⊢; linarith
  · rw [← h1.injOn.eq_iff ht (θ_mem hα hβ j), Φ_node hα hβ, Φ, sub_eq_iff_eq_add]

end Jacobi
