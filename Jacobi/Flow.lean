import Jacobi.Product
import Jacobi.Ode

open Polynomial Set Filter Topology Matrix

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The start of the path -/

/-- the discrete cosine transform -/
def cosineTransform (N : ℕ) : Matrix (Fin N) (Fin N) ℝ := .of fun k j =>
  if (k : ℕ) = 0 then 1 / √N else √(2 / N) * Real.cos (Real.pi * k * (j + 1 / 2) / N)

lemma V_neg_half (hN : 1 ≤ N) : V (-1 / 2) (-1 / 2) N = cosineTransform N := by
  have hα : (-1 : ℝ) < -1 / 2 := by norm_num
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hρ : ρ (-1 / 2) (-1 / 2) = 0 := by norm_num [ρ]
  have hχ : χ (-1 / 2) = 0 := by norm_num [χ]
  ext k j
  have hj := θ_mem hα hα j
  have h1 : (N : ℝ) * Jacobi.θ (-1 / 2) (-1 / 2) N j = Real.pi * (j + 1 / 2) := by
    have := ((phase hα hα hN).2.2 j _ hj).2 rfl
    rwa [(isArgF_argF hN).zero _ hj, ν, hρ, hχ, add_zero, add_zero, add_zero] at this
  rw [V_eq_S hα hα, F_neg_half hj hN, ν, hρ, add_zero, norm_one, mul_one, cosineTransform, of_apply]
  generalize Jacobi.θ (-1 / 2) (-1 / 2) N j = t at *
  split_ifs with hk
  · have h2 : w (-1 / 2) (-1 / 2) (Real.cos t) * Real.sin t = 1 := by
      have hs := Real.sin_pos_of_mem_Ioo hj
      have hc := cos_mem hj
      rw [w, ← Real.mul_rpow (by linarith [hc.2]) (by linarith [hc.1]),
        show (1 - Real.cos t) * (1 + Real.cos t) = Real.sin t ^ 2 by rw [Real.sin_sq]; ring,
        ← Real.rpow_natCast_mul hs.le]
      norm_num
      rw [Real.rpow_neg_one, inv_mul_cancel₀ hs.ne']
    have h3 : h (-1 / 2) (-1 / 2) 0 = Real.pi := by
      simp only [h, hρ, Nat.cast_zero, Nat.factorial_zero, ite_true]
      norm_num [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
    have hπ := Real.sqrt_pos.2 Real.pi_pos
    rw [hk, S, mul_assoc, h2, eval_p hα hα, h3, P, eval_one, mul_one, Real.sqrt_div Real.pi_pos.le,
      Real.sqrt_div two_pos.le]
    field_simp
  · rw [S_eq hα hα hj, F_neg_half hj (Nat.one_le_iff_ne_zero.2 hk), ν, hρ, hχ, mul_one, Complex.exp_ofReal_mul_I_re]
    congr 2
    field_simp
    linear_combination (2 * k : ℝ) * h1

/-! ### Continuity in the parameters -/

lemma continuousAt_eval_p (hα : -1 < α) (hβ : -1 < β) (k : ℕ) {y : ℝ × ℝ → ℝ} (hy : ContinuousAt y (α, β)) :
    ContinuousAt (fun q : ℝ × ℝ => (p q.1 q.2 k).eval (y q)) (α, β) := by
  have h1 : (fun q : ℝ × ℝ => (p q.1 q.2 k).eval (y q)) =ᶠ[𝓝 (α, β)]
      fun q => (P k q.1 q.2).eval (y q) / √(h q.1 q.2 k) := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hα), continuousAt_snd.eventually (lt_mem_nhds hβ)]
      with q h1 h2 using eval_p h1 h2 k _
  refine ContinuousAt.congr (.div ?_ (differentiableAt_h hα hβ k).continuousAt.sqrt
    (Real.sqrt_pos.2 (h_pos k hα hβ)).ne') h1.symm
  exact ((contDiff_eval_P (n := 0) k).continuous.continuousAt (x := ((α, β), y (α, β)))).comp
    (f := fun q => (q, y q)) (continuousAt_id.prodMk hy)

lemma continuousAt_V (hα : -1 < α) (hβ : -1 < β) : ContinuousAt (fun q : ℝ × ℝ => V q.1 q.2 N) (α, β) := by
  have hx (j : Fin N) : ContinuousAt (fun q : ℝ × ℝ => x q.1 q.2 N j) (α, β) :=
    Real.continuous_cos.continuousAt.comp (contDiffAt_θ hα hβ j).continuousAt
  have hl (j : Fin N) : ContinuousAt (fun q : ℝ × ℝ => lam q.1 q.2 N j) (α, β) := by
    have h1 : (fun q : ℝ × ℝ => lam q.1 q.2 N j) =ᶠ[𝓝 (α, β)]
        fun q => (∑ k : Fin N, (p q.1 q.2 k).eval (x q.1 q.2 N j) ^ 2)⁻¹ := by
      filter_upwards [continuousAt_fst.eventually (lt_mem_nhds hα), continuousAt_snd.eventually (lt_mem_nhds hβ)]
        with q h1 h2 using eq_inv_of_mul_eq_one_left (lam_mul_sum h1 h2 j)
    refine ContinuousAt.congr (.inv₀ ?_ (right_ne_zero_of_mul_eq_one (lam_mul_sum hα hβ j))) h1.symm
    exact tendsto_finsetSum _ fun k _ => (continuousAt_eval_p hα hβ k (hx j)).pow 2
  exact continuousAt_pi.2 fun k => continuousAt_pi.2 fun j => (hl j).sqrt.mul (continuousAt_eval_p hα hβ k (hx j))

/-! ### Paths and flows -/

/-- `s ↦ (a s, b s)` with `0 ≤ s ≤ 1` is a continuous and piecewise smooth path in `(-1, ∞)²` that starts
at `(-1/2, -1/2)`. We only need that it has one continuous derivative on each of its closed pieces. -/
structure IsPath (a b : ℝ → ℝ) : Prop where
  mem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : -1 < a s ∧ -1 < b s
  start : a 0 = -1 / 2 ∧ b 0 = -1 / 2
  continuousOn : ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1)
  smooth : ∃ (m : ℕ) (t : ℕ → ℝ), Monotone t ∧ t 0 = 0 ∧ t m = 1 ∧
    ∀ i < m, ContDiffOn ℝ 1 a (Icc (t i) (t (i + 1))) ∧ ContDiffOn ℝ 1 b (Icc (t i) (t (i + 1)))

/-- `U` is the continuous solution of `U' = Φ s U` on `[0, 1]` with `U 0 = 1`. We exempt finitely many
points, because the path has corners. -/
structure IsFlow (Φ : ℝ → Matrix (Fin N) (Fin N) ℝ → Matrix (Fin N) (Fin N) ℝ)
    (U : ℝ → Matrix (Fin N) (Fin N) ℝ) : Prop where
  continuousOn : ContinuousOn U (Icc 0 1)
  zero : U 0 = 1
  hasDerivAt : ∃ T : Set ℝ, T.Finite ∧ ∀ s ∈ Ioo 0 1 \ T, HasDerivAt U (Φ s (U s)) s

lemma hasDerivAt_mul {A B : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' B' : Matrix (Fin N) (Fin N) ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) (hB : HasDerivAt B B' s) :
    HasDerivAt (fun t => A t * B t) (A' * B s + A s * B') s := by
  refine hasDerivAt_matrix.2 fun i j => ?_
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_matrix.1 hA i k).fun_mul (hasDerivAt_matrix.1 hB k j)

lemma hasDerivAt_transpose {A : ℝ → Matrix (Fin N) (Fin N) ℝ} {A' : Matrix (Fin N) (Fin N) ℝ} {s : ℝ}
    (hA : HasDerivAt A A' s) : HasDerivAt (fun t => (A t)ᵀ) A'ᵀ s :=
  hasDerivAt_matrix.2 fun i j => hasDerivAt_matrix.1 hA j i

/-- A continuous function with zero derivative up to finitely many points is constant. -/
lemma eq_of_hasDerivAt_zero {A : ℝ → Matrix (Fin N) (Fin N) ℝ} (hA : ContinuousOn A (Icc 0 1)) {T : Set ℝ}
    (hT : T.Finite) (h : ∀ s ∈ Ioo 0 1 \ T, HasDerivAt A 0 s) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : A s = A 0 := by
  ext i j
  have h1 := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le (fun t => A t i j) (fun _ => 0) hs.1
    hT.countable (((continuousOn_pi.1 (continuousOn_pi.1 hA i)) j).mono (Icc_subset_Icc_right hs.2))
    (fun t ht => hasDerivAt_matrix.1 (h t ⟨⟨ht.1.1, ht.1.2.trans_le hs.2⟩, ht.2⟩) i j) (by simp)
  rw [intervalIntegral.integral_zero] at h1
  exact sub_eq_zero.1 h1.symm

lemma transpose_mul_cosineTransform (hN : 1 ≤ N) : (cosineTransform N)ᵀ * cosineTransform N = 1 := by
  rw [← V_neg_half hN]
  exact mul_eq_one_comm.1 (V_mul_transpose (by norm_num) (by norm_num))

/-- Away from its corners, a path has bounded and continuous velocities. -/
lemma exists_bound_deriv {f : ℝ → ℝ} {m : ℕ} {t : ℕ → ℝ} (ht : Monotone t)
    (hf : ∀ i < m, ContDiffOn ℝ 1 f (Icc (t i) (t (i + 1)))) :
    ∃ K, ∀ s ∈ Ioo (t 0) (t m) \ t '' Iic m, ContDiffAt ℝ 1 f s ∧ |deriv f s| ≤ K := by
  have h1 (i : ℕ) : ∃ K, i < m → ∀ s ∈ Ioo (t i) (t (i + 1)), |deriv f s| ≤ K := by
    by_cases hi : i < m
    · rcases (ht i.le_succ).eq_or_lt with h | h
      · exact ⟨0, fun _ s hs => by simp [h] at hs⟩
      obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
        ((hf i hi).continuousOn_derivWithin (uniqueDiffOn_Icc h) le_rfl)
      exact ⟨K, fun _ s hs => by
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]; exact hK s (Ioo_subset_Icc_self hs)⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose K hK using h1
  refine ⟨∑ i ∈ Finset.range m, |K i|, fun s ⟨hs, hs'⟩ => ?_⟩
  have h2 : s ∈ ⋃ i ∈ Ico 0 m, Ioc (t i) (t (i + 1)) :=
    (ht.biUnion_Ico_Ioc_map_succ 0 m).ge (Ioo_subset_Ioc_self hs)
  simp only [mem_iUnion] at h2
  obtain ⟨i, hi, h3⟩ := h2
  have h4 : s ∈ Ioo (t i) (t (i + 1)) := ⟨h3.1, h3.2.lt_of_ne fun h => hs' ⟨i + 1, hi.2, h.symm⟩⟩
  refine ⟨(hf i hi.2).contDiffAt (Icc_mem_nhds h4.1 h4.2), (hK i hi.2 s h4).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun i => |K i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 hi.2)

lemma continuousAt_deriv {f : ℝ → ℝ} {s : ℝ} (hf : ContDiffAt ℝ 1 f s) : ContinuousAt (deriv f) s :=
  (hf.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

/-- the generator of the degree flow as a function of `(α', β', α, β)` -/
def GdegFun (N : ℕ) (q : ℝ × ℝ × ℝ × ℝ) : Matrix (Fin N) (Fin N) ℝ := .of fun k l =>
  if l < k then gdeg q.1 q.2.1 q.2.2.1 q.2.2.2 k l else if k < l then -gdeg q.1 q.2.1 q.2.2.1 q.2.2.2 l k else 0

lemma continuousAt_GdegFun {u v : ℝ} (hα : -1 < α) (hβ : -1 < β) : ContinuousAt (GdegFun N) (u, v, α, β) := by
  have h1 (k : ℕ) : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => (p q.2.2.1 q.2.2.2 k).eval 1) (u, v, α, β) :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => (p q.1 q.2 k).eval 1)
      (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.2.2.1, q.2.2.2)) (continuousAt_eval_p hα hβ k continuousAt_const) (by fun_prop)
  have h2 (k : ℕ) : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => (p q.2.2.2 q.2.2.1 k).eval 1) (u, v, α, β) :=
    ContinuousAt.comp (g := fun q : ℝ × ℝ => (p q.1 q.2 k).eval 1)
      (f := fun q : ℝ × ℝ × ℝ × ℝ => (q.2.2.2, q.2.2.1)) (continuousAt_eval_p hβ hα k continuousAt_const) (by fun_prop)
  have h3 {k l : ℕ} (hl : l < k) :
      ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => gdeg q.1 q.2.1 q.2.2.1 q.2.2.2 k l) (u, v, α, β) := by
    have h4 {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) : (p α β k).eval 1 ≠ 0 := by
      rw [eval_p hα hβ]
      exact (div_pos (eval_one_P_pos k hα β) (Real.sqrt_pos.2 (h_pos k hα hβ))).ne'
    have h5 : (k : ℝ) + l + 2 * ((α + β + 1) / 2) ≠ 0 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have := l.cast_nonneg (α := ℝ)
      linarith
    have h6 : ContinuousAt (fun q : ℝ × ℝ × ℝ × ℝ => (k : ℝ) + l + 2 * ((q.2.2.1 + q.2.2.2 + 1) / 2)) (u, v, α, β) := by
      fun_prop
    exact (continuousAt_const.mul ((continuousAt_fst.mul ((h1 l).div (h1 k) (h4 hα hβ))).add
      ((continuousAt_const.mul (continuousAt_fst.comp continuousAt_snd)).mul ((h2 l).div (h2 k) (h4 hβ hα))))).mul
        (continuousAt_const.add (continuousAt_const.div h6 h5))
  refine continuousAt_pi.2 fun k => continuousAt_pi.2 fun l => ?_
  simp only [GdegFun, of_apply]
  split_ifs with h h
  exacts [h3 h, (h3 h).neg, continuousAt_const]

open scoped Matrix.Norms.Operator in
/-- The degree flow exists. -/
lemma exists_isFlow_Gdeg {a b : ℝ → ℝ} (h : IsPath a b) : ∃ U, IsFlow (fun s U => Gdeg a b N s * U) U := by
  obtain ⟨m, t, ht, ht0, ht1, hab⟩ := h.smooth
  obtain ⟨K₁, hK₁⟩ := exists_bound_deriv ht fun i hi => (hab i hi).1
  obtain ⟨K₂, hK₂⟩ := exists_bound_deriv ht fun i hi => (hab i hi).2
  rw [ht0, ht1] at hK₁ hK₂
  have hT : (t '' Iic m).Finite := (finite_Iic m).image t
  generalize t '' Iic m = T at *
  have hm (s) (hs : s ∈ Ioo 0 1 \ T) := h.mem s (Ioo_subset_Icc_self hs.1)
  have hc : IsCompact (Icc (-K₁) K₁ ×ˢ Icc (-K₂) K₂ ×ˢ ((fun s => (a s, b s)) '' Icc 0 1)) :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.image_of_continuousOn
      (h.continuousOn.1.prodMk h.continuousOn.2)))
  have hc' : ContinuousOn (GdegFun N) (Icc (-K₁) K₁ ×ˢ Icc (-K₂) K₂ ×ˢ ((fun s => (a s, b s)) '' Icc 0 1)) := by
    rintro ⟨u, v, q⟩ ⟨_, _, s, hs, rfl⟩
    exact (continuousAt_GdegFun (h.mem s hs).1 (h.mem s hs).2).continuousWithinAt
  obtain ⟨K, hK⟩ := hc.exists_bound_of_continuousOn hc'
  have hG (s) (hs : s ∈ Ioo 0 1 \ T) : ContinuousAt (Gdeg a b N) s :=
    ContinuousAt.comp (g := GdegFun N) (f := fun s => (deriv a s, deriv b s, a s, b s))
      (continuousAt_GdegFun (hm s hs).1 (hm s hs).2)
      ((continuousAt_deriv (hK₁ s hs).1).prodMk ((continuousAt_deriv (hK₂ s hs).1).prodMk
        ((hK₁ s hs).1.continuousAt.prodMk (hK₂ s hs).1.continuousAt)))
  let A (s : ℝ) := ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ) (Gdeg a b N s)
  have h1 (s) (hs : s ∈ Ioo 0 1 \ T) : ‖A s‖ ≤ K := by
    refine (ContinuousLinearMap.opNorm_mul_apply_le ℝ _ _).trans ?_
    rw [show Gdeg a b N s = GdegFun N (deriv a s, deriv b s, a s, b s) from rfl]
    exact hK _ ⟨abs_le.1 (hK₁ s hs).2, abs_le.1 (hK₂ s hs).2, s, Ioo_subset_Icc_self hs.1, rfl⟩
  have h2 : ContinuousOn A (Ioo 0 1 \ T) := fun s hs =>
    ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) ℝ)).continuous.continuousAt.comp (hG s hs)).continuousWithinAt
  obtain ⟨U, h3, h4, h5⟩ := exists_linear_ode hT rfl h1 h2 1
  exact ⟨U, h3.continuousOn, h4, T, hT, h5⟩

/-- The product formula. -/
theorem product_formula {a b : ℝ → ℝ} (h : IsPath a b) (hN : 1 ≤ N) :
    (∃ U, IsFlow (fun s U => Gdeg a b N s * U) U) ∧ (∃ U, IsFlow (fun s U => U * Gnode a b N s) U) ∧
    ∀ Udeg Unode, IsFlow (fun s U => Gdeg a b N s * U) Udeg → IsFlow (fun s U => U * Gnode a b N s) Unode →
      ∀ s ∈ Icc (0 : ℝ) 1, (Udeg s)ᵀ * Udeg s = 1 ∧ (Unode s)ᵀ * Unode s = 1 ∧
        V (a s) (b s) N = Udeg s * cosineTransform N * Unode s := by
  -- the transform along the path
  have hV : ContinuousOn (fun s => V (a s) (b s) N) (Icc 0 1) := fun s hs =>
    (continuousAt_V (h.mem s hs).1 (h.mem s hs).2).comp_continuousWithinAt (f := fun s => (a s, b s))
      ((h.continuousOn.1 s hs).prodMk (h.continuousOn.2 s hs))
  obtain ⟨T₀, hT₀, hV'⟩ : ∃ T₀ : Set ℝ, T₀.Finite ∧ ∀ s ∈ Ioo 0 1 \ T₀, HasDerivAt (fun s => V (a s) (b s) N)
      (Gdeg a b N s * V (a s) (b s) N + V (a s) (b s) N * Gnode a b N s) s := by
    obtain ⟨m, t, ht, ht0, ht1, hab⟩ := h.smooth
    obtain ⟨K₁, hK₁⟩ := exists_bound_deriv ht fun i hi => (hab i hi).1
    obtain ⟨K₂, hK₂⟩ := exists_bound_deriv ht fun i hi => (hab i hi).2
    rw [ht0, ht1] at hK₁ hK₂
    refine ⟨_, (finite_Iic m).image t, fun s hs => ?_⟩
    have hs' := h.mem s (Ioo_subset_Icc_self hs.1)
    exact hasDerivAt_V ((hK₁ s hs).1.differentiableAt one_ne_zero) ((hK₂ s hs).1.differentiableAt one_ne_zero)
      hs'.1 hs'.2
  have hV0 : V (a 0) (b 0) N = cosineTransform N := by rw [h.start.1, h.start.2, V_neg_half hN]
  have hC := transpose_mul_cosineTransform hN
  have ht {U : ℝ → Matrix (Fin N) (Fin N) ℝ} (hU : ContinuousOn U (Icc 0 1)) :
      ContinuousOn (fun s => (U s)ᵀ) (Icc 0 1) := continuous_id.matrix_transpose.comp_continuousOn hU
  -- both flows are orthogonal
  have h1 {U} (hU : IsFlow (fun s U => Gdeg a b N s * U) U) (s) (hs : s ∈ Icc (0 : ℝ) 1) : (U s)ᵀ * U s = 1 := by
    obtain ⟨T, hT, hT'⟩ := hU.hasDerivAt
    rw [eq_of_hasDerivAt_zero (A := fun s => (U s)ᵀ * U s) ((ht hU.continuousOn).mul hU.continuousOn) hT
      (fun s hs => ?_) hs, hU.zero, transpose_one, Matrix.one_mul]
    convert hasDerivAt_mul (hasDerivAt_transpose (hT' s hs)) (hT' s hs) using 1
    rw [transpose_mul, transpose_Gdeg]; simp [Matrix.mul_assoc]
  have h2 {U} (hU : IsFlow (fun s U => U * Gnode a b N s) U) (s) (hs : s ∈ Icc (0 : ℝ) 1) : U s * (U s)ᵀ = 1 := by
    obtain ⟨T, hT, hT'⟩ := hU.hasDerivAt
    rw [eq_of_hasDerivAt_zero (A := fun s => U s * (U s)ᵀ) (hU.continuousOn.mul (ht hU.continuousOn)) hT
      (fun s hs => ?_) hs, hU.zero, transpose_one, Matrix.one_mul]
    convert hasDerivAt_mul (hT' s hs) (hasDerivAt_transpose (hT' s hs)) using 1
    rw [transpose_mul, transpose_Gnode]; simp [Matrix.mul_assoc]
  obtain ⟨U₁, hU₁⟩ := exists_isFlow_Gdeg (N := N) h
  refine ⟨⟨U₁, hU₁⟩, ⟨fun s => (cosineTransform N)ᵀ * ((U₁ s)ᵀ * V (a s) (b s) N), ?_, ?_, ?_⟩, ?_⟩
  · exact continuousOn_const.mul ((ht hU₁.continuousOn).mul hV)
  · simp only [hU₁.zero, hV0, transpose_one, Matrix.one_mul, hC]
  · obtain ⟨T₁, hT₁, hT₁'⟩ := hU₁.hasDerivAt
    refine ⟨T₀ ∪ T₁, hT₀.union hT₁, fun s ⟨hs, hs'⟩ => ?_⟩
    simp only [mem_union, not_or] at hs'
    have h0 : HasDerivAt (fun _ : ℝ => (cosineTransform N)ᵀ) 0 s :=
      hasDerivAt_matrix.2 fun _ _ => hasDerivAt_const s _
    convert hasDerivAt_mul h0 (hasDerivAt_mul (hasDerivAt_transpose (hT₁' s ⟨hs, hs'.2⟩)) (hV' s ⟨hs, hs'.1⟩)) using 1
    rw [transpose_mul, transpose_Gdeg]; simp [Matrix.mul_assoc, Matrix.mul_add]
  · intro Udeg Unode hd hn s hs
    refine ⟨h1 hd s hs, mul_eq_one_comm.1 (h2 hn s hs), ?_⟩
    obtain ⟨T₁, hT₁, hT₁'⟩ := hd.hasDerivAt
    obtain ⟨T₂, hT₂, hT₂'⟩ := hn.hasDerivAt
    have h3 : (Udeg s)ᵀ * V (a s) (b s) N * (Unode s)ᵀ = cosineTransform N := by
      rw [eq_of_hasDerivAt_zero (A := fun s => (Udeg s)ᵀ * V (a s) (b s) N * (Unode s)ᵀ)
        (((ht hd.continuousOn).mul hV).mul (ht hn.continuousOn)) (hT₀.union (hT₁.union hT₂)) (fun s ⟨hs, hs'⟩ => ?_) hs,
        hd.zero, hn.zero, hV0]
      · simp
      · simp only [mem_union, not_or] at hs'
        convert hasDerivAt_mul (hasDerivAt_mul (hasDerivAt_transpose (hT₁' s ⟨hs, hs'.2.1⟩)) (hV' s ⟨hs, hs'.1⟩))
          (hasDerivAt_transpose (hT₂' s ⟨hs, hs'.2.2⟩)) using 1
        rw [transpose_mul, transpose_mul, transpose_Gdeg, transpose_Gnode]
        simp only [Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul]
        abel
    calc V (a s) (b s) N = Udeg s * (Udeg s)ᵀ * V (a s) (b s) N * ((Unode s)ᵀ * Unode s) := by
          rw [mul_eq_one_comm.1 (h1 hd s hs), mul_eq_one_comm.1 (h2 hn s hs), Matrix.one_mul, Matrix.mul_one]
      _ = _ := by rw [← h3]; simp only [Matrix.mul_assoc]

end Jacobi
