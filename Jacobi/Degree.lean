import Jacobi.Param

open Polynomial Set Filter Topology

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The derivative of the polynomials with respect to the parameters -/

lemma D_neg (f : ℝ[X]) : (D α β f).comp (-X) = -D β α (f.comp (-X)) := by
  simp only [D, derivative_comp, add_comp, mul_comp, sub_comp, pow_comp, one_comp, X_comp, C_comp,
    derivative_neg, derivative_X, C_add, C_sub]
  ring

lemma P_comp_neg (k : ℕ) (α β : ℝ) : (P k α β).comp (-X) = C ((-1) ^ k) * P k β α := by
  induction k generalizing α β with
  | zero => simp [P]
  | succ k ih => rw [P, mul_comp, C_comp, D_neg, ih, D_C_mul, P, pow_succ, C_mul]; simp; ring

lemma eval_neg_one_P (k : ℕ) (α β : ℝ) : (P k α β).eval (-1) = (-1) ^ k * (P k β α).eval 1 := by
  simpa using congrArg (eval 1) (P_comp_neg k α β)

/-- The kernel identity: `(1 + σ X) P_k'` and `P_l` for `l < k` and `σ = ±1`. -/
lemma Int_derivative_mul (hα : -1 < α) (hβ : -1 < β) {k l : ℕ} (hl : l < k) {σ : ℝ} (hσ : σ ^ 2 = 1) :
    (P k α β).eval σ * Int α β ((1 + C σ * X) * derivative (P k α β) * P l α β) =
      σ * (2 * ν α β k) * h α β k * (P l α β).eval σ := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := Nat.exists_eq_add_of_le' (by omega)
  have hP := natDegree_P_le (m + 1) α β
  have hPl := natDegree_P_le l α β
  have hP' : (derivative (P (m + 1) α β)).natDegree ≤ m := (natDegree_derivative_le _).trans (by omega)
  set f := C ((P l α β).eval σ) * P (m + 1) α β - C ((P (m + 1) α β).eval σ) * P l α β with hf
  have hfm : f.natDegree ≤ m + 1 := (natDegree_sub_le _ _).trans
    (max_le ((natDegree_C_mul_le _ _).trans hP) ((natDegree_C_mul_le _ _).trans (by omega)))
  set g := dq σ f with hg
  have hgm : g.natDegree ≤ m := natDegree_dq hfm _
  have h1 : f = (X - C σ) * g := by
    have h0 : f.eval σ = 0 := by simp [hf, mul_comm]
    conv_lhs => rw [dq_spec σ f, h0, C_0, zero_add]
  have h2 : g.coeff m = (P l α β).eval σ * (P (m + 1) α β).coeff (m + 1) := by
    rw [hg, coeff_dq hfm, hf, coeff_sub, coeff_C_mul, coeff_C_mul,
      coeff_eq_zero_of_natDegree_lt (hPl.trans_lt hl)]
    ring
  have h3 : C ((P (m + 1) α β).eval σ) * ((1 + C σ * X) * derivative (P (m + 1) α β) * P l α β) =
      C σ * D α β (g * P (m + 1) α β) + P (m + 1) α β *
        (C ((P l α β).eval σ) * ((1 + C σ * X) * derivative (P (m + 1) α β)) - C σ * D α β g) := by
    have h4 : (C σ : ℝ[X]) ^ 2 = 1 := by rw [← C_pow, hσ, C_1]
    have h5 : C ((P (m + 1) α β).eval σ) * P l α β = C ((P l α β).eval σ) * P (m + 1) α β - (X - C σ) * g := by
      rw [← h1, hf]; ring
    rw [D_mul]
    linear_combination ((1 + C σ * X) * derivative (P (m + 1) α β)) * h5 +
      (X * derivative (P (m + 1) α β) * g) * h4
  have h4 : (C ((P l α β).eval σ) * ((1 + C σ * X) * derivative (P (m + 1) α β)) - C σ * D α β g).natDegree
      ≤ m + 1 := by
    have h5 : (1 + C σ * X).natDegree ≤ 1 := by compute_degree
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (by omega))) ((natDegree_C_mul_le _ _).trans (natDegree_D_le hgm)))
  have h5 := Int_P_sq (m + 1) hα hβ
  rw [Int_P_mul _ hα hβ hP] at h5
  rw [← Int_C_mul, h3, Int_add hα hβ, Int_C_mul, Int_D hα hβ, Int_P_mul _ hα hβ h4, coeff_sub, coeff_C_mul,
    coeff_C_mul, coeff_D hgm, h2, add_mul, one_mul, mul_assoc (C σ), coeff_add, coeff_C_mul, coeff_X_mul,
    coeff_derivative, coeff_derivative, coeff_eq_zero_of_natDegree_lt (hP.trans_lt (Nat.lt_succ_self _)),
    ← h5, show 2 * ν α β (m + 1 : ℕ) = 2 * m + α + β + 3 by rw [ν, ρ]; push_cast; ring]
  ring

/-- the derivative of a polynomial whose coefficients and whose argument depend on `t` -/
lemma hasDerivAt_eval {f : ℝ → ℝ[X]} {g : ℝ[X]} {n : ℕ} {s : ℝ} (hf : ∀ t, (f t).natDegree ≤ n)
    (hg : g.natDegree ≤ n) (h : ∀ i, HasDerivAt (fun t => (f t).coeff i) (g.coeff i) s)
    {u : ℝ → ℝ} {u' : ℝ} (hu : HasDerivAt u u' s) :
    HasDerivAt (fun t => (f t).eval (u t)) (g.eval (u s) + (derivative (f s)).eval (u s) * u') s := by
  simp only [fun t => eval_eq_sum_range' (Nat.lt_succ_of_le (hf t)) (u t)]
  refine (HasDerivAt.fun_sum fun i _ => (h i).fun_mul (hu.fun_pow i)).congr_deriv ?_
  rw [Finset.sum_add_distrib, ← eval_eq_sum_range' (Nat.lt_succ_of_le hg), derivative_eval,
    sum_over_range' _ (by simp) _ (Nat.lt_succ_of_le (hf s)), Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- the derivative of the coefficients of `P_k` along a path -/
lemma exists_deriv_P (k : ℕ) {a b : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    ∃ Q : ℝ[X], Q.natDegree ≤ k ∧
      ∀ i, HasDerivAt (fun t => (P k (a t) (b t)).coeff i) (Q.coeff i) s := by
  have h (i : ℕ) : DifferentiableAt ℝ (fun t => (P k (a t) (b t)).coeff i) s :=
    ((contDiff_coeff_P (n := 1) k i).differentiable one_ne_zero (a s, b s)).comp s
      (f := fun t => (a t, b t)) (ha.differentiableAt.prodMk hb.differentiableAt)
  refine ⟨∑ i ∈ Finset.range (k + 1), C (deriv (fun t => (P k (a t) (b t)).coeff i) s) * X ^ i,
    natDegree_sum_le_of_forall_le _ _ fun i hi => (natDegree_C_mul_X_pow_le _ _).trans
      (by simpa [Nat.lt_succ_iff] using hi), fun i => (h i).hasDerivAt.congr_deriv ?_⟩
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
    Finset.mem_range]
  split_ifs with hi
  · rfl
  · simp only [fun t => coeff_eq_zero_of_natDegree_lt ((natDegree_P_le k (a t) (b t)).trans_lt
      (by omega : k < i)), deriv_const]

/-- We differentiate the differential equation with respect to the parameters. -/
lemma D_deriv_P {k : ℕ} {a b : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s)
    {Q : ℝ[X]} (hQ : Q.natDegree ≤ k) (h : ∀ i, HasDerivAt (fun t => (P k (a t) (b t)).coeff i) (Q.coeff i) s) :
    D (a s) (b s) (derivative Q) + (C (b' - a') - C (a' + b') * X) * derivative (P k (a s) (b s)) =
      C (-((k : ℝ) * (a' + b'))) * P k (a s) (b s) + C (-((k : ℝ) * (k + a s + b s + 1))) * Q := by
  have hd {f : ℝ → ℝ[X]} {g : ℝ[X]} (h : ∀ i, HasDerivAt (fun t => (f t).coeff i) (g.coeff i) s) (i : ℕ) :
      HasDerivAt (fun t => (derivative (f t)).coeff i) ((derivative g).coeff i) s := by
    simpa only [coeff_derivative] using (h (i + 1)).mul_const _
  have hn {f : ℝ[X]} (hf : f.natDegree ≤ k) : (derivative f).natDegree ≤ k :=
    (natDegree_derivative_le f).trans (by omega)
  refine funext fun y => ?_
  have hy := hasDerivAt_const s y
  have h0 := hasDerivAt_eval (fun t => natDegree_P_le k (a t) (b t)) hQ h hy
  have h1 := hasDerivAt_eval (fun t => hn (natDegree_P_le k (a t) (b t))) (hn hQ) (hd h) hy
  have h2 := hasDerivAt_eval (fun t => hn (hn (natDegree_P_le k (a t) (b t)))) (hn (hn hQ)) (hd (hd h)) hy
  have h3 := (h2.const_mul (1 - y ^ 2)).fun_add
    (((hb.fun_sub ha).fun_sub (((ha.fun_add hb).add_const 2).mul_const y)).fun_mul h1)
  have h4 := ((((ha.const_add (k : ℝ)).fun_add hb).add_const 1).const_mul (k : ℝ)).fun_neg.fun_mul h0
  have h5 := h3.unique (h4.congr_of_eventuallyEq (.of_forall fun t => by
    simpa [D] using congrArg (eval y) (D_derivative_P k (a t) (b t))))
  simp only [mul_zero, add_zero] at h5
  simp only [D, eval_add, eval_sub, eval_mul, eval_one, eval_pow, eval_X, eval_C]
  linear_combination h5

/-- The entries of the generator of the degree flow, for the polynomials `P_k`. -/
lemma Int_deriv_P {k l : ℕ} (hl : l < k) {a b : ℝ → ℝ} {a' b' s : ℝ} (ha : HasDerivAt a a' s)
    (hb : HasDerivAt b b' s) (hα : -1 < a s) (hβ : -1 < b s) {Q : ℝ[X]} (hQ : Q.natDegree ≤ k)
    (h : ∀ i, HasDerivAt (fun t => (P k (a t) (b t)).coeff i) (Q.coeff i) s) :
    (k - l) * (k + l + 2 * ρ (a s) (b s)) * Int (a s) (b s) (Q * P l (a s) (b s)) =
      2 * ν (a s) (b s) k * Jacobi.h (a s) (b s) k *
        (a' * ((P l (a s) (b s)).eval 1 / (P k (a s) (b s)).eval 1) +
          b' * ((P l (a s) (b s)).eval (-1) / (P k (a s) (b s)).eval (-1))) := by
  have h1 := congrArg (fun f => Int (a s) (b s) (f * P l (a s) (b s))) (D_deriv_P ha hb hQ h)
  have h2 : Int (a s) (b s) (P k (a s) (b s) * P l (a s) (b s)) = 0 := by
    rw [Int_P_mul k hα hβ ((natDegree_P_le _ _ _).trans hl.le),
      coeff_eq_zero_of_natDegree_lt ((natDegree_P_le _ _ _).trans_lt hl), zero_mul]
  have h3 : Int (a s) (b s) (D (a s) (b s) (derivative Q) * P l (a s) (b s)) =
      -(l * (l + a s + b s + 1)) * Int (a s) (b s) (Q * P l (a s) (b s)) := by
    rw [Int_D_mul hα hβ, mul_comm (derivative Q), ← Int_D_mul hα hβ, D_derivative_P, mul_assoc, Int_C_mul,
      mul_comm Q]
  have h4 := Int_derivative_mul hα hβ hl (σ := 1) (by norm_num)
  have h5 := Int_derivative_mul hα hβ hl (σ := -1) (by norm_num)
  have h6 : (C (b' - a') - C (a' + b') * X) * derivative (P k (a s) (b s)) * P l (a s) (b s) =
      C (-a') * ((1 + C 1 * X) * derivative (P k (a s) (b s)) * P l (a s) (b s)) +
        C b' * ((1 + C (-1) * X) * derivative (P k (a s) (b s)) * P l (a s) (b s)) := by
    simp only [C_sub, C_add, C_neg, C_1]; ring
  have h7 := (eval_one_P_pos k hα (b s)).ne'
  have h8 : (P k (a s) (b s)).eval (-1) ≠ 0 := by
    rw [eval_neg_one_P]; exact mul_ne_zero (by simp) (eval_one_P_pos k hβ (a s)).ne'
  simp only [add_mul (D _ _ _), add_mul (C _ * P _ _ _), mul_assoc (C _) (P _ _ _), mul_assoc (C _) Q] at h1
  rw [Int_add hα hβ, Int_add hα hβ, Int_C_mul, Int_C_mul, h2, h3, h6, Int_add hα hβ, Int_C_mul, Int_C_mul,
    eq_div_of_mul_eq h7 ((mul_comm _ _).trans h4), eq_div_of_mul_eq h8 ((mul_comm _ _).trans h5)] at h1
  rw [show 2 * ρ (a s) (b s) = a s + b s + 1 by rw [ρ]; ring]
  linear_combination h1

lemma differentiableAt_h (hα : -1 < α) (hβ : -1 < β) (k : ℕ) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => h q.1 q.2 k) (α, β) := by
  have hΓ {f : ℝ × ℝ → ℝ} (hf : DifferentiableAt ℝ f (α, β)) (h0 : 0 < f (α, β)) :
      DifferentiableAt ℝ (fun q => Real.Gamma (f q)) (α, β) :=
    (Real.differentiableAt_Gamma fun m => by
      have := m.cast_nonneg (α := ℝ); linarith : DifferentiableAt ℝ Real.Gamma (f (α, β))).comp _ hf
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  have h1 : DifferentiableAt ℝ (fun q : ℝ × ℝ => ρ q.1 q.2) (α, β) := by unfold ρ; fun_prop
  have h2 := hΓ (f := fun q => k + q.1 + 1) (by fun_prop) (by dsimp only; linarith)
  have h3 := hΓ (f := fun q => k + q.2 + 1) (by fun_prop) (by dsimp only; linarith)
  have h4 : DifferentiableAt ℝ (fun q : ℝ × ℝ => (2 : ℝ) ^ (2 * ρ q.1 q.2)) (α, β) :=
    (differentiableAt_const _).rpow (h1.const_mul 2) two_ne_zero
  have h5 : DifferentiableAt ℝ (fun q : ℝ × ℝ => if k = 0 then Real.Gamma (2 * ρ q.1 q.2 + 1) else
      2 * ν q.1 q.2 k * Real.Gamma (k + 2 * ρ q.1 q.2)) (α, β) := by
    split_ifs with h0
    · exact hΓ ((h1.const_mul 2).add_const 1) (by simp only [ρ]; linarith)
    · have : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      exact ((h1.const_add (k : ℝ)).const_mul 2).fun_mul
        (hΓ ((h1.const_mul 2).const_add (k : ℝ)) (by simp only [ρ]; linarith))
  refine (h4.fun_mul (h2.fun_mul h3)).fun_mul ((h5.const_mul (k.factorial : ℝ)).inv fun h0 => ?_)
  have := h_pos k hα hβ
  simp only [h] at this
  rw [h0, div_zero] at this
  exact this.false

lemma h_comm (α β : ℝ) (k : ℕ) : h β α k = h α β k := by
  simp only [h, ν, show ρ β α = ρ α β by simp [ρ, add_comm]]; ring

/-- The entries of the generator of the degree flow for `k > l`. -/
def gdeg (α' β' α β : ℝ) (k l : ℕ) : ℝ :=
  1 / 2 * (α' * ((p α β l).eval 1 / (p α β k).eval 1) +
    (-1) ^ (k - l) * β' * ((p β α l).eval 1 / (p β α k).eval 1)) *
      (1 / (k - l) + 1 / (k + l + 2 * ρ α β))

/-- The derivative of the orthonormal polynomials along a path. -/
lemma exists_deriv_p (k : ℕ) {a b : ℝ → ℝ} {s : ℝ} (ha : DifferentiableAt ℝ a s)
    (hb : DifferentiableAt ℝ b s) (hα : -1 < a s) (hβ : -1 < b s) :
    ∃ q : ℝ[X], q.natDegree ≤ k ∧
      (∀ l < k, Int (a s) (b s) (q * p (a s) (b s) l) = 2 * gdeg (deriv a s) (deriv b s) (a s) (b s) k l) ∧
      ∀ {u : ℝ → ℝ} {u' : ℝ}, HasDerivAt u u' s →
        HasDerivAt (fun t => (p (a t) (b t) k).eval (u t))
          (q.eval (u s) + (derivative (p (a s) (b s) k)).eval (u s) * u') s := by
  obtain ⟨Q, hQ, hQ'⟩ := exists_deriv_P k ha.hasDerivAt hb.hasDerivAt
  have h1 (l : ℕ) := h_pos l hα hβ
  have h2 (l : ℕ) := Real.sqrt_pos.2 (h1 l)
  have h3 : DifferentiableAt ℝ (fun t => 1 / √(h (a t) (b t) k)) s :=
    (differentiableAt_const 1).div (((differentiableAt_h hα hβ k).comp s (f := fun t => (a t, b t))
      (ha.prodMk hb)).sqrt (h1 k).ne') (h2 k).ne'
  set e := deriv (fun t => 1 / √(h (a t) (b t) k)) s
  refine ⟨C (1 / √(h (a s) (b s) k)) * Q + C e * P k (a s) (b s), ?_, fun l hl => ?_, fun {u u'} hu => ?_⟩
  · exact (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans hQ)
      ((natDegree_C_mul_le _ _).trans (natDegree_P_le _ _ _)))
  · have h4 := Int_deriv_P hl ha.hasDerivAt hb.hasDerivAt hα hβ hQ hQ'
    have h5 : Int (a s) (b s) (P k (a s) (b s) * P l (a s) (b s)) = 0 := by
      rw [Int_P_mul k hα hβ ((natDegree_P_le _ _ _).trans hl.le),
        coeff_eq_zero_of_natDegree_lt ((natDegree_P_le _ _ _).trans_lt hl), zero_mul]
    have h6 : (0 : ℝ) < k - l := sub_pos.2 (by exact_mod_cast hl)
    have h7 : (0 : ℝ) < k + l + 2 * ρ (a s) (b s) := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      have := l.cast_nonneg (α := ℝ)
      rw [ρ]; linarith
    have h8 : (P k (b s) (a s)).eval 1 ≠ 0 := (eval_one_P_pos k hβ (a s)).ne'
    have h9 : (P k (a s) (b s)).eval 1 ≠ 0 := (eval_one_P_pos k hα (b s)).ne'
    have e1 : (C (1 / √(h (a s) (b s) k)) * Q + C e * P k (a s) (b s)) * p (a s) (b s) l =
        C (1 / √(h (a s) (b s) k) * (1 / √(h (a s) (b s) l))) * (Q * P l (a s) (b s)) +
          C (e * (1 / √(h (a s) (b s) l))) * (P k (a s) (b s) * P l (a s) (b s)) := by
      rw [p_eq hα hβ, C_mul, C_mul]; ring
    have h10 : p (b s) (a s) l = C (1 / √(h (a s) (b s) l)) * P l (b s) (a s) := by rw [p_eq hβ hα, h_comm]
    have h11 : p (b s) (a s) k = C (1 / √(h (a s) (b s) k)) * P k (b s) (a s) := by rw [p_eq hβ hα, h_comm]
    rw [e1, Int_add hα hβ, Int_C_mul, Int_C_mul, h5, mul_zero, add_zero,
      eq_div_of_mul_eq (mul_pos h6 h7).ne' ((mul_comm _ _).trans h4), gdeg, h10, h11, p_eq hα hβ, p_eq hα hβ]
    have h12 : (P l (a s) (b s)).eval (-1) / (P k (a s) (b s)).eval (-1) =
        (-1) ^ (k - l) * ((P l (b s) (a s)).eval 1 / (P k (b s) (a s)).eval 1) := by
      rw [eval_neg_one_P, eval_neg_one_P, mul_div_mul_comm]
      congr 1
      rw [div_eq_iff (by simp), ← pow_add, ← Nat.sub_add_cancel hl.le, Nat.add_sub_cancel_right, ← add_assoc,
        ← two_mul, pow_add, pow_mul]
      simp
    have h13 : 1 / ((k : ℝ) - l) + 1 / (k + l + 2 * ρ (a s) (b s)) =
        2 * ν (a s) (b s) k / ((k - l) * (k + l + 2 * ρ (a s) (b s))) := by
      rw [ν]; field_simp; ring
    have h14 := Real.sq_sqrt (h1 k).le
    rw [h12, h13]
    simp only [eval_mul, eval_C]
    generalize √(h (a s) (b s) k) = v at *
    have h15 := (h2 l).ne'
    have h16 : v ≠ 0 := fun h0 => (h1 k).ne' (by rw [← h14, h0]; ring)
    rw [← h14]
    field_simp
  · have h4 : (fun t => (p (a t) (b t) k).eval (u t)) =ᶠ[𝓝 s]
        fun t => 1 / √(h (a t) (b t) k) * (P k (a t) (b t)).eval (u t) := by
      filter_upwards [ha.continuousAt.eventually (lt_mem_nhds hα), hb.continuousAt.eventually (lt_mem_nhds hβ)]
        with t h5 h6
      rw [p_eq h5 h6, eval_C_mul]
    refine ((h3.hasDerivAt.mul (hasDerivAt_eval (fun t => natDegree_P_le k (a t) (b t)) hQ hQ' hu)).congr_of_eventuallyEq
      h4).congr_deriv ?_
    rw [p_eq hα hβ, derivative_C_mul]
    simp only [eval_add, eval_mul, eval_C]
    ring

end Jacobi
