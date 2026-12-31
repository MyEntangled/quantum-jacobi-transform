import Jacobi.Signal

open Set MeasureTheory Filter Topology Complex Metric Polynomial

noncomputable section

namespace Jacobi

/-! ### Joint continuity of the signal in `(α, β, θ)` -/

/-- the domain of the parameters and the angle -/
def Dom : Set (ℝ × ℝ × ℝ) := Ioi (-1) ×ˢ Ioi (-1) ×ˢ Ioo 0 Real.pi

/-- the signal without the normalization `c_k` -/
def G (k : ℕ) (p : ℝ × ℝ × ℝ) : ℂ := (r p.2.2 0 / wc p.1 p.2.1 (z p.2.2)) *
  ∫ v : ℝ, wc p.1 p.2.1 (τ p.2.2 v) / (r p.2.2 v * (1 + v ^ 2) ^ (k + 1))

lemma F_eq_G {α β θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) : F α β k θ = c α β k * G k (α, β, θ) := by
  rw [F_eq hθ, G, mul_assoc]

lemma continuous_z : Continuous z := by unfold z; fun_prop

lemma continuousAt_r {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ContinuousAt (r · v) θ :=
  ContinuousAt.comp (g := Complex.sqrt) (f := fun θ => 1 - z θ ^ 2 + (v : ℂ) ^ 2)
    (hasDerivAt_sqrt (radicand_mem hθ v)).continuousAt
    (((continuous_const.sub (continuous_z.pow 2)).add continuous_const).continuousAt)

lemma continuousAt_τ {θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (v : ℝ) : ContinuousAt (τ · v) θ :=
  (continuous_z.continuousAt.add (continuousAt_const.mul (continuousAt_r hθ v))).div_const _

lemma continuousAt_wc {p : ℝ × ℝ × ℝ} {f : ℝ → ℂ} (hf : ContinuousAt f p.2.2) (hp : f p.2.2 ∈ Ω) :
    ContinuousAt (fun p : ℝ × ℝ × ℝ => wc p.1 p.2.1 (f p.2.2)) p := by
  have h1 : ContinuousAt (fun p : ℝ × ℝ × ℝ => f p.2.2) p :=
    ContinuousAt.comp (g := f) (f := fun p : ℝ × ℝ × ℝ => p.2.2) hf (by fun_prop)
  exact ((continuousAt_const.sub h1).cpow (by fun_prop) hp.1).mul
    ((continuousAt_const.add h1).cpow (by fun_prop) hp.2)

lemma norm_integrand_le {α β θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) (v : ℝ) :
    ‖wc α β (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1))‖ ≤
      3 / Real.sin θ ^ 2 * (‖1 - τ θ v‖ ^ α * ‖1 + τ θ v‖ ^ β * ‖τ' θ v‖) := by
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have h0 : (0 : ℝ) < 1 + v ^ 2 := by positivity
  have h1 := norm_pos_iff.2 (r_ne_zero hθ v)
  have h2 : Real.sin θ ^ 2 / 3 ≤ (1 + v ^ 2) * ‖1 - τ θ v ^ 2‖ := by
    have h3 := norm_cos_sub_τ_ge hθ v
    have h4 : ‖(1 + v ^ 2 : ℂ)‖ = 1 + v ^ 2 := by
      rw [← Real.norm_of_nonneg h0.le, ← norm_real]; push_cast; rfl
    rw [cos_sub_τ, norm_div, norm_mul, norm_mul, norm_z, h4, norm_ofNat] at h3
    linarith
  have h5 : ‖(r θ v * (1 + v ^ 2) ^ (k + 1) : ℂ)‖ = ‖r θ v‖ * (1 + v ^ 2) ^ (k + 1) := by
    rw [norm_mul, norm_pow, ← Real.norm_of_nonneg h0.le, ← norm_real]; push_cast; rfl
  rw [norm_div, norm_wc, h5, τ', norm_div, div_le_iff₀ (by positivity)]
  have h6 : 1 + v ^ 2 ≤ (1 + v ^ 2) ^ (k + 1) := le_self_pow₀ (by nlinarith [sq_nonneg v]) (by omega)
  calc _ ≤ ‖1 - τ θ v‖ ^ α * ‖1 + τ θ v‖ ^ β * (3 / Real.sin θ ^ 2 * ((1 + v ^ 2) * ‖1 - τ θ v ^ 2‖)) := by
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith
    _ ≤ ‖1 - τ θ v‖ ^ α * ‖1 + τ θ v‖ ^ β * (3 / Real.sin θ ^ 2 * ((1 + v ^ 2) ^ (k + 1) * ‖1 - τ θ v ^ 2‖)) := by
        gcongr
    _ = _ := by field_simp

lemma continuous_integrand {α β θ : ℝ} (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    Continuous fun v : ℝ => wc α β (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1)) :=
  (differentiableOn_wc.continuousOn.comp_continuous (continuous_τ hθ) (τ_mem hθ)).div
    ((continuous_r hθ).mul (by fun_prop)) fun v =>
      mul_ne_zero (r_ne_zero hθ v) (pow_ne_zero _ (one_add_sq_ne v))

lemma integrable_integrand {α β θ : ℝ} (hα : -1 < α) (hβ : -1 < β) (hθ : θ ∈ Ioo 0 Real.pi) (k : ℕ) :
    Integrable fun v : ℝ => wc α β (τ θ v) / (r θ v * (1 + v ^ 2) ^ (k + 1)) :=
  ((integrable_path hα hβ hθ).const_mul _).mono' (continuous_integrand hθ k).aestronglyMeasurable
    (.of_forall (norm_integrand_le hθ k))

lemma maj_le {a a' : ℝ} (h : a' ≤ a) (v : ℝ) : maj a v ≤ maj a' v := by
  unfold maj
  gcongr
  nlinarith [sq_nonneg v]

lemma continuousAt_G {p : ℝ × ℝ × ℝ} (hp : p ∈ Dom) (k : ℕ) : ContinuousAt (G k) p := by
  obtain ⟨hα, hβ, hθ⟩ := hp
  have hz : z p.2.2 ∈ Ω := τ_zero p.2.2 ▸ τ_mem hθ 0
  refine (((continuousAt_r hθ 0).comp (f := fun p : ℝ × ℝ × ℝ => p.2.2) (by fun_prop)).div
    (continuousAt_wc continuous_z.continuousAt hz) (wc_ne_zero hz)).mul ?_
  simp only [mem_Ioi] at hα hβ
  have hs := Real.sin_pos_of_mem_Ioo hθ
  have ha : -1 < (p.1 - 1) / 2 := by linarith
  have hb : -1 < (p.2.1 - 1) / 2 := by linarith
  have hnear : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 p, q.1 ∈ Ioo ((p.1 - 1) / 2) (p.1 + 1) ∧
      q.2.1 ∈ Ioo ((p.2.1 - 1) / 2) (p.2.1 + 1) ∧ q.2.2 ∈ Ioo 0 Real.pi ∧
        Real.sin p.2.2 / 2 < Real.sin q.2.2 :=
    ((continuous_fst.tendsto p).eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
      (((continuous_snd.fst.tendsto p).eventually (Ioo_mem_nhds (by linarith) (by linarith))).and
      (((continuous_snd.snd.tendsto p).eventually (Ioo_mem_nhds hθ.1 hθ.2)).and
      (((Real.continuous_sin.comp continuous_snd.snd).tendsto p).eventually_const_lt (by simpa using hs))))
  refine continuousAt_of_dominated (bound := fun v => 3 / (Real.sin p.2.2 / 2) ^ 2 *
    (6 ^ (p.1 + 1 + 1) * 6 ^ (p.2.1 + 1 + 1) / (Real.sin p.2.2 / 2) *
      (maj ((p.1 - 1) / 2) v + maj ((p.2.1 - 1) / 2) v))) ?_ ?_ ?_ (.of_forall fun v => ?_)
  · filter_upwards [hnear] with q ⟨_, _, h3, _⟩
    exact (continuous_integrand h3 k).aestronglyMeasurable
  · filter_upwards [hnear] with q ⟨h1, h2, h3, h4⟩
    refine .of_forall fun v => (norm_integrand_le h3 k v).trans ?_
    refine (mul_le_mul_of_nonneg_left (path_bound (ha.trans h1.1) (hb.trans h2.1) h3 v) (by positivity)).trans ?_
    have := maj_nonneg q.1 v
    have := maj_nonneg q.2.1 v
    have := Real.sin_pos_of_mem_Ioo h3
    gcongr
    exacts [by norm_num, h1.2.le, by norm_num, h2.2.le, maj_le h1.1.le v, maj_le h2.1.le v]
  · exact (((integrable_maj ha).add (integrable_maj hb)).const_mul _).const_mul _
  · exact (continuousAt_wc (continuousAt_τ hθ v) (τ_mem hθ v)).div
      (((continuousAt_r hθ v).comp (f := fun p : ℝ × ℝ × ℝ => p.2.2) (by fun_prop)).mul continuousAt_const)
      (mul_ne_zero (r_ne_zero hθ v) (pow_ne_zero _ (one_add_sq_ne v)))

end Jacobi
