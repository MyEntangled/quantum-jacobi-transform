import Jacobi.Nodes

open Set MeasureTheory Filter Topology Complex Polynomial

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The positions of the nodes -/

lemma argF_node (hα : -1 < α) (hβ : -1 < β) (j : Fin N) :
    argF N (α, β, θ α β N j) = Real.pi * (j + 1 / 2) + χ α - ν α β N * θ α β N j := by
  have := Φ_node hα hβ j
  rw [Φ] at this; linarith

/-- The branch of `arg F_N` is bounded at all nodes. -/
lemma exists_argF_node_bound (hα : -1 < α) (hβ : -1 < β) :
    ∃ C > 0, ∀ N : ℕ, ∀ j : Fin N, |argF N (α, β, θ α β N j)| ≤ C := by
  obtain ⟨K, hK, h⟩ := exists_argF_bound hα hβ
  have hπ := Real.pi_pos
  have hρ := abs_nonneg (ρ α β)
  refine ⟨|χ α| + K * Real.pi + K * (1 + |ρ α β|) * Real.pi + |ρ α β| * Real.pi + Real.pi, by positivity, fun N j => ?_⟩
  have hA : 0 ≤ K * (1 + |ρ α β|) * Real.pi := by positivity
  have hB : 0 ≤ K * Real.pi := by positivity
  have hD : 0 ≤ |ρ α β| * Real.pi := by positivity
  have hχ := abs_le.1 (le_refl |χ α|)
  have hρ' := abs_le.1 (le_refl |ρ α β|)
  have hj := θ_mem hα hβ j
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast j.pos
  have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  have hj0 := (j : ℕ).cast_nonneg (α := ℝ)
  have hν : 0 < ν α β N := ν_pos hα hβ j.pos
  have hν' : ν α β N ≤ N * (1 + |ρ α β|) := by rw [ν]; nlinarith
  have h0 := argF_node hα hβ j
  rcases le_or_gt K (N * Real.sin (θ α β N j)) with h1 | h1
  · linarith [(h N _ hj h1).1, abs_nonneg (χ α)]
  rcases le_or_gt (N : ℝ) K with h2 | h2
  · have h3 : ν α β N * θ α β N j ≤ K * (1 + |ρ α β|) * Real.pi :=
      mul_le_mul (hν'.trans (by gcongr)) hj.2.le hj.1.le (by positivity)
    have h4 : Real.pi * (j + 1 / 2) ≤ K * Real.pi := by nlinarith
    have h5 : 0 ≤ ν α β N * θ α β N j := mul_nonneg hν.le hj.1.le
    have h6 : 0 ≤ Real.pi * ((j : ℝ) + 1 / 2) := by positivity
    rw [h0, abs_le]; constructor <;> linarith
  -- the angle `a` with `N sin a = K`
  have hN0 : (0 : ℝ) < N := by linarith
  set a := Real.arcsin (K / N) with ha
  have h3 : K / N ∈ Icc (-1 : ℝ) 1 := ⟨by have : 0 ≤ K / N := by positivity
                                          linarith, (div_le_one hN0).2 h2.le⟩
  have hs : Real.sin a = K / N := Real.sin_arcsin h3.1 h3.2
  have ha0 : 0 < a := Real.arcsin_pos.2 (by positivity)
  have ha1 : a ≤ Real.pi / 2 := Real.arcsin_le_pi_div_two _
  have hνa : ν α β N * a ≤ K * (1 + |ρ α β|) * Real.pi / 2 := by
    have h4 := Real.mul_le_sin ha0.le ha1
    rw [hs, div_mul_eq_mul_div, div_le_div_iff₀ hπ hN0] at h4
    calc ν α β N * a ≤ N * (1 + |ρ α β|) * a := by gcongr
      _ = (1 + |ρ α β|) * (2 * a * N) / 2 := by ring
      _ ≤ (1 + |ρ α β|) * (K * Real.pi) / 2 := by gcongr
      _ = _ := by ring
  have hNs : N * Real.sin a = K := by rw [hs, mul_div_cancel₀ _ hN0.ne']
  have ham : a ∈ Ioo 0 Real.pi := ⟨ha0, by linarith⟩
  have ham' : Real.pi - a ∈ Ioo 0 Real.pi := ⟨by linarith, by linarith⟩
  have h4 := abs_lt.1 (h N a ham hNs.ge).1
  have h5 := abs_lt.1 (h N _ ham' (by rw [Real.sin_pi_sub, hNs])).1
  have hmono := strictMonoOn_Φ hα hβ (N := N) j.pos
  have h6 := Φ_node hα hβ j
  rw [← lt_div_iff₀' hN0] at h1
  have h7 : 0 ≤ Real.pi * (j : ℝ) := by positivity
  rcases le_total (θ α β N j) (Real.pi / 2) with h8 | h8
  · have h9 : θ α β N j < a := (Real.lt_arcsin_iff_sin_lt ⟨by linarith [hj.1], h8⟩ h3).2 h1
    have h10 := hmono hj ham h9
    have h11 : ν α β N * θ α β N j ≤ ν α β N * a := by gcongr
    have h12 : 0 ≤ ν α β N * θ α β N j := mul_nonneg hν.le hj.1.le
    simp only [Φ] at h10 h6
    rw [abs_le]; constructor <;> linarith
  · have h9 : Real.pi - θ α β N j < a :=
      (Real.lt_arcsin_iff_sin_lt ⟨by linarith [hj.2], by linarith⟩ h3).2 (by rwa [Real.sin_pi_sub])
    have h10 := hmono ham' hj (by linarith : Real.pi - a < θ α β N j)
    have h11 : ν α β N * (Real.pi - θ α β N j) ≤ ν α β N * a := by gcongr
    have h12 : 0 ≤ ν α β N * (Real.pi - θ α β N j) := mul_nonneg hν.le (by linarith [hj.2])
    have h13 : Real.pi * j ≤ Real.pi * (N - 1) := by gcongr; linarith
    have h14 : ν α β N * Real.pi = N * Real.pi + ρ α β * Real.pi := by rw [ν]; ring
    have h15 : -(|ρ α β| * Real.pi) ≤ ρ α β * Real.pi := by nlinarith
    simp only [Φ] at h10 h6
    rw [mul_sub] at h10 h11 h12
    rw [abs_le]; constructor <;> linarith

/-- the distance of the label `j` from the ends -/
def ℓ (j : Fin N) : ℝ := min (j + 1) (N - j)

lemma one_le_ℓ (j : Fin N) : 1 ≤ ℓ j := by
  have : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  exact le_min (by linarith [(j : ℕ).cast_nonneg (α := ℝ)]) (by linarith)

/-- **The positions of the nodes** -/
lemma exists_sin_node (hα : -1 < α) (hβ : -1 < β) :
    ∃ c > 0, ∃ C > 0, ∀ N : ℕ, ∀ j : Fin N, c * ℓ j ≤ N * Real.sin (θ α β N j) ∧ N * Real.sin (θ α β N j) ≤ C * ℓ j := by
  obtain ⟨C, hC, h⟩ := exists_argF_node_bound hα hβ
  obtain ⟨c, hc, h'⟩ := exists_node_ge hα hβ
  have hπ := Real.pi_pos
  set B := C + |χ α| + |ρ α β| * Real.pi with hB
  have hB0 : 0 < B := by positivity
  refine ⟨2 / Real.pi / (1 + B / c), by positivity, Real.pi + B, by positivity, fun N j => ?_⟩
  have hj := θ_mem hα hβ j
  have hj1 : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.2
  have hj0 := (j : ℕ).cast_nonneg (α := ℝ)
  have h1 : |N * θ α β N j - Real.pi * (j + 1 / 2)| ≤ B := by
    have h2 := h N j
    have h3 : |ρ α β * θ α β N j| ≤ |ρ α β| * Real.pi := by
      rw [abs_mul, abs_of_pos hj.1]; gcongr; exact hj.2.le
    rw [argF_node hα hβ, ν] at h2
    have hχ := abs_le.1 (le_refl |χ α|)
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith
  rw [abs_le] at h1
  obtain ⟨h2, h3⟩ := h' N j
  have h4 (x : ℝ) (hx : c ≤ x) : B ≤ B / c * x := by rw [div_mul_eq_mul_div, le_div_iff₀ hc]; gcongr
  have h5 := h4 _ h2
  have h6 := h4 _ h3
  have hπ3 := Real.pi_gt_three
  -- both distances in units of `1/N`
  have h7 : j + 1 ≤ (1 + B / c) * (N * θ α β N j) := by nlinarith
  have h8 : N - j ≤ (1 + B / c) * (N * (Real.pi - θ α β N j)) := by nlinarith
  have hN : (0 : ℝ) < N := by linarith
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    rcases le_total (θ α β N j) (Real.pi / 2) with h9 | h9
    · have h10 := Real.mul_le_sin hj.1.le h9
      calc 2 / Real.pi * ℓ j ≤ 2 / Real.pi * ((1 + B / c) * (N * θ α β N j)) := by
            gcongr; exact (min_le_left _ _).trans h7
        _ = (1 + B / c) * N * (2 / Real.pi * θ α β N j) := by ring
        _ ≤ (1 + B / c) * N * Real.sin (θ α β N j) := by gcongr
        _ = _ := by ring
    · have h10 := Real.mul_le_sin (x := Real.pi - θ α β N j) (by linarith [hj.2]) (by linarith)
      rw [Real.sin_pi_sub] at h10
      calc 2 / Real.pi * ℓ j ≤ 2 / Real.pi * ((1 + B / c) * (N * (Real.pi - θ α β N j))) := by
            gcongr; exact (min_le_right _ _).trans h8
        _ = (1 + B / c) * N * (2 / Real.pi * (Real.pi - θ α β N j)) := by ring
        _ ≤ (1 + B / c) * N * Real.sin (θ α β N j) := by gcongr
        _ = _ := by ring
  · rw [ℓ, mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · have h10 : N * Real.sin (θ α β N j) ≤ N * θ α β N j := by gcongr; exact Real.sin_le hj.1.le
      nlinarith
    · have h10 : N * Real.sin (θ α β N j) ≤ N * (Real.pi - θ α β N j) := by
        gcongr; rw [← Real.sin_pi_sub]; exact Real.sin_le (by linarith [hj.2])
      nlinarith

end Jacobi
