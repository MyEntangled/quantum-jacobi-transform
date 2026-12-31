import Jacobi.NodeFn

open Metric Finset

noncomputable section

namespace Jacobi

variable {α β : ℝ} {I : Type*}

/-- The angle `θ_j` as a function of a natural number -/
def node (α β : ℝ) (N j : ℕ) : ℝ := if h : j < N then θ α β N ⟨j, h⟩ else 1

lemma node_eq {N : ℕ} (j : Fin N) : node α β N j = θ α β N j := by rw [node, dite_eq_left j.2]

lemma tame_nodes (hα : -1 < α) (hβ : -1 < β) {p n : I → ℕ} (hp : ∀ i, 1 ≤ p i) (hn : ∀ i, 1 ≤ n i) :
    Tame p (fun i => n i - 1) (fun i j => ν α β (2 ^ n i) * node α β (2 ^ n i) j / (j + 1 / 2)) ∧
    Tame p (fun i => n i - 1) fun i j => ‖F α β (2 ^ n i) (node α β (2 ^ n i) j)‖ := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hfar⟩ := far hα hβ
  obtain ⟨C₃, hC₃, harg⟩ := exists_argF_bound hα hβ
  obtain ⟨c₄, hc₄, C₄, -, hsin⟩ := exists_sin_node hα hβ
  obtain ⟨C₅, hC₅, hφ⟩ := exists_argF_node_bound hα hβ
  obtain ⟨C₆, hC₆⟩ := exists_nodeScale hα hβ
  -- a common bound
  obtain ⟨B₁, hB₁⟩ : ∃ B, ∀ N, ∀ j : Fin N, ‖F α β N (θ α β N j)‖ ≤ B := by
    obtain ⟨C, hC, K, h⟩ := exists_F_sub_one hα hβ hc₄
    refine ⟨∑ N ∈ range K, ∑ j : Fin N, ‖F α β N (θ α β N j)‖ + (1 + C / c₄), fun N j => ?_⟩
    have h0 : 0 ≤ ∑ N ∈ range K, ∑ j : Fin N, ‖F α β N (θ α β N j)‖ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _
    rcases lt_or_ge N K with hN | hN
    · refine le_add_of_le_of_nonneg ((single_le_sum (f := fun j : Fin N => ‖F α β N (θ α β N j)‖) (fun _ _ => norm_nonneg _) (mem_univ j)).trans
        (single_le_sum (f := fun N => ∑ j : Fin N, ‖F α β N (θ α β N j)‖) (fun _ _ => sum_nonneg fun _ _ => norm_nonneg _) (mem_range.2 hN))) (by positivity)
    · have h1 : c₄ ≤ N * Real.sin (θ α β N j) := (le_mul_of_one_le_right hc₄.le (one_le_ℓ j)).trans (hsin N j).1
      have h2 := (h N hN).2 _ (θ_mem hα hβ j) h1
      have h3 := norm_le_norm_add_norm_sub (1 : ℂ) (F α β N (θ α β N j))
      rw [norm_one, norm_sub_rev] at h3
      have h4 : C / (N * Real.sin (θ α β N j)) ≤ C / c₄ := by gcongr
      linarith
  -- the position of the label
  have hlab (i) (k : ℕ) (hk : k.size ≤ n i - 1) : 2 * k < 2 ^ n i := by
    have h1 := Nat.lt_size_self k
    have h2 : 2 ^ k.size ≤ 2 ^ (n i - 1) := Nat.pow_le_pow_right two_pos hk
    have h3 : 2 ^ n i = 2 * 2 ^ (n i - 1) := by rw [← pow_succ', Nat.sub_add_cancel (hn i)]
    omega
  have hang (N k : ℕ) (hk : 2 * k < N) : k ≤ ℓ (⟨k, by omega⟩ : Fin N) := by
    have : (2 * k : ℝ) < N := by exact_mod_cast hk
    exact le_min (by simp) (by dsimp only; linarith)
  have hval (N k : ℕ) (hk : k < N) : ν α β N * node α β N k / (k + 1 / 2) - Real.pi = (χ α - argF N (α, β, θ α β N ⟨k, hk⟩)) / (k + 1 / 2) := by
    rw [node, dite_eq_left hk, argF_node hα hβ]; field_simp; ring
  have h2 (k : ℕ) : (1 / 2 : ℝ) ≤ k + 1 / 2 := by linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]
  have hχ (N k : ℕ) (hk : k < N) : |χ α - argF N (α, β, θ α β N ⟨k, hk⟩)| ≤ |χ α| + C₅ :=
    (abs_sub _ _).trans (add_le_add le_rfl (hφ N ⟨k, hk⟩))
  have hB₁0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ 1 0)
  -- the conditions on the size of the label
  have hcond (N k M : ℕ) (hk : k < N) (a : ℝ) (hka : a / 2 ≤ k) (ha : k ≤ a) (haN : 2 * a ≤ N)
      (hM : (4 * C₁ / c₄ + 2 * C₃ / c₄) * (M + 1) ≤ a) :
      |argF N (α, β, θ α β N ⟨k, hk⟩)| < Real.pi / 2 ∧
      ‖F α β N (θ α β N ⟨k, hk⟩) - g α β N * Fs α β M (ν α β N) (z (θ α β N ⟨k, hk⟩))‖ ≤ g α β N * (C₂ * (1 / 2) ^ M) := by
    have hθ := θ_mem hα hβ (⟨k, hk⟩ : Fin N)
    have hs := Real.sin_pos_of_mem_Ioo hθ
    have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
    have h3 : c₄ * (a / 2) ≤ N * Real.sin (θ α β N ⟨k, hk⟩) := by
      refine le_trans ?_ (hsin N ⟨k, hk⟩).1
      exact mul_le_mul_of_nonneg_left (le_min (by dsimp only; linarith) (by dsimp only; linarith)) hc₄.le
    have h4 : 4 * C₁ / c₄ * (M + 1) ≤ a := le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)) hM
    have h5 : 2 * C₃ / c₄ ≤ a := by
      have h6 : 0 ≤ 4 * C₁ / c₄ := by positivity
      have h7 : 0 ≤ 2 * C₃ / c₄ := by positivity
      nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
    rw [div_mul_eq_mul_div, div_le_iff₀ hc₄] at h4
    rw [div_le_iff₀ hc₄] at h5
    have h6 := ν_ge hα hβ (show 1 ≤ N by omega)
    refine ⟨(harg N _ hθ (by linarith)).1, ?_⟩
    refine (hfar M N _ hθ (by nlinarith)).trans (le_of_eq ?_)
    rw [one_div_pow]; ring
  obtain ⟨B, hB⟩ : ∃ B, Real.pi + 2 * (|χ α| + C₅) + B₁ + 11 ≤ B := ⟨_, le_rfl⟩
  obtain ⟨C₀, hC₀⟩ : ∃ C₀, |C₆| + (4 * C₁ / c₄ + 2 * C₃ / c₄) + 18 + 20 * C₂ + (|χ α| + C₅) + C₃ / c₄ * (B₁ + 1) + 3 ≤ C₀ := ⟨_, le_rfl⟩
  have hπ := Real.pi_pos
  have hχ0 := abs_nonneg (χ α)
  have h3 : 0 ≤ |C₆| := abs_nonneg _
  have h4 : 0 ≤ 4 * C₁ / c₄ + 2 * C₃ / c₄ := by positivity
  have h5 : 0 ≤ C₃ / c₄ * (B₁ + 1) := by positivity
  have hscale (i : I) (j M : ℕ) (hj : j ≤ n i - 1) (hM : C₀ * (M + 1) ≤ 2 ^ j) : NodeScale α β M (2 ^ n i) (2 ^ j : ℝ) (Real.pi * 2 ^ j / ν α β (2 ^ n i)) ∧
      (4 * C₁ / c₄ + 2 * C₃ / c₄) * (M + 1) ≤ 2 ^ j ∧ (2 * 2 ^ j : ℝ) ≤ (2 ^ n i : ℕ) := by
    have h6 : (0 : ℝ) ≤ M + 1 := by positivity
    have h7 : (2 * 2 ^ j : ℝ) ≤ (2 ^ n i : ℕ) := by
      push_cast; rw [← pow_succ']; exact pow_le_pow_right₀ one_le_two (by have := hn i; omega)
    exact ⟨hC₆ M _ _ ((mul_le_mul_of_nonneg_right (by linarith [le_abs_self C₆]) h6).trans hM) h7,
      (mul_le_mul_of_nonneg_right (by linarith) h6).trans hM, h7⟩
  have hman (j k : ℕ) (hk : k.size = j) (h : k ≠ 0) : (2 ^ j / 2 : ℝ) ≤ k ∧ (k : ℝ) ≤ 2 ^ j := by
    obtain ⟨h6, h7⟩ := man_mem h
    rw [hk] at h6 h7
    rw [le_div_iff₀ (by positivity)] at h6; rw [div_le_one (by positivity)] at h7
    exact ⟨by linarith, h7⟩
  have hk0 (j k M : ℕ) (hk : k.size = j) (hM : C₀ * (M + 1) ≤ 2 ^ j) : k ≠ 0 := by
    rintro rfl
    rw [Nat.size_zero] at hk
    rw [← hk, pow_zero] at hM
    nlinarith [(M.cast_nonneg : (0 : ℝ) ≤ M)]
  have hcast (j : ℕ) (t : ℝ) : (2 ^ j * t : ℂ) = ((2 ^ j : ℝ) : ℂ) * t := by push_cast; rfl
  constructor
  · have h6 (i) (k : ℕ) (hk : k.size ≤ n i - 1) : |ν α β (2 ^ n i) * node α β (2 ^ n i) k / (k + 1 / 2) - Real.pi| ≤ (|χ α| + C₅) / (k + 1 / 2) := by
      have h7 := hlab i k hk
      rw [hval _ k (by omega), abs_div, abs_of_pos (a := (k + 1 / 2 : ℝ)) (by linarith [h2 k])]
      exact div_le_div_of_nonneg_right (hχ _ k (by omega)) (by linarith [h2 k])
    refine .of_bounds hp (L := fun _ => Real.pi) (B := B) (C₀ := C₀) (fun i k hk => ?_) (fun i => by rw [abs_of_pos hπ]; linarith) (fun i k h0 hk => ?_)
      (fun M i => gθ α β M (2 ^ n i) M) fun i j M hj hM => ⟨fun t ht => ?_, fun k hk => ?_⟩
    · have h7 : (|χ α| + C₅) / (k + 1 / 2) ≤ 2 * (|χ α| + C₅) := by
        rw [div_le_iff₀ (by linarith [h2 k])]; nlinarith [h2 k]
      have := abs_sub_abs_le_abs_sub (ν α β (2 ^ n i) * node α β (2 ^ n i) k / (k + 1 / 2)) Real.pi
      rw [abs_of_pos hπ] at this
      linarith [h6 i k hk]
    · have h7 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
      exact (h6 i k hk).trans (div_le_div₀ (by linarith) (by linarith) h7 (by linarith))
    · rw [hcast]
      exact ⟨((hscale i j M hj hM).1.gθ_spec ht M).1, fun w hw => (((hscale i j M hj hM).1.gθ_spec ht M).2 w hw).trans (by linarith)⟩
    · obtain ⟨h7, h8, h9⟩ := hscale i j M hj hM
      have h10 := hlab i k (hk ▸ hj)
      obtain ⟨h11, h12⟩ := hman j k hk (hk0 j k M hk hM)
      obtain ⟨h13, h14⟩ := hcond _ k M (by omega) _ h11 h12 h9 h8
      have h15 := (h7.values hα hβ (k := ⟨k, by omega⟩) h11 h12 hC₂ h14 h13 M).1
      rw [node, dite_eq_left (by omega)]
      refine h15.trans ?_
      have h16 : (0 : ℝ) < (1 / 2) ^ M := by positivity
      nlinarith
  · have h6 (i) (k : ℕ) (hk : k.size ≤ n i - 1) : ‖F α β (2 ^ n i) (node α β (2 ^ n i) k)‖ ≤ B₁ := by
      rw [node, dite_eq_left (by have := hlab i k hk; omega)]; exact hB₁ _ _
    refine .of_bounds hp (L := fun _ => 1) (B := B) (C₀ := C₀) (fun i k hk => ?_) (fun i => by rw [abs_one]; linarith) (fun i k h0 hk => ?_)
      (fun M i => gF α β M (2 ^ n i) M) fun i j M hj hM => ⟨fun t ht => ?_, fun k hk => ?_⟩
    · rw [abs_of_nonneg (norm_nonneg _)]; linarith [h6 i k hk]
    · have h7 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h8 := hlab i k hk
      have h9 := hang _ k h8
      have h10 := (hsin (2 ^ n i) ⟨k, by omega⟩).1
      have h11 : c₄ * k ≤ (2 ^ n i : ℕ) * Real.sin (θ α β (2 ^ n i) ⟨k, by omega⟩) := (mul_le_mul_of_nonneg_left h9 hc₄.le).trans h10
      have h12 := h6 i k hk
      rw [node, dite_eq_left (by omega)] at h12 ⊢
      have h13 : C₃ / c₄ ≤ C₀ := (le_mul_of_one_le_right (by positivity) (by linarith : 1 ≤ B₁ + 1)).trans (by linarith)
      rw [le_div_iff₀ h7]
      rcases le_total C₃ ((2 ^ n i : ℕ) * Real.sin (θ α β (2 ^ n i) ⟨k, by omega⟩)) with h14 | h14
      · have h15 := (harg _ _ (θ_mem hα hβ ⟨k, by omega⟩) h14).2.2
        have h16 : C₃ / ((2 ^ n i : ℕ) * Real.sin (θ α β (2 ^ n i) ⟨k, by omega⟩)) ≤ C₃ / (c₄ * k) := by gcongr
        have h17 := (abs_norm_sub_norm_le (F α β (2 ^ n i) (θ α β (2 ^ n i) ⟨k, by omega⟩)) 1).trans (h15.trans h16)
        rw [norm_one] at h17
        calc _ ≤ C₃ / (c₄ * k) * k := by gcongr
          _ = C₃ / c₄ := by field_simp
          _ ≤ _ := h13
      · have h15 : (k : ℝ) ≤ C₃ / c₄ := by rw [le_div_iff₀ hc₄]; linarith
        have h16 : |‖F α β (2 ^ n i) (θ α β (2 ^ n i) ⟨k, by omega⟩)‖ - 1| ≤ B₁ + 1 := by
          rw [abs_le]; constructor <;> linarith [norm_nonneg (F α β (2 ^ n i) (θ α β (2 ^ n i) ⟨k, by omega⟩))]
        calc _ ≤ (B₁ + 1) * (C₃ / c₄) := mul_le_mul h16 h15 h7.le (by linarith)
          _ ≤ _ := by linarith
    · rw [hcast]
      exact ⟨((hscale i j M hj hM).1.gF_spec ht M).1, fun w hw => (((hscale i j M hj hM).1.gF_spec ht M).2 w hw).trans (by linarith)⟩
    · obtain ⟨h7, h8, h9⟩ := hscale i j M hj hM
      have h10 := hlab i k (hk ▸ hj)
      obtain ⟨h11, h12⟩ := hman j k hk (hk0 j k M hk hM)
      obtain ⟨h13, h14⟩ := hcond _ k M (by omega) _ h11 h12 h9 h8
      have h15 := (h7.values hα hβ (k := ⟨k, by omega⟩) h11 h12 hC₂ h14 h13 M).2
      rw [node, dite_eq_left (by omega)]
      refine h15.trans ?_
      have h16 : (0 : ℝ) < (1 / 2) ^ M := by positivity
      nlinarith

end Jacobi
