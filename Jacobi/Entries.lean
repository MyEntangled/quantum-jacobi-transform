import Jacobi.FarGood
import Jacobi.Near
import Jacobi.NodeTame

open Finset

noncomputable section

namespace Jacobi

variable {α β : ℝ}

/-! ### The entries with fixed-point arithmetic -/

lemma size_bounds (i : ℕ) : (2 : ℝ) ^ i.size / 2 ≤ i + 1 ∧ (i : ℝ) + 1 ≤ 2 ^ i.size := by
  have h1 : ((i + 1 : ℕ) : ℝ) ≤ (2 ^ i.size : ℕ) := by exact_mod_cast Nat.lt_size_self i
  push_cast at h1
  refine ⟨?_, h1⟩
  rcases eq_or_ne i 0 with rfl | hi
  · norm_num
  · linarith [(le_div_iff₀ (by positivity)).1 (man_mem hi).1]

/-- The nodes in the first half -/
lemma exists_node_bounds (hα : -1 < α) (hβ : -1 < β) : ∃ c > 0, ∃ C > 0, ∀ n i : ℕ, i < 2 ^ n →
    c * 2 ^ i.size ≤ 2 ^ (n + 1) * Real.sin (node α β (2 ^ (n + 1)) i) ∧ 2 ^ (n + 1) * node α β (2 ^ (n + 1)) i ≤ C * 2 ^ i.size ∧
      node α β (2 ^ (n + 1)) i ∈ Set.Ioo 0 (Real.pi - c) := by
  obtain ⟨c, hc, _, -, hsin⟩ := exists_sin_node hα hβ
  obtain ⟨C, hC, hφ⟩ := exists_argF_node_bound hα hβ
  have hπ := Real.pi_pos
  refine ⟨c / 4, by positivity, 2 * (Real.pi + |χ α| + C), by positivity, fun n i hi => ?_⟩
  have hN : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' _ _
  set N := 2 ^ (n + 1)
  have hiN : i < N := by omega
  have hN0 : (0 : ℝ) < N := by positivity
  have hN' : (2 : ℝ) ^ (n + 1) = N := by simp [N]
  obtain ⟨h1, h2⟩ := size_bounds i
  have h3 (j : ℕ) (hj : j < 2 ^ n) : (j : ℝ) + 1 ≤ ℓ (⟨j, by omega⟩ : Fin N) := by
    have : ((2 * j + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * j + 1 ≤ N)
    push_cast at this
    exact le_min le_rfl (by dsimp only; linarith)
  have h4 := θ_mem hα hβ (⟨i, hiN⟩ : Fin N)
  have h5 := (mul_le_mul_of_nonneg_left (h3 i hi) hc.le).trans (hsin N ⟨i, hiN⟩).1
  rw [hN', node_eq (α := α) (β := β) (⟨i, hiN⟩ : Fin N)]
  refine ⟨by nlinarith, ?_, h4.1, ?_⟩
  · have h6 := argF_node hα hβ (⟨i, hiN⟩ : Fin N)
    have h7 := (abs_le.1 (hφ N ⟨i, hiN⟩)).1
    have h8 := ν_ge hα hβ (show 1 ≤ N by omega)
    have h9 := le_abs_self (χ α)
    dsimp only at h6
    have h10 : (N : ℝ) / 2 * θ α β N ⟨i, hiN⟩ ≤ (Real.pi + |χ α| + C) * (i + 1) := by
      have h11 := mul_le_mul_of_nonneg_right h8 h4.1.le
      have h12 : (0 : ℝ) ≤ i := i.cast_nonneg
      nlinarith [abs_nonneg (χ α)]
    nlinarith [abs_nonneg (χ α)]
  · have h6 : 2 ^ n - 1 < N := by omega
    have h7 : θ α β N ⟨i, hiN⟩ ≤ θ α β N ⟨2 ^ n - 1, h6⟩ := (isNodes_θ hα hβ N).1.monotone (Fin.mk_le_mk.2 (by omega))
    have h8 := θ_mem hα hβ (⟨2 ^ n - 1, h6⟩ : Fin N)
    have h9 := (mul_le_mul_of_nonneg_left (h3 (2 ^ n - 1) (by have : 0 < 2 ^ n := by positivity
                                                              omega)) hc.le).trans (hsin N ⟨2 ^ n - 1, h6⟩).1
    have h10 := Real.sin_lt (sub_pos.2 h8.2)
    rw [Real.sin_pi_sub] at h10
    have h11 : ((2 ^ n - 1 : ℕ) : ℝ) + 1 = N / 2 := by
      rw [Nat.cast_sub Nat.one_le_two_pow, hN]; push_cast; ring
    rw [h11] at h9
    have h12 : c / 2 ≤ Real.sin (θ α β N ⟨2 ^ n - 1, h6⟩) := by
      by_contra h; push Not at h; nlinarith
    linarith

/-- The signal, written with the hypergeometric series -/
lemma S_near (hα : -1 < α) (hβ : -1 < β) (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi) : S α β k θ =
    √(Real.pi / 2) * 2 ^ ρ α β * Real.cos (θ / 2) ^ (β + 1 / 2) * ((P k α β).eval 1 / √(h α β k) / (max k 1 : ℕ) ^ (α + 1 / 2)) *
      ((max k 1 : ℕ) * Real.sin (θ / 2)) ^ (α + 1 / 2) * ((P k α β).eval (1 - 2 * Real.sin (θ / 2) ^ 2) / (P k α β).eval 1) := by
  have h1 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2, Real.pi_pos]⟩
  have h2 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have h3 : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
    rw [← Real.cos_two_mul_eq_one_sub]; congr 1; ring
  have h4 : (0 : ℝ) < (max k 1 : ℕ) := by exact_mod_cast lt_of_lt_of_le one_pos (le_max_right k 1)
  have h5 {s : ℝ} (hs : 0 < s) (γ : ℝ) : (s ^ (γ + 1 / 2)) ^ 2 = (s ^ 2) ^ γ * s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le, ← Real.rpow_add_one hs.ne']
    congr 1; push_cast; ring
  have h6 : ((2 : ℝ) ^ ρ α β) ^ 2 = 2 ^ α * 2 ^ β * 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_add two_pos, ← Real.rpow_add_one two_ne_zero, ρ]
    congr 1; push_cast; ring
  have h7 : √(w α β (Real.cos θ) * Real.sin θ) = 2 ^ ρ α β * Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) := by
    refine Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity) |>.2 ?_
    rw [← sq, mul_pow, mul_pow, h5 h1, h5 h2, h6, w, show 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 by rw [h3]; ring,
      show 1 + Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 by rw [h3, Real.cos_sq']; ring, Real.mul_rpow two_pos.le (by positivity),
      Real.mul_rpow two_pos.le (by positivity), show Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) by rw [← Real.sin_two_mul]; congr 1; ring]
    ring
  have h8 := (eval_one_P_pos k hα β).ne'
  have h9 : ((max k 1 : ℕ) : ℝ) ^ (α + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
  rw [S, mul_assoc (Real.pi / 2), Real.sqrt_mul (by positivity), h7, eval_p hα hβ, Real.mul_rpow h4.le h1.le, ← h3]
  field_simp

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)}

/-- Two labels `k < 2 ^ (n + 1)` and `i < 2 ^ n` whose product is not far from `2 ^ (n + 1)` -/
structure Pair (S : Setting X) (D : ∀ ι, Set (X ι)) (n : I → ℕ) (k i : ∀ ι, X ι → ℕ) : Prop where
  lk : Label S D k
  li : Label S D i
  q : Good S D fun ι x _ => (((k ι x).size + (i ι x).size - (n ι + 1) : ℤ) : ℝ)
  bound : ∃ B : ℕ, ∀ ι, ∀ x ∈ D ι, |((k ι x).size + (i ι x).size - (n ι + 1) : ℤ)| ≤ B * S.p ι
  k_lt : ∀ ι, ∀ x ∈ D ι, k ι x < 2 ^ (n ι + 1)
  i_lt : ∀ ι, ∀ x ∈ D ι, i ι x < 2 ^ n ι

namespace Pair

variable {n : I → ℕ} {k i : ∀ ι, X ι → ℕ} (H : Pair S D n k i)

include H

lemma mono {D' : ∀ i, Set (X i)} (hD : ∀ i, D' i ⊆ D i) : Pair S D' n k i :=
  ⟨H.lk.mono hD, H.li.mono hD, H.q.mono hD, H.bound.imp fun _ h ι x hx => h ι x (hD ι hx), fun ι x hx => H.k_lt ι x (hD ι hx), fun ι x hx => H.i_lt ι x (hD ι hx)⟩

lemma rpow (a : ℝ) : Good S D fun ι x _ => ((2 : ℝ) ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) ^ a := by
  obtain ⟨B, hB⟩ := H.bound
  refine (Good.int_table H.q hB (fun _ j _ => ((2 : ℝ) ^ j) ^ a) fun _ => ⟨B * ⌈|a|⌉₊, fun ι j hj m _ => ?_⟩).congr fun ι x hx _ => ?_
  · have h1 : |(j : ℝ)| ≤ B * S.p ι := by exact_mod_cast hj
    rw [abs_of_pos (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul two_pos.le, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ((le_abs_self _).trans ?_)
    rw [abs_mul]; push_cast
    calc |(j : ℝ)| * |a| ≤ B * S.p ι * ⌈|a|⌉₊ := mul_le_mul h1 (Nat.le_ceil _) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero]
    norm_cast

lemma i_scale : Good S D fun ι x _ => 2 ^ (i ι x).size / 2 ^ (n ι + 1) :=
  ((H.rpow 1).mul H.lk.two_pow_neg).congr fun ι x _ _ => by rw [Real.rpow_one]; field_simp

lemma k_scale : Good S D fun ι x _ => 2 ^ (k ι x).size / 2 ^ (n ι + 1) :=
  ((H.rpow 1).mul H.li.two_pow_neg).congr fun ι x _ _ => by rw [Real.rpow_one]; field_simp

lemma size_i_le {ι : I} {x : X ι} (hx : x ∈ D ι) : (i ι x).size ≤ n ι := Nat.size_le.2 (H.i_lt ι x hx)

lemma size_k_le {ι : I} {x : X ι} (hx : x ∈ D ι) : (k ι x).size ≤ n ι + 1 := Nat.size_le.2 (H.k_lt ι x hx)

lemma node (hα : -1 < α) (hβ : -1 < β) : Good S D fun ι x _ => 2 ^ (n ι + 1) / 2 ^ (i ι x).size * node α β (2 ^ (n ι + 1)) (i ι x) := by
  have h1 := (tame_nodes hα hβ (p := S.p) (n := fun ι => n ι + 1) S.one_le (fun _ => Nat.le_add_left _ _)).1.good H.li fun ι x hx => H.size_i_le hx
  have hν (ι) : (2 : ℝ) ^ (n ι + 1) / 2 ≤ ν α β (2 ^ (n ι + 1)) := by
    have := ν_ge hα hβ (Nat.one_le_two_pow (n := n ι + 1)); push_cast at this; exact this
  have h2 : Good S D fun ι _ _ => 2 ^ (n ι + 1) / ν α β (2 ^ (n ι + 1)) := .const (fun ι _ => 2 ^ (n ι + 1) / ν α β (2 ^ (n ι + 1))) fun _ => ⟨1, fun ι _ _ => by
    have h3 := hν ι
    have h4 : (0 : ℝ) < 2 ^ (n ι + 1) := by positivity
    rw [abs_of_nonneg (div_nonneg h4.le (by linarith)), one_mul, div_le_iff₀ (by linarith)]
    have h5 : (2 : ℝ) ^ 1 ≤ 2 ^ S.p ι := pow_le_pow_right₀ one_le_two (S.one_le ι)
    nlinarith⟩
  refine ((h1.mul (H.li.man.add (H.li.two_pow_neg.const_mul (1 / 2)))).mul h2).congr fun ι x _ _ => ?_
  have h3 : ν α β (2 ^ (n ι + 1)) ≠ 0 := by have := hν ι; have : (0 : ℝ) < 2 ^ (n ι + 1) := by positivity
                                            linarith
  have h4 : (i ι x : ℝ) + 1 / 2 ≠ 0 := by positivity
  field_simp

lemma angle (hα : -1 < α) (hβ : -1 < β) : Good S D fun ι x _ => Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) :=
  ((H.node hα hβ).mul H.i_scale).congr fun ι x _ _ => by field_simp

lemma sin (hα : -1 < α) (hβ : -1 < β) (a : ℝ) :
    Good S D fun ι x _ => 2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (a * Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) := by
  obtain ⟨c, hc, C, hC, hb⟩ := exists_node_bounds hα hβ
  have h1 (w : ℂ) : AnalyticAt ℂ (fun w => dslope Complex.sin 0 (a * w)) w := by
    have h2 : Differentiable ℂ (dslope Complex.sin 0) := by
      rw [← differentiableOn_univ, Complex.differentiableOn_dslope Filter.univ_mem]; exact Complex.differentiable_sin.differentiableOn
    exact (h2.comp (by fun_prop : Differentiable ℂ fun w : ℂ => a * w)).analyticAt w
  refine (((H.node hα hβ).const_mul a).mul (Good.holo (a := 0) (b := Real.pi) (fun t _ => h1 t) (H.angle hα hβ) fun ι x hx => ?_)).congr fun ι x _ _ => ?_
  · have h2 := (hb _ _ (H.i_lt ι x hx)).2.2; exact ⟨h2.1.le, h2.2.le.trans (by linarith)⟩
  · set θ := Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)
    have h2 := sub_smul_dslope Complex.sin 0 ((a * θ : ℝ) : ℂ)
    rw [sub_zero, Complex.sin_zero, sub_zero, smul_eq_mul] at h2
    have h3 := congrArg Complex.re h2
    rw [Complex.re_ofReal_mul, ← Complex.ofReal_sin, Complex.ofReal_re] at h3
    push_cast at h3
    rw [← h3]; ring

lemma near (hα : -1 < α) (hβ : -1 < β) {C₂ : ℕ} (hT : ∀ ι, ∀ x ∈ D ι, (2 : ℝ) ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1) ≤ C₂ * S.p ι) :
    Good S D fun ι x _ => Jacobi.S α β (k ι x) (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) := by
  obtain ⟨c, hc, C, hC, hb⟩ := exists_node_bounds hα hβ
  have hσ := H.sin hα hβ (1 / 2)
  have hT1 := (H.rpow 1).congr (g := fun ι x _ => (2 : ℝ) ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) fun ι x _ _ => Real.rpow_one _
  -- the bounds
  have key (ι) (x) (hx : x ∈ D ι) : Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) ∈ Set.Ioo 0 (Real.pi - c) ∧
      2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (1 / 2 * Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) ∈ Set.Icc (c / 2) (C / 2) := by
    obtain ⟨h1, h2, h3⟩ := hb _ _ (H.i_lt ι x hx)
    set θ := Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)
    have h4 : 0 < Real.sin (1 / 2 * θ) := Real.sin_pos_of_mem_Ioo ⟨by linarith [h3.1], by linarith [h3.2, h3.1]⟩
    have h5 := Real.sin_lt (show 0 < 1 / 2 * θ by linarith [h3.1])
    have h6 : Real.sin θ ≤ 2 * Real.sin (1 / 2 * θ) := by
      rw [show θ = 2 * (1 / 2 * θ) by ring, Real.sin_two_mul, show 1 / 2 * (2 * (1 / 2 * θ)) = 1 / 2 * θ by ring]
      nlinarith [Real.cos_le_one (1 / 2 * θ)]
    have h7 : (0 : ℝ) < 2 ^ (i ι x).size := by positivity
    have h8 : (0 : ℝ) < 2 ^ (n ι + 1) := by positivity
    refine ⟨h3, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ h7]; nlinarith
    · rw [div_mul_eq_mul_div, div_le_iff₀ h7]; nlinarith
  have hsin : Good S D fun ι x _ => Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2) :=
    (hσ.mul H.i_scale).congr fun ι x _ _ => by rw [one_div_mul_eq_div]; field_simp
  have hκ : Good S D fun ι x _ => k ι x * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2) :=
    ((H.lk.man.mul hσ).mul hT1).congr fun ι x _ _ => by rw [one_div_mul_eq_div]; field_simp
  -- the series
  have h1 := good_near (β := β) hα (k := k) (y := fun ι x => Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2) ^ 2) (B := ⌈C⌉₊ * C₂)
    ((hκ.mul hκ).congr fun _ _ _ _ => by ring) ((hκ.mul hsin).congr fun _ _ _ _ => by ring) ((hsin.mul hsin).congr fun _ _ _ _ => by ring)
    (fun ι x _ => ⟨by positivity, by rw [sq_le_one_iff_abs_le_one]; exact Real.abs_sin_le_one _⟩) fun ι x hx => by
      obtain ⟨h1, h2, h3⟩ := key ι x hx
      have h4 : (k ι x : ℝ) ≤ 2 ^ (k ι x).size := by exact_mod_cast (Nat.lt_size_self _).le
      have h5 : (0 : ℝ) < 2 ^ (k ι x).size := by positivity
      have h6 : k ι x * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2) = k ι x / 2 ^ (k ι x).size *
          (2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (1 / 2 * Jacobi.node α β (2 ^ (n ι + 1)) (i ι x))) *
            ((2 : ℝ) ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) := by rw [one_div_mul_eq_div]; field_simp
      rw [← mul_pow, h6]
      have h7 := Nat.le_ceil C
      have h8 := hT ι x hx
      refine pow_le_pow_left₀ (mul_nonneg (mul_nonneg (by positivity) (by linarith)) (by positivity)) ?_ 2
      calc _ ≤ 1 * ⌈C⌉₊ * (C₂ * S.p ι : ℝ) := by
            refine mul_le_mul (mul_le_mul ((div_le_one h5).2 h4) (by linarith) (by linarith) zero_le_one) h8 (by positivity) (by positivity)
        _ = _ := by push_cast; ring
  -- the other factors
  have h2 := (tame_H hα hβ S.one_le fun ι => n ι + 1).good H.lk fun ι x hx => H.size_k_le hx
  have h3 : Good S D fun ι x _ => Real.cos (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2) ^ (β + 1 / 2) := by
    refine (Good.holo (φ := fun w => Complex.cos (w / 2) ^ ((β + 1 / 2 : ℝ) : ℂ)) (a := 0) (b := Real.pi - c) (fun t ht => ?_) (H.angle hα hβ)
      fun ι x hx => ⟨(key ι x hx).1.1.le, (key ι x hx).1.2.le⟩).congr fun ι x hx _ => ?_
    · refine AnalyticAt.cpow (Differentiable.analyticAt (by fun_prop) _) analyticAt_const ?_
      rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_cos, Complex.ofReal_mem_slitPlane]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    · have h4 : 0 ≤ Real.cos (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2) :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [(key ι x hx).1.1, Real.pi_pos], by linarith [(key ι x hx).1.2]⟩).le
      rw [← Complex.ofReal_re (_ ^ _), Complex.ofReal_cpow h4]; push_cast; rfl
  have h4 : Good S D fun ι x _ => (max (k ι x) 1 : ℕ) / 2 ^ (k ι x).size := by
    refine (H.lk.man.add (H.lk.table 1 (fun _ j _ => if j = 0 then 1 else 0) fun _ => ⟨0, fun _ _ _ _ _ => by split_ifs <;> simp⟩)).congr fun ι x _ _ => ?_
    have h5 := S.one_le ι
    rcases Nat.eq_zero_or_pos (k ι x) with h | h
    · simp [h]
    · rw [ite_eq_right, add_zero, max_eq_left h]
      have := Nat.size_pos.2 h
      omega
  have h5 (ι) (x) : ((max (k ι x) 1 : ℕ) : ℝ) / 2 ^ (k ι x).size ∈ Set.Icc (1 / 2) 1 := by
    rcases Nat.eq_zero_or_pos (k ι x) with h | h
    · simp only [h, zero_le, sup_of_le_right, Nat.cast_one, Nat.size_zero, pow_zero, div_one]; constructor <;> norm_num
    · rw [max_eq_left h]; exact man_mem h.ne'
  have h6 : Good S D fun ι x _ => ((max (k ι x) 1 : ℕ) * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) / 2)) ^ (α + 1 / 2) := by
    have h7 := h4.mul hσ
    refine ((Good.holo (φ := fun w => w ^ ((α + 1 / 2 : ℝ) : ℂ)) (a := c / 4) (b := C / 2) (fun t ht => ?_) h7
      fun ι x hx => ?_).mul (H.rpow (α + 1 / 2))).congr fun ι x hx _ => ?_
    · exact AnalyticAt.cpow analyticAt_id analyticAt_const (Complex.ofReal_mem_slitPlane.2 (by linarith [ht.1]))
    · obtain ⟨h7, h8⟩ := h5 ι x
      obtain ⟨-, h9, h10⟩ := key ι x hx
      constructor <;> nlinarith
    · obtain ⟨h7, h8⟩ := h5 ι x
      obtain ⟨-, h9, h10⟩ := key ι x hx
      have h11 : 0 ≤ ((max (k ι x) 1 : ℕ) : ℝ) / 2 ^ (k ι x).size * (2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (1 / 2 * Jacobi.node α β (2 ^ (n ι + 1)) (i ι x))) :=
        mul_nonneg (by linarith) (by linarith)
      rw [← Complex.ofReal_cpow h11, Complex.ofReal_re, ← Real.mul_rpow h11 (by positivity)]
      congr 1; rw [one_div_mul_eq_div]; field_simp
  refine ((((h3.const_mul (√(Real.pi / 2) * 2 ^ ρ α β)).mul h2).mul h6).mul h1).congr fun ι x hx _ => ?_
  rw [S_near hα hβ _ ⟨(key ι x hx).1.1, by linarith [(key ι x hx).1.2]⟩]

lemma far_approx (hα : -1 < α) (hβ : -1 < β) (A : ℕ) : ∃ C₂ : ℕ, ∀ D' : ∀ ι, Set (X ι), (∀ ι, D' ι ⊆ D ι) →
    (∀ ι, ∀ x ∈ D' ι, (C₂ * S.p ι : ℝ) ≤ 2 ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) →
      ∃ f : ∀ ι, X ι → ℝ, Good S D' (fun ι x _ => f ι x) ∧
        ∀ ι, ∀ x ∈ D' ι, |Jacobi.S α β (k ι x) (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) - f ι x| ≤ 1 / 2 ^ (A * S.p ι) := by
  obtain ⟨c, hc, C, hC, hb⟩ := exists_node_bounds hα hβ
  obtain ⟨C₁, hC₁, C₃, hC₃, hfar⟩ := Jacobi.far hα hβ
  have hg := (tame_g hα hβ S.one_le fun ι => n ι + 1).good H.lk fun ι x hx => H.size_k_le hx
  obtain ⟨K, hK⟩ := hg.bounded 1
  obtain ⟨A', hA'⟩ : ∃ A', A' = A + K + ⌈C₃⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨C₂, hC₂⟩ : ∃ C₂ : ℕ, 4 * C₁ * (A' + 1) / c + 8 * A' + 4 * |ρ α β| + 1 ≤ C₂ := ⟨_, Nat.le_ceil _⟩
  have hc₂ : 0 ≤ 4 * C₁ * (A' + 1) / c := by positivity
  have hρ := abs_nonneg (ρ α β)
  refine ⟨C₂, fun D' hD hT => ?_⟩
  have H' := H.mono hD
  have hμ := (H'.sin hα hβ 1).congr (g := fun ι x _ => 2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)))
    fun ι x _ _ => by rw [one_mul]
  have hθ := H'.angle hα hβ
  have hT1 := (H'.rpow 1).congr (g := fun ι x _ => (2 : ℝ) ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) fun ι x _ _ => Real.rpow_one _
  have hκ : Good S D' fun ι x _ => ν α β (k ι x) / 2 ^ (k ι x).size := (H'.lk.man.add (H'.lk.two_pow_neg.const_mul (ρ α β))).congr fun ι x _ _ => by
    rw [ν]; ring
  -- the bounds
  have key (ι) (x) (hx : x ∈ D' ι) : Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) ∈ Set.Ioo 0 (Real.pi - c) ∧
      2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) ∈ Set.Icc c C ∧
      ν α β (k ι x) / 2 ^ (k ι x).size ∈ Set.Icc (1 / 4) 2 ∧ (C₂ * S.p ι : ℝ) ≤ 2 ^ (k ι x).size := by
    obtain ⟨h1, h2, h3⟩ := hb _ _ (H.i_lt ι x (hD ι hx))
    have hp : (1 : ℝ) ≤ S.p ι := by exact_mod_cast S.one_le ι
    have h4 := hT ι x hx
    set θ := Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)
    have h5 := Real.sin_lt h3.1
    have h7 : (0 : ℝ) < 2 ^ (i ι x).size := by positivity
    have h8 : (0 : ℝ) < 2 ^ (n ι + 1) := by positivity
    have h9 : (2 : ℝ) ^ (i ι x).size ≤ 2 ^ (n ι + 1) := pow_le_pow_right₀ one_le_two ((H'.size_i_le hx).trans (Nat.le_succ _))
    have h10 : (C₂ * S.p ι : ℝ) ≤ 2 ^ (k ι x).size := h4.trans ((div_le_iff₀ h8).2 (mul_le_mul_of_nonneg_left h9 (by positivity)))
    have h11 : (C₂ : ℝ) ≤ C₂ * S.p ι := le_mul_of_one_le_right C₂.cast_nonneg hp
    have h12 : (0 : ℝ) < 2 ^ (k ι x).size := by positivity
    have h13 : k ι x ≠ 0 := fun h => by
      rw [h, Nat.size_zero, pow_zero] at h10
      nlinarith [(A'.cast_nonneg : (0 : ℝ) ≤ A'), (by rw [hA']; push_cast; linarith [(A.cast_nonneg : (0 : ℝ) ≤ A), (K.cast_nonneg : (0 : ℝ) ≤ K), ((⌈C₃⌉₊).cast_nonneg : (0 : ℝ) ≤ ⌈C₃⌉₊)] : (1 : ℝ) ≤ A')]
    obtain ⟨h14, h15⟩ := man_mem h13
    have h16 : |ρ α β / 2 ^ (k ι x).size| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos h12, div_le_iff₀ h12]; linarith [(A'.cast_nonneg : (0 : ℝ) ≤ A')]
    obtain ⟨h17, h18⟩ := abs_le.1 h16
    refine ⟨h3, ⟨?_, ?_⟩, ?_, h10⟩
    · rw [div_mul_eq_mul_div, le_div_iff₀ h7]; exact h1
    · rw [div_mul_eq_mul_div, div_le_iff₀ h7]; nlinarith
    · rw [ν, add_div]; constructor <;> linarith
  have hνs (ι) (x) (hx : x ∈ D' ι) : ν α β (k ι x) * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) =
      ν α β (k ι x) / 2 ^ (k ι x).size * (2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x))) *
        (2 ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) ∧
      C₁ * (A' + 1) * S.p ι ≤ ν α β (k ι x) * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) ∧ 2 * (A' * S.p ι) ≤ ν α β (k ι x) := by
    obtain ⟨-, ⟨h1, -⟩, ⟨h2, -⟩, h3⟩ := key ι x hx
    have h4 := hT ι x hx
    have h5 : ν α β (k ι x) * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) =
      ν α β (k ι x) / 2 ^ (k ι x).size * (2 ^ (n ι + 1) / 2 ^ (i ι x).size * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x))) *
        (2 ^ (k ι x).size * 2 ^ (i ι x).size / 2 ^ (n ι + 1)) := by field_simp
    have hp : (0 : ℝ) ≤ S.p ι := Nat.cast_nonneg _
    refine ⟨h5, ?_, ?_⟩
    · rw [h5]
      calc C₁ * (A' + 1) * S.p ι = 1 / 4 * c * (4 * C₁ * (A' + 1) / c * S.p ι) := by field_simp
        _ ≤ 1 / 4 * c * (C₂ * S.p ι) := by gcongr; linarith [(A'.cast_nonneg : (0 : ℝ) ≤ A')]
        _ ≤ _ := mul_le_mul (mul_le_mul h2 h1 hc.le (by linarith)) h4 (by positivity) (mul_nonneg (by linarith) (by linarith))
    · have h6 : (0 : ℝ) < 2 ^ (k ι x).size := by positivity
      rw [le_div_iff₀ h6] at h2
      have h7 : (8 * A' * S.p ι : ℝ) ≤ C₂ * S.p ι := mul_le_mul_of_nonneg_right (by linarith) hp
      linarith
  have hsin (ι) (x) (hx : x ∈ D' ι) : Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) ∈ Set.Ioo 0 Real.pi := ⟨(key ι x hx).1.1, by linarith [(key ι x hx).1.2]⟩
  have hinv : Good S D' fun ι x _ => S.p ι * (1 / (ν α β (k ι x) * Real.sin (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)))) := by
    have h1 := hκ.mul hμ
    refine (((Good.nat_mul 1).mul (Good.holo (φ := fun w => 1 / w) (a := c / 4) (b := 2 * C)
      (fun t ht => analyticAt_const.div analyticAt_id (by simpa using (by linarith [ht.1] : t ≠ 0))) h1 fun ι x hx => ?_)).mul (H'.rpow (-1))).congr fun ι x hx _ => ?_
    · obtain ⟨-, ⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := key ι x hx
      constructor <;> nlinarith
    · rw [(hνs ι x hx).1, Real.rpow_neg_one, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, Nat.cast_one, one_mul, ← one_div, mul_assoc, one_div_mul_one_div]
  have hY : GoodC S D' fun ι x _ => S.p ι * (1 / (ν α β (k ι x) * (1 - z (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)) ^ 2))) := by
    refine (((GoodC.const (Complex.I / 2)).mul (GoodC.exp hθ.neg)).mul (.ofReal hinv)).congr fun ι x hx _ => ?_
    set θ := Jacobi.node α β (2 ^ (n ι + 1)) (i ι x)
    have h1 : Complex.exp ((-θ : ℝ) * Complex.I) = (z θ)⁻¹ := by rw [z, ← Complex.exp_neg]; congr 1; push_cast; ring
    have h2 : z θ ≠ 0 := Complex.exp_ne_zero _
    rw [h1, one_sub_z_sq]
    push_cast
    field_simp
    rw [Complex.I_sq]; ring
  have hF := good_Fs (α := α) (β := β) (B := 1 / C₁) (M := fun ι => A' * S.p ι) (B' := A') (GoodC.exp hθ) (fun ι x _ => (norm_z _).le) (fun ι x hx => by
    rw [← norm_ne_zero_iff, show Complex.exp _ = z _ from rfl, norm_one_sub_z_sq (hsin ι x hx)]
    exact (mul_pos two_pos (Real.sin_pos_of_mem_Ioo (hsin ι x hx))).ne') hY (fun ι x hx => ?_) ((hinv.mul (hμ.mul H'.i_scale)).congr fun ι x hx _ => ?_)
    (by omega) (fun _ => le_rfl) fun ι x hx => (hνs ι x hx).2.2
  · refine ⟨fun ι x => (Complex.exp ((ν α β (k ι x) * Jacobi.node α β (2 ^ (n ι + 1)) (i ι x) - χ α : ℝ) * Complex.I) *
      (g α β (k ι x) * Fs α β (A' * S.p ι) (ν α β (k ι x)) (z (Jacobi.node α β (2 ^ (n ι + 1)) (i ι x))))).re,
      ((GoodC.exp ((((hκ.mul (H'.node hα hβ)).mul hT1).sub (.real (χ α))).congr fun ι x _ _ => ?_)).mul ((GoodC.ofReal (hg.mono hD)).mul hF)).1, fun ι x hx => ?_⟩
    · field_simp
    · rw [S_eq hα hβ (hsin ι x hx), ← Complex.sub_re, ← mul_sub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hp : (1 : ℝ) ≤ S.p ι := by exact_mod_cast S.one_le ι
      have h1 : C₁ * ((A' * S.p ι : ℕ) + 1) ≤ C₁ * (A' + 1) * S.p ι := by push_cast; nlinarith
      have h2 := hK ι 0 (by have := S.one_le ι; omega) x (hD ι hx)
      have h3 : C₃ ≤ 2 ^ (⌈C₃⌉₊ * S.p ι) := (Nat.le_ceil _).trans (Good.le_two_pow_mul _ ι)
      calc _ ≤ _ := hfar (A' * S.p ι) _ _ (hsin ι x hx) (h1.trans (hνs ι x hx).2.1)
        _ ≤ 2 ^ (K * S.p ι) * (2 ^ (⌈C₃⌉₊ * S.p ι) / 2 ^ (A' * S.p ι)) := mul_le_mul ((le_abs_self _).trans h2) (by gcongr) (by positivity) (by positivity)
        _ = 2 ^ (K * S.p ι + ⌈C₃⌉₊ * S.p ι) / 2 ^ (A' * S.p ι) := by rw [pow_add]; ring
        _ ≤ 1 / 2 ^ (A * S.p ι) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
          exact pow_le_pow_right₀ one_le_two (by rw [hA']; nlinarith)
  · obtain ⟨-, h1, h2⟩ := hνs ι x hx
    have hp : (1 : ℝ) ≤ S.p ι := by exact_mod_cast S.one_le ι
    have hs := Real.sin_pos_of_mem_Ioo (hsin ι x hx)
    have h3 : 0 < ν α β (k ι x) := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) h1) hs.le
    rw [norm_mul, norm_div, norm_mul, show Complex.exp _ = z _ from rfl, norm_one_sub_z_sq (hsin ι x hx), norm_one, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos h3, mul_one_div, div_le_div_iff₀ (by positivity) hC₁]
    have h4 : C₁ * S.p ι ≤ C₁ * (A' + 1) * S.p ι := by nlinarith [mul_nonneg (mul_nonneg hC₁.le (A'.cast_nonneg : (0 : ℝ) ≤ A')) (zero_le_one.trans hp)]
    linarith [mul_pos h3 hs]
  · obtain ⟨-, h1, h2⟩ := hνs ι x hx
    have hs := (Real.sin_pos_of_mem_Ioo (hsin ι x hx)).ne'
    field_simp

end Pair

end Jacobi
