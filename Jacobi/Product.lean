import Jacobi.Degree

open Polynomial Set Filter Topology Matrix

noncomputable section

namespace Jacobi

variable {α β : ℝ} {N : ℕ}

/-! ### The generators of the two flows -/

/-- The generator of the degree flow. -/
def Gdeg (a b : ℝ → ℝ) (N : ℕ) (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let g := gdeg (deriv a s) (deriv b s) (a s) (b s)
  .of fun k l => if l < k then g k l else if k < l then -g l k else 0

/-- The entries of the generator of the node flow for `i ≠ j`. -/
def gnode (a b : ℝ → ℝ) (N : ℕ) (s : ℝ) (i j : Fin N) : ℝ :=
  let ϑ (i : Fin N) (t : ℝ) := θ (a t) (b t) N i;
  -((-1) ^ ((i : ℤ) - j) / 4) * ((deriv (ϑ i) s + deriv (ϑ j) s) * Real.cot ((ϑ i s - ϑ j s) / 2) +
    (deriv (ϑ j) s - deriv (ϑ i) s) * Real.cot ((ϑ i s + ϑ j s) / 2))

/-- The generator of the node flow. -/
def Gnode (a b : ℝ → ℝ) (N : ℕ) (s : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  .of fun i j => if i = j then 0 else gnode a b N s i j

lemma transpose_Gdeg (a b : ℝ → ℝ) (N : ℕ) (s : ℝ) : (Gdeg a b N s)ᵀ = -Gdeg a b N s := by
  ext k l
  simp only [Gdeg, transpose_apply, of_apply, Matrix.neg_apply]
  rcases lt_trichotomy k l with h | h | h
  · simp [h, h.asymm]
  · simp [h]
  · simp [h, h.asymm]

lemma neg_one_zpow_sub (i j : ℕ) : (-1 : ℝ) ^ ((i : ℤ) - j) = (-1) ^ i * (-1) ^ j := by
  rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast, div_eq_mul_inv, ← inv_pow]; norm_num

lemma transpose_Gnode (a b : ℝ → ℝ) (N : ℕ) (s : ℝ) : (Gnode a b N s)ᵀ = -Gnode a b N s := by
  ext i j
  simp only [Gnode, transpose_apply, of_apply, Matrix.neg_apply]
  rcases eq_or_ne i j with h | h
  · simp [h]
  · have hc (x y : ℝ) : Real.cot ((x - y) / 2) = -Real.cot ((y - x) / 2) := by
      rw [show (x - y) / 2 = -((y - x) / 2) by ring, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
        Real.cos_neg, Real.sin_neg, div_neg]
    simp only [h, h.symm, ite_false, gnode, neg_one_zpow_sub]
    rw [hc, add_comm (θ (a s) (b s) N j)]
    ring

lemma cot_identity {u v u' v' : ℝ} (hA : Real.sin ((u - v) / 2) ≠ 0) (hB : Real.sin ((u + v) / 2) ≠ 0) :
    (u' + v') * Real.cot ((u - v) / 2) + (v' - u') * Real.cot ((u + v) / 2) =
      2 * (u' * Real.sin v + v' * Real.sin u) / (Real.cos v - Real.cos u) := by
  obtain ⟨A, hA'⟩ : ∃ A, A = (u - v) / 2 := ⟨_, rfl⟩
  obtain ⟨B, hB'⟩ : ∃ B, B = (u + v) / 2 := ⟨_, rfl⟩
  have h1 : u = B + A := by rw [hA', hB']; ring
  have h2 : v = B - A := by rw [hA', hB']; ring
  rw [← hA'] at hA ⊢
  rw [← hB'] at hB ⊢
  have h3 : Real.cos v - Real.cos u = 2 * Real.sin A * Real.sin B := by
    rw [h1, h2, Real.cos_sub, Real.cos_add]; ring
  rw [h3, h1, h2, Real.sin_sub, Real.sin_add, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin]
  field_simp
  ring

/-! ### The derivative of the transform -/

lemma hasDerivAt_matrix {m n : Type*} [Fintype m] [Fintype n] {A : ℝ → Matrix m n ℝ} {A' : Matrix m n ℝ} {s : ℝ} :
    HasDerivAt A A' s ↔ ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) s :=
  (hasDerivAt_pi (φ := A) (φ' := A')).trans (forall_congr' fun _ => hasDerivAt_pi)

/-- The kernel at two different nodes. -/
lemma kernel_node (hα : -1 < α) (hβ : -1 < β) {i j : Fin N} (hij : i ≠ j) :
    √(lam α β N i) * √(lam α β N j) *
      (∑ k : Fin N, (p α β k).eval (x α β N i) * (derivative (p α β k)).eval (x α β N j)) *
        (x α β N j - x α β N i) * Real.sin (θ α β N j) =
      (-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * Real.sin (θ α β N i) := by
  have hN : 1 ≤ N := by have := j.2; omega
  have h1 := sum_mul_derivative hα hβ hij
  have h2 := sqrt_lam_mul hα hβ i
  have h3 := sqrt_lam_mul hα hβ j
  have h4 : √(2 * ν α β N * h α β N) ≠ 0 :=
    (Real.sqrt_pos.2 (mul_pos (mul_pos two_pos (ν_pos hα hβ hN)) (h_pos N hα hβ))).ne'
  have h5 : ((-1 : ℝ) ^ (i : ℕ)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h6 := Real.sq_sqrt (lam_pos hα hβ i).le
  set S := ∑ k : Fin N, (p α β k).eval (x α β N i) * (derivative (p α β k)).eval (x α β N j)
  refine mul_left_cancel₀ h4 ?_
  linear_combination (-√(2 * ν α β N * h α β N) * (√(lam α β N i) * √(lam α β N j) * S *
      (x α β N j - x α β N i) * Real.sin (θ α β N j))) * h5 -
    (√(lam α β N i) * √(lam α β N j) * S * (x α β N j - x α β N i) * Real.sin (θ α β N j)) * (-1) ^ (i : ℕ) * h2 +
    (√(lam α β N j) * S * (x α β N j - x α β N i) * Real.sin (θ α β N j) * (-1) ^ (i : ℕ) *
      (derivative (P N α β)).eval (x α β N i) * Real.sin (θ α β N i)) * h6 +
    (√(lam α β N j) * Real.sin (θ α β N j) * (-1) ^ (i : ℕ) * Real.sin (θ α β N i)) * h1 +
    ((-1) ^ (i : ℕ) * Real.sin (θ α β N i)) * h3

/-- The transform solves `V' = Gdeg V + V Gnode`. -/
theorem hasDerivAt_V {a b : ℝ → ℝ} {s : ℝ} (ha : DifferentiableAt ℝ a s) (hb : DifferentiableAt ℝ b s)
    (hα : -1 < a s) (hβ : -1 < b s) :
    HasDerivAt (fun t => V (a t) (b t) N) (Gdeg a b N s * V (a s) (b s) N + V (a s) (b s) N * Gnode a b N s) s := by
  have hev : ∀ᶠ t in 𝓝 s, -1 < a t ∧ -1 < b t :=
    (ha.continuousAt.eventually (lt_mem_nhds hα)).and (hb.continuousAt.eventually (lt_mem_nhds hβ))
  have hθ (j) : DifferentiableAt ℝ (fun t => θ (a t) (b t) N j) s :=
    ((contDiffAt_θ hα hβ j).differentiableAt one_ne_zero).comp s (f := fun t => (a t, b t)) (ha.prodMk hb)
  set θ' := fun j => deriv (fun t => θ (a t) (b t) N j) s with hθ'
  have hx (j) : HasDerivAt (fun t => x (a t) (b t) N j) (-Real.sin (θ (a s) (b s) N j) * θ' j) s :=
    (hθ j).hasDerivAt.cos
  choose q hq1 hq2 hq3 using fun k : ℕ => exists_deriv_p k ha hb hα hβ
  have hW (k : Fin N) (j) := hq3 k (hx j)
  have hm (j) : DifferentiableAt ℝ (fun t => √(lam (a t) (b t) N j)) s := by
    have h1 : (fun t => lam (a t) (b t) N j) =ᶠ[𝓝 s]
        fun t => (∑ k : Fin N, (p (a t) (b t) k).eval (x (a t) (b t) N j) ^ 2)⁻¹ := by
      filter_upwards [hev] with t ht
      exact eq_inv_of_mul_eq_one_left (lam_mul_sum ht.1 ht.2 j)
    refine DifferentiableAt.sqrt (DifferentiableAt.congr_of_eventuallyEq (.inv ?_ ?_) h1) (lam_pos hα hβ j).ne'
    · exact DifferentiableAt.fun_sum fun k _ => (hW k j).differentiableAt.pow 2
    · exact right_ne_zero_of_mul_eq_one (lam_mul_sum hα hβ j)
  set m := fun j => √(lam (a s) (b s) N j) with hm0
  set m' := fun j => deriv (fun t => √(lam (a t) (b t) N j)) s with hm'
  have hm1 (j) : m j ≠ 0 := (Real.sqrt_pos.2 (lam_pos hα hβ j)).ne'
  set Vs := V (a s) (b s) N with hVs
  set Ws := W (a s) (b s) N with hWs
  set Q : Matrix (Fin N) (Fin N) ℝ := .of fun k j => (q k).eval (x (a s) (b s) N j) with hQ
  set W₁ : Matrix (Fin N) (Fin N) ℝ := .of fun k j =>
    (derivative (p (a s) (b s) k)).eval (x (a s) (b s) N j) with hW₁
  set V' : Matrix (Fin N) (Fin N) ℝ := Q * diagonal m +
    W₁ * diagonal (fun j => -Real.sin (θ (a s) (b s) N j) * θ' j * m j) + Ws * diagonal m' with hV'

  have h1 (k j) : HasDerivAt (fun t => V (a t) (b t) N k j) (V' k j) s := by
    refine ((hm j).hasDerivAt.fun_mul (hW k j)).congr_deriv ?_
    simp only [hV', hQ, hW₁, hWs, W, Matrix.add_apply, mul_diagonal, of_apply]
    ring
  suffices h : V' = Gdeg a b N s * Vs + Vs * Gnode a b N s from h ▸ hasDerivAt_matrix.2 h1
  have hVV : Vsᵀ * Vs = 1 := mul_eq_one_comm.1 (V_mul_transpose hα hβ)
  have h2 : V'ᵀ * Vs + Vsᵀ * V' = 0 := by
    ext i j
    have h3 := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (h1 k i).fun_mul (h1 k j)
    have h4 : (fun t => ∑ k, V (a t) (b t) N k i * V (a t) (b t) N k j) =ᶠ[𝓝 s]
        fun _ => (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
      filter_upwards [hev] with t ht
      rw [← mul_eq_one_comm.1 (V_mul_transpose ht.1 ht.2), Matrix.mul_apply]; rfl
    have h5 := h3.unique ((hasDerivAt_const s _).congr_of_eventuallyEq h4)
    rw [Finset.sum_add_distrib] at h5
    simpa [Matrix.mul_apply] using h5
  -- the part of `V'` that comes from the change of the polynomials
  set G := Gdeg a b N s with hG
  set M := Q * (diagonal (lam (a s) (b s) N) * Wsᵀ) with hM
  have h3 : M * Ws = Q := by
    rw [hM, Matrix.mul_assoc, mul_eq_one_comm.1 (W_mul hα hβ), Matrix.mul_one]
  have h4 (k l : Fin N) : M k l = Int (a s) (b s) (q k * p (a s) (b s) l) := by
    have hd : (q k * p (a s) (b s) l).natDegree ≤ 2 * N - 1 :=
      (natDegree_mul_le_of_le (hq1 k) ((isOrthonormal_p hα hβ).natDegree l).le).trans (by omega)
    have := isWeights_lam hα hβ (by have := k.2; omega) _ hd
    rw [Int, ← this, hM, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ => by simp [hQ, hWs, W, x, diagonal_mul]; ring
  have h5 (k l : Fin N) (hkl : l < k) : M k l = 2 * gdeg (deriv a s) (deriv b s) (a s) (b s) k l := by rw [h4, hq2 k l hkl]
  have h6 (k l : Fin N) (hkl : k < l) : M k l = 0 := by
    rw [h4, p_eq hα hβ, ← mul_assoc, mul_comm (q k), mul_assoc, Int_C_mul, mul_comm (q k),
      Int_P_mul _ hα hβ ((hq1 k).trans hkl.le), coeff_eq_zero_of_natDegree_lt ((hq1 k).trans_lt hkl)]
    simp
  have h7 : (M - G)ᵀ = M - G := by
    ext k l
    simp only [transpose_apply, Matrix.sub_apply, hG, Gdeg, of_apply]
    rcases lt_trichotomy k l with h | h | h
    · simp only [h, h.asymm, ite_true, ite_false, h5 l k h, h6 k l h]; ring
    · rw [h]
    · simp only [h, h.asymm, ite_true, ite_false, h5 k l h, h6 l k h]; ring
  have h8 : Vs = Ws * diagonal m := V_eq
  set Z := Vsᵀ * (W₁ * diagonal fun j => -Real.sin (θ (a s) (b s) N j) * θ' j * m j) with hZ
  have h9 : Vsᵀ * (V' - G * Vs) = Vsᵀ * (M - G) * Vs + Z + diagonal fun j => m' j / m j := by
    have : V' = M * Vs + W₁ * diagonal (fun j => -Real.sin (θ (a s) (b s) N j) * θ' j * m j) +
        Vs * diagonal fun j => m' j / m j := by
      rw [hV', h8, ← Matrix.mul_assoc, h3, Matrix.mul_assoc Ws, diagonal_mul_diagonal]
      simp only [mul_div_cancel₀ _ (hm1 _)]
    rw [this, hZ]
    simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
    abel
  -- the antisymmetric part
  have h10 : Vsᵀ * (V' - G * Vs) = Gnode a b N s := by
    have h11 : (Vsᵀ * (V' - G * Vs))ᵀ = -(Vsᵀ * (V' - G * Vs)) := by
      rw [transpose_mul, transpose_sub, transpose_mul, transpose_transpose, hG, transpose_Gdeg, ← hG,
        eq_neg_iff_add_eq_zero, ← h2]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
      abel
    have h12 : (Vsᵀ * (V' - G * Vs))ᵀ = Vsᵀ * (M - G) * Vs + Zᵀ + diagonal fun j => m' j / m j := by
      rw [h9]
      simp only [transpose_add, transpose_mul, transpose_transpose, h7, diagonal_transpose, Matrix.mul_assoc]
    ext i j
    have h13 := congr($h11 i j)
    have h14 := congr($h12 i j)
    have h15 := congr($h9 i j)
    simp only [Matrix.neg_apply, Matrix.add_apply] at h13 h14 h15
    rcases eq_or_ne i j with rfl | hij
    · rw [transpose_apply] at h13
      simp only [Gnode, of_apply, ite_true]; linarith
    have hZ' {i j : Fin N} (hij : i ≠ j) : Z i j * (x (a s) (b s) N j - x (a s) (b s) N i) =
        -((-1) ^ (i : ℕ) * (-1) ^ (j : ℕ) * Real.sin (θ (a s) (b s) N i) * θ' j) := by
      have h16 : Z i j = m i * m j * (∑ k : Fin N, (p (a s) (b s) k).eval (x (a s) (b s) N i) *
          (derivative (p (a s) (b s) k)).eval (x (a s) (b s) N j)) * (-Real.sin (θ (a s) (b s) N j) * θ' j) := by
        rw [hZ, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [h8, transpose_apply, mul_diagonal, hWs, W, hW₁, of_apply]; ring
      rw [h16]; linear_combination -θ' j * kernel_node hα hβ hij
    have h17 : x (a s) (b s) N j - x (a s) (b s) N i ≠ 0 := sub_ne_zero.2 ((x_injective hα hβ).ne hij.symm)
    have hi := θ_mem hα hβ i
    have hj := θ_mem hα hβ j
    have h18 : Real.sin ((θ (a s) (b s) N i - θ (a s) (b s) N j) / 2) ≠ 0 := by
      intro h0
      have h19 := (Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hi.1, hj.2, Real.pi_pos])
        (by linarith [hi.2, hj.1, Real.pi_pos])).1 h0
      exact hij ((isNodes_θ hα hβ N).1.injective (by linarith))
    have h20 : Real.sin ((θ (a s) (b s) N i + θ (a s) (b s) N j) / 2) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hi.1, hj.1]) (by linarith [hi.2, hj.2])).ne'
    simp only [Gnode, of_apply, hij, ite_false, gnode, neg_one_zpow_sub, cot_identity h18 h20]
    have h21 := hZ' hij
    have h22 := hZ' hij.symm
    simp only [transpose_apply] at h13 h14
    rw [x, x] at h17 h21 h22
    refine mul_right_cancel₀ h17 ?_
    field_simp
    simp only [hθ'] at h21 h22
    linear_combination 2 * h21 + 2 * h22 + 2 * (Real.cos (θ (a s) (b s) N j) - Real.cos (θ (a s) (b s) N i)) *
      (h15 - h14 + h13)
  calc V' = G * Vs + Vs * Vsᵀ * (V' - G * Vs) := by rw [V_mul_transpose hα hβ, Matrix.one_mul]; abel
    _ = _ := by rw [Matrix.mul_assoc, h10]

end Jacobi
