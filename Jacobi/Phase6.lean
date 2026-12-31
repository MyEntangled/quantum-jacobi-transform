import Jacobi.Ends

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### Phases with signs of two functions -/

section Twist

variable {I J Q : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

/-- Each entry `(k, j)` of `M` gets the phase `θ q · (-1)^(u q k) · (-1)^(v q j)` for each `q ∈ S`. -/
def stwist (S : Finset Q) (θ : Q → ℝ) (u : Q → I → Fin 2) (v : Q → J → Fin 2) (M : Matrix I J ℂ) : Matrix I J ℂ :=
  .of fun k j => (∏ q ∈ S, Complex.exp ((θ q * (sg (u q k) * sg (v q j)) : ℝ) * Complex.I)) * M k j

/-- Small phases change the matrix by a small amount. -/
lemma norm_stwist_sub_le (S : Finset Q) (θ : Q → ℝ) (u : Q → I → Fin 2) (v : Q → J → Fin 2) (M : Matrix I J ℂ) :
    ‖stwist S θ u v M - M‖ ≤ (Real.exp (2 * ∑ q ∈ S, |θ q|) - 1) * ‖M‖ := by
  classical
  induction S using Finset.induction with
  | empty => rw [show stwist ∅ θ u v M = M from Matrix.ext fun k x => by simp [stwist]]; simp
  | insert q S hq ih =>
    set T := stwist S θ u v M
    set E := Real.exp (2 * ∑ q ∈ S, |θ q|)
    have h1 : stwist (insert q S) θ u v M - M = (T - M) + (((Real.cos (θ q) - 1 : ℝ) : ℂ) • T +
        (Real.sin (θ q) * Complex.I) • (of fun k x => ((sg (u q k) : ℝ) : ℂ) * T k x * (sg (v q x) : ℝ) : Matrix _ _ ℂ)) := by
      refine Matrix.ext fun k x => ?_
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, of_apply, smul_eq_mul]
      rw [show stwist (insert q S) θ u v M k x = Complex.exp ((θ q * (sg (u q k) * sg (v q x)) : ℝ) * Complex.I) * T k x by
        rw [stwist, of_apply, Finset.prod_insert hq, mul_assoc]; rfl]
      have h2 : Complex.exp ((θ q * (sg (u q k) * sg (v q x)) : ℝ) * Complex.I) =
          Real.cos (θ q) + Real.sin (θ q) * Complex.I * (sg (u q k) * sg (v q x)) := by
        rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
        rcases sg_eq_or (u q k) with h | h <;> rcases sg_eq_or (v q x) with h' | h' <;> rw [h, h'] <;> norm_num [Real.cos_neg, Real.sin_neg]
      rw [h2]; push_cast; ring
    have h2 (b : Fin 2) : ‖((sg b : ℝ) : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; rcases sg_eq_or b with h | h <;> rw [h] <;> norm_num
    have h3 : |Real.cos (θ q) - 1| ≤ |θ q| := by
      have := (Complex.abs_re_le_norm _).trans (Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ q))
      rwa [Complex.sub_re, mul_comm, Complex.exp_ofReal_mul_I_re, Complex.one_re, Real.norm_eq_abs] at this
    have h4 : ‖T‖ ≤ E * ‖M‖ := by
      calc ‖T‖ = ‖(T - M) + M‖ := by rw [sub_add_cancel]
        _ ≤ (E - 1) * ‖M‖ + ‖M‖ := (norm_add_le _ _).trans (by gcongr)
        _ = _ := by ring
    have h5 : 1 + 2 * |θ q| ≤ Real.exp (2 * |θ q|) := by linarith [Real.add_one_le_exp (2 * |θ q|)]
    rw [h1, Finset.sum_insert hq, mul_add, Real.exp_add]
    calc _ ≤ (E - 1) * ‖M‖ + (|θ q| * ‖T‖ + |θ q| * ‖T‖) := by
          refine (norm_add_le _ _).trans (add_le_add ih ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
          · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; gcongr
          · rw [norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul Real.abs_sin_le_abs (norm_phases_le T (fun k => h2 _) fun x => h2 _) (norm_nonneg _) (abs_nonneg _)
      _ ≤ (E - 1) * ‖M‖ + 2 * |θ q| * (E * ‖M‖) := by nlinarith [mul_le_mul_of_nonneg_left h4 (abs_nonneg (θ q))]
      _ = ((1 + 2 * |θ q|) * E - 1) * ‖M‖ := by ring
      _ ≤ _ := by gcongr

lemma norm_stwist_le (S : Finset Q) (θ : Q → ℝ) (u : Q → I → Fin 2) (v : Q → J → Fin 2) (M : Matrix I J ℂ) :
    ‖stwist S θ u v M‖ ≤ Real.exp (2 * ∑ q ∈ S, |θ q|) * ‖M‖ := by
  calc _ = ‖(stwist S θ u v M - M) + M‖ := by rw [sub_add_cancel]
    _ ≤ (Real.exp (2 * ∑ q ∈ S, |θ q|) - 1) * ‖M‖ + ‖M‖ := (norm_add_le _ _).trans (by gcongr; exact norm_stwist_sub_le S θ u v M)
    _ = _ := by ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma stwist_stwist (S : Finset Q) (θ θ' : Q → ℝ) (u : Q → I → Fin 2) (v : Q → J → Fin 2) (M : Matrix I J ℂ) :
    stwist S θ u v (stwist S θ' u v M) = stwist S (θ + θ') u v M := Matrix.ext fun k j => by
  rw [stwist, of_apply, stwist, of_apply, stwist, of_apply, ← mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← Complex.exp_add]; congr 1; simp only [Pi.add_apply]; push_cast; ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
lemma stwist_union {S S' : Finset Q} [DecidableEq Q] (h : Disjoint S S') (θ : Q → ℝ) (u : Q → I → Fin 2) (v : Q → J → Fin 2) (M : Matrix I J ℂ) :
    stwist (S ∪ S') θ u v M = stwist S θ u v (stwist S' θ u v M) := Matrix.ext fun k j => by
  simp only [stwist, of_apply, Finset.prod_union h, mul_assoc]

end Twist

/-! ### Complex conjugates and real parts of matrices -/

section Re

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

lemma norm_map_star_le (M : Matrix m n ℂ) : ‖M.map star‖ ≤ ‖M‖ := by
  refine norm_le_of_sum (norm_nonneg _) fun ψ => ?_
  have h1 (x : m) : ‖(M.map star *ᵥ ψ) x‖ = ‖(M *ᵥ star ψ) x‖ := by
    rw [← norm_star ((M *ᵥ star ψ) x)]
    simp [mulVec, dotProduct, star_sum, mul_comm]
  simp only [h1]
  refine (sum_norm_mulVec_le M (star ψ)).trans (le_of_eq ?_)
  simp

/-- The real parts of the entries -/
def reMat (M : Matrix m n ℂ) : Matrix m n ℂ := M.map fun z => ((z.re : ℝ) : ℂ)

lemma norm_reMat_le (M : Matrix m n ℂ) : ‖reMat M‖ ≤ ‖M‖ := by
  have h1 : reMat M = (1 / 2 : ℂ) • (M + M.map star) := Matrix.ext fun k j => by
    simp only [reMat, map_apply]
    apply Complex.ext <;> simp; ring
  rw [h1, norm_smul]
  calc _ ≤ ‖(1 / 2 : ℂ)‖ * (‖M‖ + ‖M‖) := by gcongr; exact (norm_add_le _ _).trans (by gcongr; exact norm_map_star_le M)
    _ = _ := by norm_num; ring

omit [Fintype m] [Fintype n] [DecidableEq n] in
lemma reMat_sub (M M' : Matrix m n ℂ) : reMat M - reMat M' = reMat (M - M') := Matrix.ext fun k j => by
  simp [reMat]

end Re

/-! ### Random coins for small phases -/

/-- The chance that the coin for the phase `θ` shows `1` -/
def chance (θ : ℝ) : ℝ := Real.sin θ / (Real.cos θ + Real.sin θ)

lemma cos_sin_nonneg {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : 0 < Real.cos θ ∧ 0 ≤ Real.sin θ :=
  ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩,
    Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [Real.pi_gt_three])⟩

lemma chance_mem {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : chance θ ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨h2, h3⟩ := cos_sin_nonneg h0 h1
  exact ⟨div_nonneg h3 (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩

/-- **The mean value over the coins.** The coin `q` multiplies by `i z_q`, where `z_q = ±1`. -/
lemma mean_coins {Q : Type*} [Fintype Q] [DecidableEq Q] (θ : Q → ℝ) (hθ : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1) (z : Q → ℝ) (hz : ∀ q, z q = 1 ∨ z q = -1) :
    ∑ c : Bits Q, (weight (fun q => chance (θ q)) c : ℂ) * ∏ q, (if c q = 1 then Complex.I * z q else 1) =
      ((1 / ∏ q, (Real.cos (θ q) + Real.sin (θ q)) : ℝ) : ℂ) * Complex.exp ((∑ q, θ q * z q : ℝ) * Complex.I) := by
  rw [sum_weight_prod (fun q => chance (θ q)) fun q b => if b = 1 then Complex.I * z q else 1, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum, one_div, ← Finset.prod_inv_distrib, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  obtain ⟨h1, h2⟩ := cos_sin_nonneg (hθ q).1 (hθ q).2
  have h3 : (Real.cos (θ q) + Real.sin (θ q) : ℂ) ≠ 0 := by exact_mod_cast (by linarith : Real.cos (θ q) + Real.sin (θ q) ≠ 0)
  have h4 : Complex.exp ((θ q * z q : ℝ) * Complex.I) = Real.cos (θ q) + z q * Real.sin (θ q) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hz q with h | h <;> rw [h] <;> simp
  simp only [chance, show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true, h4]
  generalize Real.cos (θ q) = c at *
  generalize Real.sin (θ q) = s at *
  push_cast
  field_simp
  ring

/-! ### Affine functions of the signs of the digits -/

section Signs

variable {n : ℕ}

/-- The digit `o` of `k`, where `none` stands for a digit that is always `0` -/
def digo (k : Bits (Fin n)) (o : Option (Fin n)) : Fin 2 := o.elim 0 k

/-- The affine function `Σ_o c_o (-1)^(k_o)` of the signs of the digits -/
def aff (c : Option (Fin n) → ℝ) (k : Bits (Fin n)) : ℝ := ∑ o, c o * sg (digo k o)

/-- The sum of the absolute values of the coefficients -/
def l1 (c : Option (Fin n) → ℝ) : ℝ := ∑ o, |c o|

lemma aff_add (c d : Option (Fin n) → ℝ) (k : Bits (Fin n)) : aff (c + d) k = aff c k + aff d k := by
  simp [aff, add_mul, Finset.sum_add_distrib]

lemma aff_smul (r : ℝ) (c : Option (Fin n) → ℝ) (k : Bits (Fin n)) : aff (r • c) k = r * aff c k := by
  simp only [aff, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

lemma l1_add_le (c d : Option (Fin n) → ℝ) : l1 (c + d) ≤ l1 c + l1 d := by
  rw [l1, l1, l1, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun o _ => abs_add_le _ _

lemma l1_smul (r : ℝ) (c : Option (Fin n) → ℝ) : l1 (r • c) = |r| * l1 c := by
  simp only [l1, Pi.smul_apply, smul_eq_mul, abs_mul, Finset.mul_sum]

/-- The constant `1` -/
def cst : Option (Fin n) → ℝ := fun o => if o = none then 1 else 0

lemma aff_cst (k : Bits (Fin n)) : aff cst k = 1 := by simp [aff, cst, digo, sg]

lemma l1_cst : l1 (cst (n := n)) = 1 := by simp [l1, cst, Fintype.sum_option]

/-- The number `Σ_{u ∈ B} 2^u k_u` as an affine function of the signs -/
def cpart (B : Finset (Fin n)) : Option (Fin n) → ℝ
  | none => (∑ u ∈ B, (2 : ℝ) ^ (u : ℕ)) / 2
  | some u => if u ∈ B then -(2 : ℝ) ^ (u : ℕ) / 2 else 0

lemma aff_cpart (B : Finset (Fin n)) (k : Bits (Fin n)) : aff (cpart B) k = ∑ u ∈ B, ((k u).val : ℝ) * 2 ^ (u : ℕ) := by
  rw [aff, Fintype.sum_option]
  simp only [cpart, digo, Option.elim, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  rw [show sg 0 = 1 by simp [sg], mul_one, Finset.sum_div, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [sg_eq]; ring

lemma l1_cpart (B : Finset (Fin n)) : l1 (cpart B) = ∑ u ∈ B, (2 : ℝ) ^ (u : ℕ) := by
  rw [l1, Fintype.sum_option]
  simp only [cpart, apply_ite abs, abs_zero, Finset.sum_ite_mem, Finset.univ_inter, abs_div, abs_neg, abs_pow, abs_two]
  rw [abs_of_nonneg (by positivity), ← Finset.sum_div, ← add_div]; ring

lemma abs_cpart_some (B : Finset (Fin n)) (u : Fin n) : |cpart B (some u)| ≤ 2 ^ (u : ℕ) / 2 := by
  simp only [cpart]; split_ifs <;> simp [abs_div]; positivity

/-- The digits of `k` with the low `L` digits set to `0` -/
def hiPart (L : ℕ) (k : Bits (Fin n)) : Bits (Fin n) := fun u => if L ≤ (u : ℕ) then k u else 0

/-- The positions of the low `L` digits -/
def low (n L : ℕ) : Finset (Fin n) := Finset.univ.filter fun u => (u : ℕ) < L

/-- The positions of the other digits -/
def top (n L : ℕ) : Finset (Fin n) := Finset.univ.filter fun u => L ≤ (u : ℕ)

lemma label_hiPart (L : ℕ) (k : Bits (Fin n)) : (label (hiPart L k) : ℝ) = ∑ u ∈ top n L, ((k u).val : ℝ) * 2 ^ (u : ℕ) := by
  rw [label_eq, top, Finset.sum_filter]
  exact Finset.sum_congr rfl fun u _ => by simp only [hiPart]; split_ifs <;> simp

lemma label_split (L : ℕ) (k : Bits (Fin n)) :
    (label k : ℝ) = ∑ u ∈ top n L, ((k u).val : ℝ) * 2 ^ (u : ℕ) + ∑ u ∈ low n L, ((k u).val : ℝ) * 2 ^ (u : ℕ) := by
  rw [label_eq, top, low, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun u : Fin n => L ≤ (u : ℕ))]
  congr 1
  exact Finset.sum_congr (by ext u; simp) fun _ _ => rfl

lemma sum_low_le (n L : ℕ) : ∑ u ∈ low n L, (2 : ℝ) ^ (u : ℕ) ≤ 2 ^ L - 1 := by
  rw [low, Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun u => if u < L then (2 : ℝ) ^ u else 0), ← Finset.sum_filter]
  calc _ ≤ ∑ u ∈ Finset.range L, (2 : ℝ) ^ u :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by simp only [Finset.mem_filter, Finset.mem_range] at hu ⊢; exact hu.2)
          fun _ _ _ => by positivity
    _ = _ := by rw [geom_sum_eq (by norm_num)]; norm_num

lemma sum_sub_le (B : Finset (Fin n)) : ∑ u ∈ B, (2 : ℝ) ^ (u : ℕ) ≤ 2 ^ n - 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity).trans (sum_two_pow n).le

lemma sum_top_le (n L : ℕ) : ∑ u ∈ top n L, (2 : ℝ) ^ (u : ℕ) ≤ 2 ^ n - 1 := sum_sub_le _

lemma hiPart_zero (k : Bits (Fin n)) : hiPart 0 k = k := funext fun u => by simp [hiPart]

end Signs

/-! ### The rest of the phase after the groups of labels -/

section Rest

variable (α β : ℝ) (n L : ℕ)

/-- `a` at the label with the low `L` digits set to `0` -/
def cA : Option (Fin n) → ℝ := (2 ^ n / ν α β (2 ^ n : ℕ)) • cst - (1 / ν α β (2 ^ n : ℕ)) • cpart (top n L)

/-- `π ρ j_l / N`, where `j_l` is the number of the low `L` digits -/
def cB : Option (Fin n) → ℝ := (Real.pi * ρ α β / 2 ^ n) • cpart (low n L)

/-- `k_l / ν` -/
def cC : Option (Fin n) → ℝ := (1 / ν α β (2 ^ n : ℕ)) • cpart (low n L)

/-- `b` -/
def cD : Option (Fin n) → ℝ := (Real.pi * ρ α β / 2 ^ n) • cpart Finset.univ + (Real.pi * ρ α β / 2 ^ n / 2 - χ α) • cst

/-- The coefficients of the rest of the phase, for the products of two signs -/
def θraw (q : Fin 2 × Option (Fin n) × Option (Fin n)) : ℝ :=
  if q.1 = 0 then cA α β n L q.2.1 * cB α β n L q.2.2 else -(cC α β n L q.2.1 * cD α β n q.2.2)

variable {α β n L}

lemma aff_cA (hν : ν α β (2 ^ n : ℕ) ≠ 0) (k : Bits (Fin n)) : aff (cA α β n L) k = a α β (2 ^ n) (label (hiPart L k)) := by
  rw [cA, sub_eq_add_neg, ← neg_smul, aff_add, aff_smul, aff_smul, aff_cst, aff_cpart, a, label_hiPart]
  push_cast; field_simp; ring

lemma aff_cB (j : Bits (Fin n)) : aff (cB α β n L) j = Real.pi * ρ α β / 2 ^ n * ∑ u ∈ low n L, ((j u).val : ℝ) * 2 ^ (u : ℕ) := by
  rw [cB, aff_smul, aff_cpart]

lemma aff_cC (k : Bits (Fin n)) : aff (cC α β n L) k = (∑ u ∈ low n L, ((k u).val : ℝ) * 2 ^ (u : ℕ)) / ν α β (2 ^ n : ℕ) := by
  rw [cC, aff_smul, aff_cpart]; ring

lemma aff_cD (j : Bits (Fin n)) : aff (cD α β n) j = b α β (2 ^ n) (label j) := by
  rw [cD, aff_add, aff_smul, aff_smul, aff_cst, aff_cpart, b, label_eq]
  push_cast; field_simp; ring

lemma sum_mul_sg (c d : Option (Fin n) → ℝ) (k j : Bits (Fin n)) :
    ∑ q : Option (Fin n) × Option (Fin n), c q.1 * d q.2 * (sg (digo k q.1) * sg (digo j q.2)) = aff c k * aff d j := by
  rw [aff, aff, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => by ring

/-- **The rest of the phase.** The phase `a_k b_j` is the phase at the labels with the low `L` digits set to `0`, plus a sum of
products of two signs. -/
lemma phase_split (hν : ν α β (2 ^ n : ℕ) ≠ 0) (k j : Bits (Fin n)) :
    a α β (2 ^ n) (label k) * b α β (2 ^ n) (label j) = a α β (2 ^ n) (label (hiPart L k)) * b α β (2 ^ n) (label (hiPart L j)) +
      ∑ q, θraw α β n L q * (sg (digo k q.2.1) * sg (digo j q.2.2)) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [θraw, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, neg_mul, Finset.sum_neg_distrib]
  rw [sum_mul_sg, sum_mul_sg, aff_cA hν, aff_cB, aff_cC, aff_cD]
  have h1 := label_split L k
  have h2 := label_split L j
  rw [← label_hiPart] at h1 h2
  simp only [a, b]
  rw [h1, h2]
  push_cast
  field_simp
  ring

lemma sum_abs_mul (c d : Option (Fin n) → ℝ) : ∑ q : Option (Fin n) × Option (Fin n), |c q.1 * d q.2| = l1 c * l1 d := by
  rw [l1, l1, Finset.sum_mul_sum, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun o' _ => abs_mul _ _

lemma sum_abs_θraw : ∑ q, |θraw α β n L q| = l1 (cA α β n L) * l1 (cB α β n L) + l1 (cC α β n L) * l1 (cD α β n) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [θraw, Fin.isValue, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, abs_neg]
  rw [sum_abs_mul, sum_abs_mul]

variable (hν : (2 : ℝ) ^ n / 2 ≤ ν α β (2 ^ n : ℕ))
include hν

lemma ν_pos' : 0 < ν α β (2 ^ n : ℕ) := by
  have : (0 : ℝ) < 2 ^ n := by positivity
  linarith

lemma l1_cA_le : l1 (cA α β n L) ≤ 4 := by
  have h0 := ν_pos' hν
  have h1 := sum_top_le n L
  rw [cA, sub_eq_add_neg, ← neg_smul]
  refine (l1_add_le _ _).trans ?_
  rw [l1_smul, l1_smul, l1_cst, l1_cpart, abs_neg, abs_of_pos (by positivity), abs_of_pos (by positivity), div_mul_eq_mul_div,
    mul_one, one_div_mul_eq_div, ← add_div, div_le_iff₀ h0]
  linarith

lemma l1_cC_le : l1 (cC α β n L) ≤ 2 * ((2 ^ L - 1) / 2 ^ n) := by
  have h0 := ν_pos' hν
  have h1 := sum_low_le n L
  have h2 : 0 ≤ ∑ u ∈ low n L, (2 : ℝ) ^ (u : ℕ) := by positivity
  have h3 : (0 : ℝ) ≤ 2 * ((2 ^ L - 1) / 2 ^ n) := by
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ L - 1 := by linarith
    positivity
  rw [cC, l1_smul, l1_cpart, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_iff₀ h0]
  calc _ ≤ (2 : ℝ) ^ L - 1 := h1
    _ = 2 * ((2 ^ L - 1) / 2 ^ n) * (2 ^ n / 2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hν h3

omit hν in
lemma l1_cB_le : l1 (cB α β n L) ≤ Real.pi * |ρ α β| * ((2 ^ L - 1) / 2 ^ n) := by
  rw [cB, l1_smul, l1_cpart, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have h1 := sum_low_le n L
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr

omit hν in
lemma l1_cD_le : l1 (cD α β n) ≤ 2 * Real.pi * |ρ α β| + |χ α| := by
  have h0 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have h1 : 0 ≤ Real.pi * |ρ α β| := by positivity
  refine (l1_add_le _ _).trans ?_
  rw [l1_smul, l1_smul, l1_cst, l1_cpart, sum_two_pow, mul_one]
  have h2 : |Real.pi * ρ α β / 2 ^ n| = Real.pi * |ρ α β| / 2 ^ n := by
    rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have h3 : |Real.pi * ρ α β / 2 ^ n / 2 - χ α| ≤ Real.pi * |ρ α β| / 2 ^ n / 2 + |χ α| := by
    refine (abs_sub _ _).trans ?_; rw [abs_div, h2, abs_two]
  have h4 : Real.pi * |ρ α β| / 2 ^ n ≤ Real.pi * |ρ α β| := div_le_self h1 h0
  have h5 : Real.pi * |ρ α β| / 2 ^ n * (2 ^ n - 1) ≤ Real.pi * |ρ α β| := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have h6 : 0 ≤ Real.pi * |ρ α β| / 2 ^ n := by positivity
  rw [h2]
  linarith

/-- **The weight of the rest of the phase** is small if the number `n - L` of digits of the groups is large. -/
lemma sum_abs_θraw_le : ∑ q, |θraw α β n L q| ≤ (8 * Real.pi * |ρ α β| + 2 * |χ α|) * ((2 ^ L - 1) / 2 ^ n) := by
  have h0 : (0 : ℝ) ≤ (2 ^ L - 1) / 2 ^ n := by
    have : (1 : ℝ) ≤ 2 ^ L := one_le_pow₀ (by norm_num)
    have : (0 : ℝ) ≤ 2 ^ L - 1 := by linarith
    positivity
  rw [sum_abs_θraw]
  calc _ ≤ 4 * (Real.pi * |ρ α β| * ((2 ^ L - 1) / 2 ^ n)) + 2 * ((2 ^ L - 1) / 2 ^ n) * (2 * Real.pi * |ρ α β| + |χ α|) :=
        add_le_add (mul_le_mul (l1_cA_le hν) l1_cB_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num))
          (mul_le_mul (l1_cC_le hν) l1_cD_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by positivity))
    _ = _ := by ring

omit hν in
lemma abs_smul_cpart_le (r : ℝ) (B : Finset (Fin n)) (u : Fin n) : |r * cpart B (some u)| ≤ |r| * 2 ^ (u : ℕ) / 2 := by
  rw [abs_mul, mul_div_assoc]; exact mul_le_mul_of_nonneg_left (abs_cpart_some B u) (abs_nonneg r)

lemma cA_some (u : Fin n) : |cA α β n L (some u)| ≤ 1 * (2 ^ (u : ℕ) / 2 ^ n) := by
  have h0 := ν_pos' hν
  have h1 := abs_smul_cpart_le (1 / ν α β (2 ^ n : ℕ)) (top n L) u
  simp only [cA, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cst, reduceCtorEq, ite_false, mul_zero, zero_sub, abs_neg] at h1 ⊢
  refine h1.trans ?_
  rw [abs_of_pos (by positivity), one_mul, div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  gcongr; linarith

lemma cC_some (u : Fin n) : |cC α β n L (some u)| ≤ 1 * (2 ^ (u : ℕ) / 2 ^ n) := by
  have h0 := ν_pos' hν
  have h1 := abs_smul_cpart_le (1 / ν α β (2 ^ n : ℕ)) (low n L) u
  simp only [cC, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  refine h1.trans ?_
  rw [abs_of_pos (by positivity), one_mul, div_mul_eq_mul_div, one_mul, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
  gcongr; linarith

omit hν in
lemma cB_some (u : Fin n) : |cB α β n L (some u)| ≤ Real.pi * |ρ α β| * (2 ^ (u : ℕ) / 2 ^ n) := by
  have h1 := abs_smul_cpart_le (Real.pi * ρ α β / 2 ^ n) (low n L) u
  simp only [cB, Pi.smul_apply, smul_eq_mul] at h1 ⊢
  refine h1.trans ?_
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have : 0 ≤ Real.pi * |ρ α β| * (2 ^ (u : ℕ) / 2 ^ n) := by positivity
  calc _ = Real.pi * |ρ α β| * (2 ^ (u : ℕ) / 2 ^ n) / 2 := by ring
    _ ≤ _ := half_le_self this

lemma l1_cC_le' : l1 (cC α β n L) ≤ 2 := by
  have h0 := ν_pos' hν
  have h1 := sum_sub_le (low n L)
  rw [cC, l1_smul, l1_cpart, abs_of_pos (by positivity), one_div_mul_eq_div, div_le_iff₀ h0]
  linarith

omit hν in
lemma l1_cB_le' : l1 (cB α β n L) ≤ Real.pi * |ρ α β| := by
  have h0 : (0 : ℝ) < 2 ^ n := by positivity
  have h1 := sum_sub_le (low n L)
  rw [cB, l1_smul, l1_cpart, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos h0, div_mul_eq_mul_div, div_le_iff₀ h0]
  have : 0 ≤ Real.pi * |ρ α β| := by positivity
  nlinarith

omit hν in
lemma cD_some (u : Fin n) : |cD α β n (some u)| ≤ Real.pi * |ρ α β| * (2 ^ (u : ℕ) / 2 ^ n) := by
  have h1 := abs_smul_cpart_le (Real.pi * ρ α β / 2 ^ n) Finset.univ u
  simp only [cD, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cst, reduceCtorEq, ite_false, mul_zero, add_zero] at h1 ⊢
  refine h1.trans ?_
  rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ n)]
  have : 0 ≤ Real.pi * |ρ α β| * (2 ^ (u : ℕ) / 2 ^ n) := by positivity
  calc _ = Real.pi * |ρ α β| * (2 ^ (u : ℕ) / 2 ^ n) / 2 := by ring
    _ ≤ _ := half_le_self this

end Rest

/-! ### Only the phases of the top digits are needed. -/

section Trunc

variable {n : ℕ} (p : ℕ)

/-- The constant and the top `p` digits -/
def good (n p : ℕ) : Finset (Option (Fin n)) := Finset.univ.filter fun o => ∀ u ∈ o, n ≤ (u : ℕ) + p

/-- The products of two signs for which the circuit has a coin -/
def withCoin (n p : ℕ) : Finset (Fin 2 × Option (Fin n) × Option (Fin n)) := Finset.univ ×ˢ (good n p ×ˢ good n p)

lemma card_good : (good n p).card ≤ p + 2 := by
  have h1 : good n p ⊆ insert none ((Finset.univ.filter fun u : Fin n => n ≤ (u : ℕ) + p).map ⟨some, Option.some_injective _⟩) := by
    intro o ho
    rcases o with _ | u
    · simp
    · simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Option.mem_def, Option.some.injEq, forall_eq'] at ho
      simp [ho]
  refine (Finset.card_le_card h1).trans ((Finset.card_insert_le _ _).trans ?_)
  rw [Finset.card_map]
  linarith [card_le_succ (m := n) (n := n) (p := p) (by omega)]

lemma card_withCoin : (withCoin n p).card ≤ 2 * (p + 2) ^ 2 := by
  rw [withCoin, Finset.card_product, Finset.card_product, Finset.card_univ, Fintype.card_fin, sq]
  gcongr <;> exact card_good p

lemma sum_bad_le (c : Option (Fin n) → ℝ) {A : ℝ} (hA : 0 ≤ A) (hc : ∀ u, |c (some u)| ≤ A * (2 ^ (u : ℕ) / 2 ^ n)) :
    ∑ o, (if o ∈ good n p then 0 else |c o|) ≤ A / 2 ^ p := by
  rw [Fintype.sum_option]
  simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, Option.mem_def, reduceCtorEq, IsEmpty.forall_iff, implies_true,
    ite_true, Option.some.injEq, forall_eq', zero_add]
  calc _ ≤ ∑ u : Fin n, A * (if (u : ℕ) + p < n then (2 : ℝ) ^ (u : ℕ) / 2 ^ n else 0) := Finset.sum_le_sum fun u _ => by
        split_ifs with h1 h2 h2
        · positivity
        · exact mul_nonneg hA (by positivity)
        · exact hc u
        · omega
    _ ≤ A * (1 / 2 ^ p) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (sum_two_pow_le n n p) hA
    _ = _ := by ring

/-- The terms without a coin have a small weight. -/
lemma sum_drop_le (c d : Option (Fin n) → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : ∀ u, |c (some u)| ≤ A * (2 ^ (u : ℕ) / 2 ^ n))
    (hd : ∀ u, |d (some u)| ≤ B * (2 ^ (u : ℕ) / 2 ^ n)) :
    ∑ q : Option (Fin n) × Option (Fin n), (if q ∈ good n p ×ˢ good n p then 0 else |c q.1 * d q.2|) ≤ (A * l1 d + B * l1 c) / 2 ^ p := by
  have h1 := sum_bad_le p c hA hc
  have h2 := sum_bad_le p d hB hd
  have h3 : 0 ≤ l1 c := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h4 : 0 ≤ l1 d := Finset.sum_nonneg fun _ _ => abs_nonneg _
  calc _ ≤ ∑ q : Option (Fin n) × Option (Fin n), ((if q.1 ∈ good n p then 0 else |c q.1|) * |d q.2| +
        |c q.1| * (if q.2 ∈ good n p then 0 else |d q.2|)) := Finset.sum_le_sum fun q _ => by
          simp only [Finset.mem_product, abs_mul]
          split_ifs <;> first | positivity | (simp_all; done) | nlinarith [abs_nonneg (c q.1), abs_nonneg (d q.2)]
    _ = (∑ o, if o ∈ good n p then 0 else |c o|) * l1 d + l1 c * ∑ o, if o ∈ good n p then 0 else |d o| := by
          rw [Finset.sum_add_distrib, l1, l1, Finset.sum_mul_sum, Finset.sum_mul_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    _ ≤ A / 2 ^ p * l1 d + l1 c * (B / 2 ^ p) := add_le_add (mul_le_mul_of_nonneg_right h1 h4) (mul_le_mul_of_nonneg_left h2 h3)
    _ = _ := by ring

end Trunc

/-! ### The circuit needs only the phases of the top digits. -/

section Bound

variable {α β : ℝ} {n L : ℕ}

/-- The constant of the weight of the terms without a coin -/
def dropC (α β : ℝ) : ℝ := 9 * Real.pi * |ρ α β| + |χ α|

lemma sum_compl_withCoin_le (hν : (2 : ℝ) ^ n / 2 ≤ ν α β (2 ^ n : ℕ)) (p : ℕ) :
    ∑ q ∈ (withCoin n p)ᶜ, |θraw α β n L q| ≤ dropC α β / 2 ^ p := by
  have h0 : 0 ≤ Real.pi * |ρ α β| := by positivity
  have h1 : ∑ q ∈ (withCoin n p)ᶜ, |θraw α β n L q| = ∑ q, if q ∈ withCoin n p then 0 else |θraw α β n L q| := by
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add]; congr 1; ext q; simp
  have h2 := sum_drop_le p (cA α β n L) (cB α β n L) zero_le_one h0 (cA_some hν) cB_some
  have h3 := sum_drop_le p (cC α β n L) (cD α β n) zero_le_one h0 (cC_some hν) cD_some
  have h4 := l1_cA_le hν (L := L)
  have h5 := l1_cB_le' (α := α) (β := β) (n := n) (L := L)
  have h6 := l1_cC_le' hν (L := L)
  have h7 := l1_cD_le (α := α) (β := β) (n := n)
  rw [h1, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [withCoin, Finset.mem_product, Finset.mem_univ, true_and, θraw, Fin.isValue, ite_true,
    show (1 : Fin 2) ≠ 0 by decide, ite_false, abs_neg]
  simp only [Finset.mem_product] at h2 h3
  have h8 : (1 * l1 (cB α β n L) + Real.pi * |ρ α β| * l1 (cA α β n L)) / 2 ^ p +
      (1 * l1 (cD α β n) + Real.pi * |ρ α β| * l1 (cC α β n L)) / 2 ^ p ≤ dropC α β / 2 ^ p := by
    rw [← add_div]
    gcongr
    rw [dropC]
    nlinarith
  exact (add_le_add h2 h3).trans h8

lemma prod_exp_mul_I {Q : Type*} (S : Finset Q) (x : Q → ℝ) :
    ∏ q ∈ S, Complex.exp ((x q : ℝ) * Complex.I) = Complex.exp ((∑ q ∈ S, x q : ℝ) * Complex.I) := by
  rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

lemma exp_sub_one_le {y Y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ Y) : Real.exp y - 1 ≤ y * Real.exp Y := by
  have h2 := Real.add_one_le_exp (-y)
  have h3 : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h4 := Real.exp_le_exp.2 h1
  nlinarith [Real.exp_pos y, Real.exp_pos (-y), mul_le_mul_of_nonneg_left h4 h0]

/-- The whole phase `a_k b_j` as phases with signs -/
lemma wave_eq_stwist (hν0 : ν α β (2 ^ n : ℕ) ≠ 0) (W : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) :
    (of fun k j => W k j * Complex.exp ((a α β (2 ^ n) (label k) * b α β (2 ^ n) (label j) : ℝ) * Complex.I)) =
      stwist Finset.univ (fun q : Option (Fin n) × Option (Fin n) => cA α β n 0 q.1 * cD α β n q.2) (fun q k => digo k q.1)
        (fun q j => digo j q.2) W := Matrix.ext fun k j => by
  rw [stwist, of_apply, of_apply, mul_comm (W k j), prod_exp_mul_I, sum_mul_sg, aff_cA hν0, aff_cD, hiPart_zero]

/-- **The phases of the top digits are enough.** -/
theorem norm_rest_le (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n L p : ℕ) (W : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ),
    ‖reMat (of fun k j => W k j * Complex.exp ((a α β (2 ^ n) (label (hiPart L k)) * b α β (2 ^ n) (label (hiPart L j)) +
      ∑ q ∈ withCoin n p, θraw α β n L q * (sg (digo k q.2.1) * sg (digo j q.2.2)) : ℝ) * Complex.I)) -
      reMat (of fun k j => W k j * Complex.exp ((a α β (2 ^ n) (label k) * b α β (2 ^ n) (label j) : ℝ) * Complex.I))‖ ≤
      C * ‖W‖ / 2 ^ p := by
  set D := dropC α β
  set S := 4 * (2 * Real.pi * |ρ α β| + |χ α|)
  have hD : 0 ≤ D := by simp only [D, dropC]; positivity
  refine ⟨2 * D * Real.exp (2 * D) * Real.exp (2 * S), by positivity, fun n L p W => ?_⟩
  have hν : (2 : ℝ) ^ n / 2 ≤ ν α β (2 ^ n : ℕ) := by simpa using ν_ge hα hβ (N := 2 ^ n) Nat.one_le_two_pow
  have hν0 := (ν_pos' hν).ne'
  have h1 := wave_eq_stwist hν0 W
  set Wf := (of fun k j => W k j * Complex.exp ((a α β (2 ^ n) (label k) * b α β (2 ^ n) (label j) : ℝ) * Complex.I) :
    Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ)
  have h2 : ‖Wf‖ ≤ Real.exp (2 * S) * ‖W‖ := by
    rw [h1]
    refine (norm_stwist_le _ _ _ _ _).trans ?_
    gcongr
    rw [sum_abs_mul]
    exact mul_le_mul (l1_cA_le hν) l1_cD_le (Finset.sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)
  have h3 : (of fun k j => W k j * Complex.exp ((a α β (2 ^ n) (label (hiPart L k)) * b α β (2 ^ n) (label (hiPart L j)) +
      ∑ q ∈ withCoin n p, θraw α β n L q * (sg (digo k q.2.1) * sg (digo j q.2.2)) : ℝ) * Complex.I) : Matrix (Bits (Fin n)) (Bits (Fin n)) ℂ) =
      stwist (withCoin n p)ᶜ (-θraw α β n L) (fun q k => digo k q.2.1) (fun q j => digo j q.2.2) Wf := Matrix.ext fun k j => by
    rw [stwist, of_apply, of_apply]
    simp only [Wf, of_apply]
    rw [phase_split (L := L) hν0 k j, ← Finset.sum_compl_add_sum (withCoin n p), prod_exp_mul_I, mul_left_comm, ← Complex.exp_add]
    congr 2
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    push_cast; ring
  have h4 : ∑ q ∈ (withCoin n p)ᶜ, |(-θraw α β n L) q| ≤ D / 2 ^ p := by
    simp only [Pi.neg_apply, abs_neg]; exact sum_compl_withCoin_le hν p
  have h5 : D / 2 ^ p ≤ D := div_le_self hD (one_le_pow₀ (by norm_num))
  have h6 : Real.exp (2 * ∑ q ∈ (withCoin n p)ᶜ, |(-θraw α β n L) q|) - 1 ≤ 2 * (D / 2 ^ p) * Real.exp (2 * D) :=
    (exp_sub_one_le (Y := 2 * D) (by positivity) (by linarith)).trans (by gcongr)
  rw [reMat_sub, h3]
  calc _ ≤ ‖stwist (withCoin n p)ᶜ (-θraw α β n L) (fun q k => digo k q.2.1) (fun q j => digo j q.2.2) Wf - Wf‖ := norm_reMat_le _
    _ ≤ (2 * (D / 2 ^ p) * Real.exp (2 * D)) * (Real.exp (2 * S) * ‖W‖) :=
        (norm_stwist_sub_le _ _ _ _ _).trans (mul_le_mul h6 h2 (norm_nonneg _) (by positivity))
    _ = _ := by ring

end Bound

end Jacobi
