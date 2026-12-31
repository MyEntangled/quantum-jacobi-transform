import Jacobi.EndsEntry

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

variable {m n W : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))}

/-! ### The entries of one step in the branch for the wave part -/

lemma entry_wave (A : unitaryGroup (Fin 2) ℂ) (φ : Fin (m + 2) → ℝ) (φ' : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ)
    (σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2) {c : Bits (Coins m W S)} (hc : Coins.branch c = 0) (k j : Bits (Fin (m + 1))) :
    oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ σ) c (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
      Complex.exp ((∑ t, ((fold (Coins.refl c) j t).val : ℝ) * φ t + ∑ t, ((k t).val : ℝ) * φ' t + Φ : ℝ) * Complex.I) *
      (∏ q : S, (sg (Coins.pair c q * (fold (Coins.refl c) j q.1.2 + k q.1.1)) : ℝ) *
        Complex.exp ((((1 + Coins.pair c q).val : ℝ) * ψ q 0 + ((Coins.pair c q).val : ℝ) * ψ q 1 : ℝ) * Complex.I)) *
      fourier (m + 2) (snoc k) (fold (Coins.refl c) j) := by
  set x := fold (Coins.refl c) j
  rw [oneStep_apply (J := 0) (z := x) _ _ _ _ _ _ _ _ _ _ _ (fun t => ?_) fun t => ?_]
  · have h1 (t) : f₆ t (Sum.elim (snoc k) c) = 0 := by change Coins.branch c * _ = 0; rw [hc, zero_mul]
    have h2 (t) : f₄ t (Sum.elim (0 : Bits (Fin (m + 1))) c) = 0 := by change Coins.branch c * _ = 0; rw [hc, zero_mul]
    simp only [h1, h2, cond_zero, Pi.zero_apply, ite_true, Finset.prod_const_one, one_mul, Fintype.prod_boole]
    rw [Fintype.sum_eq_single (snoc k) fun w hw => by rw [ite_eq_right fun h => hw (funext fun t => (h t).symm), zero_mul], ite_eq_left fun _ => rfl, one_mul,
      show (List.map (fun p => ((p.1 (Sum.elim (Sum.elim (snoc k) 0) c)).val : ℝ) * p.2) (l₅ φ' ψ Φ σ)).sum = _ from total_l₅ φ' ψ Φ σ _ _ _,
      show (List.map (fun p => ((p.1 (Sum.elim x c)).val : ℝ) * p.2) (l₃ φ)).sum = _ from total_l₃ φ _ _]
    have h3 : ∏ q : S, ((sg (Coins.pair c q * (x q.1.2 + k q.1.1)) : ℝ) *
        Complex.exp ((((1 + Coins.pair c q).val : ℝ) * ψ q 0 + ((Coins.pair c q).val : ℝ) * ψ q 1 : ℝ) * Complex.I)) =
        Complex.exp ((∑ q : S, (((Coins.pair c q * x q.1.2).val : ℝ) * Real.pi + ((Coins.pair c q * k q.1.1).val : ℝ) * Real.pi +
          (((1 + Coins.pair c q).val : ℝ) * ψ q 0 + ((Coins.pair c q).val : ℝ) * ψ q 1)) : ℝ) * Complex.I) := by
      rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [mul_add, sg_add, Complex.ofReal_mul, ← exp_val_pi, ← exp_val_pi, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h3, ← Complex.exp_add, mul_right_comm, ← Complex.exp_add]
    congr 2
    simp only [hc, add_zero, one_mul, zero_mul, snoc_castSucc, Finset.sum_add_distrib, Fin.val_zero, Nat.cast_zero, show (1 : Fin 2).val = 1 from rfl, Nat.cast_one]
    push_cast; ring
  · change 0 = Coins.branch c * _; rw [hc, zero_mul]
  · change x t = snoc j t + (Fin.snoc (α := fun _ => Fin 2) (fun t => Coins.branch c * una (0 : Bits (Fin (m + 1))) t) 0 t + (1 + Coins.branch c) * Coins.refl c)
    simp only [hc, zero_mul, add_zero, one_mul]
    refine Fin.lastCases ?_ (fun t => ?_) t
    · simp [x, fold, snoc]
    · simp [x, fold, snoc]

/-- The probabilities of the coins for the wave part -/
def waveCoins (S : Finset (Fin (m + 1) × Fin (m + 2))) (ψ : Fin (m + 1) × Fin (m + 2) → ℝ) : Unit ⊕ S → ℝ :=
  Sum.elim (fun _ => 1 / 2) fun q => |Real.sin (ψ q)| / (|Real.cos (ψ q)| + |Real.sin (ψ q)|)

/-- The phases that belong to the two states of the coin for a pair of qubits -/
def wavePhase (ψ : Fin (m + 1) × Fin (m + 2) → ℝ) (q : S) (b : Fin 2) : ℝ :=
  if b = 1 then Complex.arg (Real.sin (ψ q) * Complex.I) else Complex.arg (Real.cos (ψ q))

lemma cos_add_sin_pos (ψ : ℝ) : 0 < |Real.cos ψ| + |Real.sin ψ| := by
  by_contra h
  have h1 : Real.cos ψ = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg (Real.sin ψ), abs_nonneg (Real.cos ψ)])
  have h2 : Real.sin ψ = 0 := abs_nonpos_iff.1 (by linarith [abs_nonneg (Real.sin ψ), abs_nonneg (Real.cos ψ)])
  have := Real.sin_sq_add_cos_sq ψ
  rw [h1, h2] at this; norm_num at this

lemma waveCoins_mem (ψ : Fin (m + 1) × Fin (m + 2) → ℝ) (t : Unit ⊕ S) : waveCoins S ψ t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases t with t | q
  · norm_num [waveCoins]
  · exact ⟨by simp only [waveCoins, Sum.elim_inr]; positivity, div_le_one_of_le₀ (by linarith [abs_nonneg (Real.cos (ψ q))]) (cos_add_sin_pos _).le⟩

/-- The mean value over one coin gives the phase `ψ` with the sign `y`. -/
lemma mean_pair (ψ : ℝ) (y : Fin 2) :
    (1 - (|Real.sin ψ| / (|Real.cos ψ| + |Real.sin ψ|) : ℝ) : ℂ) * Complex.exp ((Complex.arg (Real.cos ψ) : ℝ) * Complex.I) +
      (|Real.sin ψ| / (|Real.cos ψ| + |Real.sin ψ|) : ℝ) * ((sg y : ℝ) * Complex.exp ((Complex.arg (Real.sin ψ * Complex.I) : ℝ) * Complex.I)) =
      ((1 / (|Real.cos ψ| + |Real.sin ψ|) : ℝ) : ℂ) * Complex.exp ((ψ * sg y : ℝ) * Complex.I) := by
  have h0 := cos_add_sin_pos ψ
  have h1 := Complex.norm_mul_exp_arg_mul_I (Real.cos ψ)
  have h2 := Complex.norm_mul_exp_arg_mul_I (Real.sin ψ * Complex.I)
  rw [norm_mul, Complex.norm_I, mul_one] at h2
  rw [Complex.norm_real, Real.norm_eq_abs] at h1 h2
  have h3 : Complex.exp ((ψ * sg y : ℝ) * Complex.I) = Real.cos ψ + (sg y : ℝ) * (Real.sin ψ * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases sg_eq_or y with h | h <;> rw [h] <;> simp
  rw [h3, show (1 - (|Real.sin ψ| / (|Real.cos ψ| + |Real.sin ψ|) : ℝ) : ℂ) = ((1 / (|Real.cos ψ| + |Real.sin ψ|) * |Real.cos ψ| : ℝ) : ℂ) by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub]; congr 1; field_simp; ring]
  generalize Complex.exp ((Complex.arg (Real.cos ψ) : ℝ) * Complex.I) = a at *
  generalize Complex.exp ((Complex.arg (Real.sin ψ * Complex.I) : ℝ) * Complex.I) = b at *
  push_cast at h1 h2 ⊢
  linear_combination (1 / (|Real.cos ψ| + |Real.sin ψ| : ℂ)) * h1 + (1 / (|Real.cos ψ| + |Real.sin ψ| : ℂ)) * (sg y : ℂ) * h2

/-- **The mean entry in the branch for the wave part** -/
lemma mean_wave (A : unitaryGroup (Fin 2) ℂ) (a₀ : ℝ) (β : Fin (m + 2) → ℝ) (φ' : Fin (m + 1) → ℝ) (ψ : Fin (m + 1) × Fin (m + 2) → ℝ)
    (σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2) (k j : Bits (Fin (m + 1))) (e : Bits (Fin (m + 3) ⊕ Unit)) (B : Bits (Fin (W + 1))) :
    ∑ a, (weight (waveCoins S ψ) a : ℂ) * oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ fun t => -2 * (a₀ * β t)) (l₅ φ' (wavePhase ψ) (a₀ * ∑ t, β t) σ)
      (coins 0 a e B) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
    ((1 / (2 * ∏ q ∈ S, (|Real.cos (ψ q)| + |Real.sin (ψ q)|)) : ℝ) : ℂ) * ∑ s : Fin 2,
      Complex.exp ((a₀ * ∑ t, β t * sg (fold s j t) + ∑ u, φ' u * ((k u).val : ℝ) : ℝ) * Complex.I) * twist S ψ ((fourier (m + 2)).submatrix snoc id) k (fold s j) := by
  let g (s : Fin 2) (q : S) (b : Fin 2) : ℂ := (sg (b * (fold s j q.1.2 + k q.1.1)) : ℝ) *
    Complex.exp ((((1 + b).val : ℝ) * wavePhase ψ q 0 + (b.val : ℝ) * wavePhase ψ q 1 : ℝ) * Complex.I)
  have h1 (s : Fin 2) (p : Bits S) : (weight (waveCoins S ψ) (Sum.elim (fun _ => s) p) : ℂ) * oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ fun t => -2 * (a₀ * β t))
      (l₅ φ' (wavePhase ψ) (a₀ * ∑ t, β t) σ) (coins 0 (Sum.elim (fun _ => s) p) e B) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
      (1 / 2 : ℝ) * (Complex.exp ((a₀ * ∑ t, β t * sg (fold s j t) + ∑ u, φ' u * ((k u).val : ℝ) : ℝ) * Complex.I) * fourier (m + 2) (snoc k) (fold s j)) *
        ((weight (fun q : S => |Real.sin (ψ q)| / (|Real.cos (ψ q)| + |Real.sin (ψ q)|)) p : ℂ) * ∏ q, g s q (p q)) := by
    have h2 : weight (waveCoins S ψ) (Sum.elim (fun _ => s) p) = 1 / 2 * weight (fun q : S => |Real.sin (ψ q)| / (|Real.cos (ψ q)| + |Real.sin (ψ q)|)) p := by
      rw [waveCoins, weight_sum, show weight (fun _ : Unit => 1 / 2) (fun _ => s) = 1 / 2 by simp [weight]; norm_num]
    have h3 : ∑ t, ((fold s j t).val : ℝ) * (-2 * (a₀ * β t)) + ∑ t, ((k t).val : ℝ) * φ' t + a₀ * ∑ t, β t =
        a₀ * ∑ t, β t * sg (fold s j t) + ∑ u, φ' u * ((k u).val : ℝ) := by
      simp only [sg_eq, Finset.mul_sum]
      rw [add_right_comm, ← Finset.sum_add_distrib]
      congr 1 <;> exact Finset.sum_congr rfl fun t _ => by ring
    have h4 : Coins.refl (coins 0 (Sum.elim (fun _ => s) p) e B : Bits (Coins m W S)) = s := rfl
    have h5 (q : S) : Coins.pair (coins 0 (Sum.elim (fun _ => s) p) e B : Bits (Coins m W S)) q = p q := rfl
    rw [entry_wave A _ _ _ _ _ rfl, h2, ← h3]
    simp only [h4, h5, g]
    push_cast; ring
  have h6 (s : Fin 2) : ∑ p : Bits S, (weight (fun q : S => |Real.sin (ψ q)| / (|Real.cos (ψ q)| + |Real.sin (ψ q)|)) p : ℂ) * ∏ q, g s q (p q) =
      ((1 / ∏ q ∈ S, (|Real.cos (ψ q)| + |Real.sin (ψ q)|) : ℝ) : ℂ) * ∏ q ∈ S, Complex.exp ((ψ q * (sg (k q.1) * sg (fold s j q.2)) : ℝ) * Complex.I) := by
    rw [sum_weight_prod, ← Finset.prod_coe_sort S, ← Finset.prod_coe_sort S fun q => Complex.exp ((ψ q * (sg (k q.1) * sg (fold s j q.2)) : ℝ) * Complex.I), one_div,
      ← Finset.prod_inv_distrib, Complex.ofReal_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ => ?_
    have h7 := mean_pair (ψ q) (fold s j q.1.2 + k q.1.1)
    rw [sg_add, mul_comm (sg (fold s j q.1.2))] at h7
    rw [← one_div, ← h7]
    simp [g, wavePhase, sg_add, mul_comm (sg (fold s j q.1.2)), show sg 0 = 1 by simp [sg]]
  have h8 (f : Bits (Unit ⊕ S) → ℂ) : ∑ a, f a = ∑ s : Fin 2, ∑ p, f (Sum.elim (fun _ => s) p) := by
    rw [sum_bits, Finset.sum_comm]
    exact Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)) _ _ fun b => by rfl
  refine (h8 _).trans (Eq.trans (Finset.sum_congr rfl fun s _ => ?_) (Finset.mul_sum _ _ _).symm)
  rw [Finset.sum_congr rfl fun (p : Bits S) _ => h1 s p, ← Finset.mul_sum, h6, twist, of_apply, submatrix_apply]
  push_cast
  simp only [id_eq]
  field_simp

end Jacobi
