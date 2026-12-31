import Jacobi.Concrete

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

variable {m n W : ℕ} {S : Finset (Fin (m + 1) × Fin (m + 2))}

/-! ### The entries of one step in the branch for the ends -/

/-- The sum of phases -/
def total {X : Type*} (l : List ((X → Fin 2) × ℝ)) (z : X) : ℝ := (l.map fun p => ((p.1 z).val : ℝ) * p.2).sum

lemma total_l₃ (φ : Fin (m + 2) → ℝ) (x : Bits (Fin (m + 2))) (c : Bits (Coins m W S)) :
    total (l₃ φ) (Sum.elim x c) = ∑ t, ((x t).val : ℝ) * φ t + ∑ q : S, ((Coins.pair c q * x q.1.2).val : ℝ) * Real.pi := by
  simp only [total, l₃, List.map_append, List.map_map, List.sum_append]
  rw [Finset.sum_map_toList, Finset.sum_map_toList]; rfl

lemma total_l₅ (φ : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) (σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2)
    (x : Bits (Fin (m + 2))) (J : Bits (Fin (m + 1))) (c : Bits (Coins m W S)) :
    total (l₅ φ ψ Φ σ) (Sum.elim (Sum.elim x J) c) = ∑ t : Fin (m + 1), (((1 + Coins.branch c) * x t.castSucc).val : ℝ) * φ t +
      ∑ q : S, (((1 + Coins.branch c) * (Coins.pair c q * x q.1.1.castSucc)).val : ℝ) * Real.pi +
      ∑ q : S, (((1 + Coins.branch c) * (1 + Coins.pair c q)).val : ℝ) * ψ q 0 + ∑ q : S, (((1 + Coins.branch c) * Coins.pair c q).val : ℝ) * ψ q 1 +
      ((1 + Coins.branch c).val * Φ + (Coins.branch c * σ (Sum.elim (Sum.elim x J) c)).val * Real.pi) := by
  simp only [total, l₅, List.map_append, List.map_map, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [Finset.sum_map_toList, Finset.sum_map_toList, Finset.sum_map_toList, Finset.sum_map_toList]; rfl

lemma exp_val_pi (b : Fin 2) : Complex.exp (((b.val : ℝ) * Real.pi : ℝ) * Complex.I) = (sg b : ℝ) := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by revert b; decide
  · simp [sg]
  · rw [show ((1 : Fin 2).val : ℝ) = 1 from Nat.cast_one, one_mul, Complex.exp_pi_mul_I]; simp [sg]

/-- The reflections after the Fourier transform of the state `0` -/
lemma sum_cond_fourier {A : unitaryGroup (Fin 2) ℂ} (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)) (f x : Bits (Fin n)) :
    ∑ w, (∏ t, cond A (f t) (x t) (w t)) * fourier n w 0 = ∏ t, if f t = 1 then if x t = 0 then 1 else 0 else ((1 / √2 : ℝ) : ℂ) := by
  have h0 : √((2 : ℝ) ^ n) = √2 ^ n := (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2 (by rw [← mul_pow, Real.mul_self_sqrt two_pos.le])
  have h1 (w : Bits (Fin n)) : fourier n w 0 = ∏ _t : Fin n, ((1 / √2 : ℝ) : ℂ) := by
    rw [fourier, of_apply, show label (0 : Bits (Fin n)) = 0 by simp [label], Finset.prod_const, Finset.card_fin, ← Complex.ofReal_pow, _root_.one_div_pow, h0]
    simp
  simp only [h1, ← Finset.prod_mul_distrib]
  refine Eq.trans (b := ∏ t, ∑ a, cond A (f t) (x t) a * ((1 / √2 : ℝ) : ℂ)) (by rw [Finset.prod_univ_sum, Fintype.piFinset_univ]) ?_
  refine Finset.prod_congr rfl fun t _ => ?_
  have h2 : ((1 / √2 : ℝ) : ℂ) * (1 / √2 : ℝ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt two_pos.le]; norm_num
  rw [Fin.sum_univ_two]
  generalize f t = e; generalize x t = a
  obtain rfl | rfl : e = 0 ∨ e = 1 := by revert e; decide
  · rw [cond_zero, cond_zero]; fin_cases a <;> simp
  · rw [hA, hA]; fin_cases a <;> simp [-one_div, -Complex.ofReal_div, h2]

/-- The amplitude of the layers of reflections if the first coin shows `1` -/
def refAmp (A : unitaryGroup (Fin 2) ℂ) (k j : Bits (Fin (m + 1))) (c : Bits (Coins m W S)) : ℂ :=
  (∏ t, cond A (f₆ t (Sum.elim (snoc k) c)) 0 (una j t)) * ∏ t, if f₄ t (Sum.elim (una j) c) = 1 then if snoc k t = 0 then 1 else 0 else ((1 / √2 : ℝ) : ℂ)

/-- The amplitude does not depend on the coins that select a digit. -/
lemma refAmp_congr (A : unitaryGroup (Fin 2) ℂ) (k j : Bits (Fin (m + 1))) {c c' : Bits (Coins m W S)} (h1 : Coins.branch c = Coins.branch c')
    (h2 : Coins.join c = Coins.join c') (h3 : Coins.dir c = Coins.dir c') : refAmp A k j c = refAmp A k j c' := by
  have h4 (t) : f₆ t (Sum.elim (snoc k) c) = f₆ t (Sum.elim (snoc k) c') := by
    change Coins.branch c * Fin.snoc (α := fun _ => Fin 2) (fun t : Fin m => 1 + go (m + 1) (th (pos (snoc k))) (Coins.join c) (1 + Coins.dir c) (m + 1 - t)) 1 t = _
    rw [h1, h2, h3]; rfl
  have h5 (t) : f₄ t (Sum.elim (una j) c) = f₄ t (Sum.elim (una j) c') := by
    change Coins.branch c * Fin.snoc (α := fun _ => Fin 2) (fun t : Fin (m + 1) => 1 + go (m + 1) (th (m + 1 - pos (una j))) (Coins.join c) (Coins.dir c) (t + 1)) 1 t = _
    rw [h1, h2, h3]; rfl
  simp only [refAmp, h4, h5]

lemma entry_ends {A : unitaryGroup (Fin 2) ℂ} (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ))
    (φ : Fin (m + 2) → ℝ) (φ' : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) (σ : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S) → Fin 2)
    {c : Bits (Coins m W S)} (hc : Coins.branch c = 1) (k j : Bits (Fin (m + 1))) :
    oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ σ) c (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
      (sg (σ (Sum.elim (Sum.elim (snoc k) (una j)) c)) : ℝ) * refAmp A k j c := by
  have h2 : (1 + 1 : Fin 2) = 0 := rfl
  rw [oneStep_apply (J := una j) (z := 0) _ _ _ _ _ _ _ _ _ _ _ (fun t => ?_) fun t => ?_, sum_cond_fourier hA]
  · rw [show (List.map (fun p => ((p.1 (Sum.elim (Sum.elim (snoc k) (una j)) c)).val : ℝ) * p.2) (l₅ φ' ψ Φ σ)).sum = _ from total_l₅ φ' ψ Φ σ _ _ _,
      show (List.map (fun p => ((p.1 (Sum.elim (0 : Bits (Fin (m + 2))) c)).val : ℝ) * p.2) (l₃ φ)).sum = _ from total_l₃ φ _ _]
    simp only [hc, h2, zero_mul, one_mul, Fin.val_zero, Nat.cast_zero, Finset.sum_const_zero, zero_add, Pi.zero_apply, mul_zero, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    rw [exp_val_pi, refAmp]; ring
  · change _ = Coins.branch c * una (fun t => snoc j t.castSucc) t
    rw [hc, one_mul]; simp [snoc]
  · change 0 = snoc j t + (Fin.snoc (α := fun _ => Fin 2) (fun t => Coins.branch c * una (una j) t) 0 t + (1 + Coins.branch c) * Coins.refl c)
    rw [hc, h2, zero_mul, add_zero]
    simp only [one_mul, una_una]
    exact ((show ∀ a : Fin 2, a + a = 0 by decide) _).symm

/-- The amplitude if the coins connect the positions -/
lemma refAmp_link {A : unitaryGroup (Fin 2) ℂ} (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ))
    {c : Bits (Coins m W S)} (hc : Coins.branch c = 1) (k j : Bits (Fin (m + 1)))
    (h : Link (m + 1) (label k).size (m + 1 - (label (unf j)).size) (Coins.join c) (Coins.dir c)) :
    refAmp A k j c = ((1 / √2 * (1 / √2) ^ (label k).size * (1 / √2) ^ (label (unf j)).size : ℝ) : ℂ) := by
  have hs : (label k).size ≤ m + 1 := Nat.size_le.2 (label_lt k)
  have hu : (label (unf j)).size ≤ m := Nat.size_le.2 (label_lt _)
  have h1 (t : Fin (m + 1)) : f₄ t.castSucc (Sum.elim (una j) c) = 1 + th (label k).size (t + 1) := by
    change Coins.branch c * Fin.snoc (α := fun _ => Fin 2) (fun t : Fin (m + 1) => 1 + go (m + 1) (th (m + 1 - pos (una j))) (Coins.join c) (Coins.dir c) (t + 1)) 1 t.castSucc = _
    rw [hc, one_mul, Fin.snoc_castSucc, pos_una, go, h.fst hs (by omega) (by omega) (by omega)]
  have h2 : f₄ (Fin.last (m + 1)) (Sum.elim (una j) c) = 1 := by
    change Coins.branch c * Fin.snoc (α := fun _ => Fin 2) _ 1 (Fin.last (m + 1)) = _
    rw [hc, one_mul, Fin.snoc_last]
  have h3 (t : Fin m) : f₆ t.castSucc (Sum.elim (snoc k) c) = 1 + th (m + 1 - (label (unf j)).size) (m + 1 - t) := by
    change Coins.branch c * Fin.snoc (α := fun _ => Fin 2) (fun t : Fin m => 1 + go (m + 1) (th (pos (snoc k))) (Coins.join c) (1 + Coins.dir c) (m + 1 - t)) 1 t.castSucc = _
    rw [hc, one_mul, Fin.snoc_castSucc, pos_snoc, go, show 1 + (1 + Coins.dir c) = Coins.dir c by generalize Coins.dir c = d; revert d; decide,
      add_comm (Coins.dir c * _), h.snd hs (by omega) (by omega) (by omega)]
  have h4 : f₆ (Fin.last m) (Sum.elim (snoc k) c) = 1 := by
    change Coins.branch c * Fin.snoc (α := fun _ => Fin 2) _ 1 (Fin.last m) = _
    rw [hc, one_mul, Fin.snoc_last]
  rw [refAmp, Fin.prod_univ_castSucc, Fin.prod_univ_castSucc (n := m + 1)]
  simp only [h1, h2, h3, h4]
  have h5 (t : Fin m) : cond A (1 + th (m + 1 - (label (unf j)).size) (m + 1 - t)) 0 (una j t.castSucc) =
      if (t : ℕ) < (label (unf j)).size then ((1 / √2 : ℝ) : ℂ) else if unf j t = 0 then 1 else 0 := by
    rw [una_castSucc]
    split_ifs with h6 h7
    · rw [th_of_lt (by omega), add_zero, hA, ite_eq_right (by simp)]
    · rw [th_of_le (by omega), show (1 + 1 : Fin 2) = 0 from rfl, cond_zero, ite_eq_left h7.symm]
    · rw [th_of_le (by omega), show (1 + 1 : Fin 2) = 0 from rfl, cond_zero, ite_eq_right fun h => h7 h.symm]
  have h6 (t : Fin (m + 1)) : (if 1 + th (label k).size (t + 1) = 1 then if snoc k t.castSucc = 0 then 1 else 0 else ((1 / √2 : ℝ) : ℂ)) =
      if (t : ℕ) < (label k).size then ((1 / √2 : ℝ) : ℂ) else if k t = 0 then 1 else 0 := by
    rw [snoc_castSucc]
    by_cases h7 : (t : ℕ) < (label k).size
    · rw [th_of_le (by omega), ite_eq_left h7, ite_eq_right (by decide)]
    · rw [th_of_lt (by omega), ite_eq_right h7, add_zero, ite_eq_left rfl]
  simp only [h5, h6]
  rw [prod_size, prod_size, hA, ite_eq_right (by simp), ite_eq_left trivial, ite_eq_left (snoc_last k)]
  push_cast; ring

/-! ### The mean value over the coins -/

/-- The state of all coins -/
def coins (b : Fin 2) (a : Bits (Unit ⊕ S)) (e : Bits (Fin (m + 3) ⊕ Unit)) (B : Bits (Fin (W + 1))) : Bits (Coins m W S) :=
  Sum.elim (fun _ => b) (Sum.elim a (Sum.elim e B))

/-- The probabilities of all coins -/
def chances (P : ℝ) (q : Unit ⊕ S → ℝ) (γ : ℝ) : Coins m W S → ℝ := Sum.elim (fun _ => P) (Sum.elim q (Sum.elim (linkCoins (m + 1) γ) fun _ => 1 / 2))

lemma sum_weight_mul {κ : Type*} [Fintype κ] [DecidableEq κ] (q : κ → ℝ) (v : ℂ) : ∑ c, (weight q c : ℂ) * v = v := by
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_weight, Complex.ofReal_one, one_mul]

/-- The mean value over all coins is a mean value over the two branches. -/
lemma sum_coins (P : ℝ) (q : Unit ⊕ S → ℝ) (γ : ℝ) (f : Bits (Coins m W S) → ℂ) {v₀ v₁ : ℂ}
    (h0 : ∀ e B, ∑ a, (weight q a : ℂ) * f (coins 0 a e B) = v₀)
    (h1 : ∀ a, ∑ e, (weight (linkCoins (m + 1) γ) e : ℂ) * ∑ B, (weight (fun _ : Fin (W + 1) => 1 / 2) B : ℂ) * f (coins 1 a e B) = v₁) :
    ∑ c, (weight (chances P q γ) c : ℂ) * f c = (1 - P) * v₀ + P * v₁ := by
  have h2 (g : Bits Unit → ℂ) : ∑ b, g b = g (fun _ => 0) + g (fun _ => 1) :=
    (Fintype.sum_equiv (Equiv.funUnique Unit (Fin 2)) g (fun b => g fun _ => b) fun b => congrArg g (funext fun _ => rfl)).trans (Fin.sum_univ_two _)
  have h3 (g : Bits (Coins m W S) → ℂ) : ∑ c, g c = ∑ B, ∑ e, ∑ a, (g (coins 0 a e B) + g (coins 1 a e B)) := by
    refine (sum_bits g).trans ((sum_bits _).trans ((sum_bits _).trans ?_))
    simp only [h2]; rfl
  have h4 (b : Fin 2) : weight (fun _ : Unit => P) (fun _ => b) = if b = 1 then P else 1 - P := by simp [weight]
  have h5 (b a e B) : (weight (chances P q γ) (coins b a e B : Bits (Coins m W S)) : ℂ) * f (coins b a e B) =
      (if b = 1 then P else 1 - P : ℝ) * (weight (fun _ => 1 / 2) B * (weight (linkCoins (m + 1) γ) e * (weight q a * f (coins b a e B)))) := by
    rw [show weight (chances P q γ) (coins b a e B : Bits (Coins m W S)) = _ from (weight_sum _ _ _ _).trans (congrArg _ ((weight_sum _ _ _ _).trans (congrArg _ (weight_sum _ _ _ _)))), h4]
    push_cast; ring
  rw [h3]
  simp only [h5, Finset.sum_add_distrib, ← Finset.mul_sum, h0, sum_weight_mul]
  congr 1
  · rw [ite_eq_right (by decide)]; push_cast; rfl
  · rw [ite_eq_left trivial]; congr 1
    refine Eq.trans ?_ ((Finset.sum_congr rfl fun a _ => congrArg _ (h1 a)).trans (sum_weight_mul q v₁))
    simp only [Finset.mul_sum]
    refine ((Finset.sum_comm.trans (Finset.sum_congr rfl fun e _ => Finset.sum_comm)).trans Finset.sum_comm).trans ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun B _ => by ring

/-- The digit that controls the sign: a digit of `ζ` if the coins connect the positions and if `δ = 1` -/
def digitCtrl (W : ℕ) (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2) (z : Bits ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Coins m W S)) : Fin 2 :=
  pick (dgt W (ζ (z ∘ .inl)) (link (m + 1) (pos (z ∘ .inl ∘ .inl)) (m + 1 - pos (z ∘ .inl ∘ .inr)) (Coins.join (z ∘ .inr)) (Coins.dir (z ∘ .inr)) * δ (z ∘ .inl)))
    (Coins.sel (z ∘ .inr)) (W + 1)

/-- **The mean entry in the branch for the ends** -/
lemma mean_ends {A : unitaryGroup (Fin 2) ℂ} (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ))
    (φ : Fin (m + 2) → ℝ) (φ' : Fin (m + 1) → ℝ) (ψ : S → Fin 2 → ℝ) (Φ : ℝ) {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} (hζ : Small W ζ)
    (δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2) (γ : ℝ) (k j : Bits (Fin (m + 1))) (a : Bits (Unit ⊕ S)) :
    ∑ e, (weight (linkCoins (m + 1) γ) e : ℂ) * ∑ B, (weight (fun _ : Fin (W + 1) => 1 / 2) B : ℂ) *
      oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ (digitCtrl W ζ δ)) (coins 1 a e B) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
    (((δ (Sum.elim (snoc k) (una j))).val * ((ζ (Sum.elim (snoc k) (una j)) + 1) / 2 ^ W) * (wq γ ((label k).size + (label (unf j)).size - (m + 1)) *
      (1 / √2 * (1 / √2) ^ (label k).size * (1 / √2) ^ (label (unf j)).size)) : ℝ) : ℂ) := by
  set x : Bits (Fin (m + 2) ⊕ Fin (m + 1)) := Sum.elim (snoc k) (una j)
  have hs : (label k).size ≤ m + 1 := Nat.size_le.2 (label_lt k)
  have hu : (label (unf j)).size ≤ m := Nat.size_le.2 (label_lt _)
  let V (e : Bits (Fin (m + 3) ⊕ Unit)) : Fin 2 := link (m + 1) (label k).size (m + 1 - (label (unf j)).size) (ext (e ∘ .inl)) (e (.inr ()))
  have h1 (e B) : oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ (digitCtrl W ζ δ)) (coins 1 a e B : Bits (Coins m W S)) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
      (sg (pick (dgt W (ζ x) (V e * δ x)) (ext B) (W + 1)) : ℝ) * refAmp A k j (coins 1 a e 0 : Bits (Coins m W S)) := by
    rw [entry_ends hA φ φ' ψ Φ _ (rfl : Coins.branch (coins 1 a e B) = 1), refAmp_congr A k j (c := coins 1 a e B) (c' := coins 1 a e 0) rfl rfl rfl]
    have h2 : digitCtrl W ζ δ (Sum.elim x (coins 1 a e B : Bits (Coins m W S))) =
        pick (dgt W (ζ x) (link (m + 1) (pos (snoc k)) (m + 1 - pos (una j)) (ext (e ∘ .inl)) (e (.inr ())) * δ x)) (ext B) (W + 1) := rfl
    rw [h2, pos_snoc, pos_una]
  have h2 (e : Bits (Fin (m + 3) ⊕ Unit)) : ((V e).val : ℂ) * refAmp A k j (coins 1 a e 0 : Bits (Coins m W S)) =
      (V e).val * ((1 / √2 * (1 / √2) ^ (label k).size * (1 / √2) ^ (label (unf j)).size : ℝ) : ℂ) := by
    classical
    have h3 := link_eq (n := m + 1) hs (Nat.sub_le (m + 1) (label (unf j)).size) (c := ext (e ∘ .inl)) (e (.inr ()))
    by_cases h4 : Link (m + 1) (label k).size (m + 1 - (label (unf j)).size) (ext (e ∘ .inl)) (e (.inr ()))
    · rw [refAmp_link hA (c := coins 1 a e 0) rfl k j h4]
    · rw [show V e = 0 from h3.trans (ite_eq_right h4)]; simp
  have h3 (e : Bits (Fin (m + 3) ⊕ Unit)) : ∑ B : Bits (Fin (W + 1)), (weight (fun _ => 1 / 2) B : ℂ) * (sg (pick (dgt W (ζ x) (V e * δ x)) (ext B) (W + 1)) : ℝ) =
      (V e).val * ((δ x).val * ((ζ x + 1) / 2 ^ W) : ℝ) := by
    have h4 := mean_dgt (hζ x).1 (hζ x).2 (V e * δ x)
    have h5 : ((V e * δ x).val : ℝ) = (V e).val * (δ x).val := by
      generalize V e = a; generalize δ x = b; fin_cases a <;> fin_cases b <;> simp
    rw [h5] at h4
    exact_mod_cast h4.trans (mul_assoc _ _ _)
  have h4 (e : Bits (Fin (m + 3) ⊕ Unit)) : (weight (linkCoins (m + 1) γ) e : ℂ) * ∑ B, (weight (fun _ : Fin (W + 1) => 1 / 2) B : ℂ) *
      oneStep A (fourier (m + 2)) f₁ f₆ f₂ f₄ (l₃ φ) (l₅ φ' ψ Φ (digitCtrl W ζ δ)) (coins 1 a e B) (Sum.elim (snoc k) 0) (Sum.elim (snoc j) 0) =
      (weight (linkCoins (m + 1) γ) e : ℂ) * (V e).val * (((δ x).val * ((ζ x + 1) / 2 ^ W) : ℝ) * ((1 / √2 * (1 / √2) ^ (label k).size * (1 / √2) ^ (label (unf j)).size : ℝ) : ℂ)) := by
    simp only [h1, ← mul_assoc]
    rw [← Finset.sum_mul, h3]
    linear_combination (weight (linkCoins (m + 1) γ) e : ℂ) * (((δ x).val * ((ζ x + 1) / 2 ^ W) : ℝ) : ℂ) * h2 e
  simp only [h4]
  rw [← Finset.sum_mul, prob_link hs (Nat.sub_le _ _), show ((label k).size - (m + 1 - (label (unf j)).size : ℕ) : ℤ) = (label k).size + (label (unf j)).size - (m + 1) by omega]
  push_cast; ring

end Jacobi
