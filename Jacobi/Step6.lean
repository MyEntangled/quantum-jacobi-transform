import Jacobi.Parts6
import Jacobi.Approx
import Jacobi.Factor

/-!
# One step of Theorem 6: a block of the circuit approximates `sin(π/2M) V`
-/

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

namespace T6

/-! ### The coins of the rest of the phase -/

section Coins

variable {α β : ℝ} {m p G : ℕ}

/-- The coins of the phase: the pairs of digits that we keep -/
abbrev KQ6 (m p : ℕ) := {q : Fin 2 × Option (Fin (m + 1)) × Option (Fin (m + 1)) // q ∈ withCoin (m + 1) p}

instance instFintypeKQ6 (m p : ℕ) : Fintype (KQ6 m p) := Finset.Subtype.fintype _

instance instDecEqKQ6 (m p : ℕ) : DecidableEq (KQ6 m p) := Subtype.instDecidableEq

/-- The angle of a coin -/
def θ6 (α β : ℝ) (G : ℕ) (q : KQ6 m p) : ℝ := |θraw α β (m + 1) (lowL m G) q.1|

/-- The sign of the angle of a coin -/
def sq6 (α β : ℝ) (G : ℕ) (q : KQ6 m p) : Fin 2 := if θraw α β (m + 1) (lowL m G) q.1 < 0 then 1 else 0

/-- The digit of the degree of a coin -/
def oL6 (q : KQ6 m p) : Option (Fin (m + 1)) := q.1.2.1

/-- The digit of the position of a coin -/
def oR6 (q : KQ6 m p) : Option (Fin (m + 1)) := q.1.2.2

lemma θ6_zq (k j : Bits (Fin (m + 1))) (q : KQ6 m p) :
    θ6 α β G q * zq (sq6 α β G) oL6 oR6 k j q = θraw α β (m + 1) (lowL m G) q.1 * (sg (digo k q.1.2.1) * sg (digo j q.1.2.2)) := by
  unfold θ6 zq sq6 oL6 oR6
  split_ifs with h
  · rw [abs_of_neg h]; simp [sg]
  · rw [abs_of_nonneg (not_lt.1 h)]; simp [sg]

lemma sum_θ6_zq (k j : Bits (Fin (m + 1))) :
    ∑ q, θ6 α β G q * zq (sq6 α β G) (oL6 (p := p)) oR6 k j q =
      ∑ q ∈ withCoin (m + 1) p, θraw α β (m + 1) (lowL m G) q * (sg (digo k q.2.1) * sg (digo j q.2.2)) := by
  simp only [θ6_zq]
  exact Finset.sum_coe_sort (withCoin (m + 1) p) fun q => θraw α β (m + 1) (lowL m G) q * (sg (digo k q.2.1) * sg (digo j q.2.2))

lemma sum_θ6_le (hα : -1 < α) (hβ : -1 < β) : ∑ q, θ6 α β G (q : KQ6 m p) ≤ cPh α β / 2 ^ G := by
  have hν : (2 : ℝ) ^ (m + 1) / 2 ≤ ν α β (2 ^ (m + 1) : ℕ) := by simpa using ν_ge hα hβ (N := 2 ^ (m + 1)) Nat.one_le_two_pow
  have h1 : ∑ q, θ6 α β G (q : KQ6 m p) = ∑ q ∈ withCoin (m + 1) p, |θraw α β (m + 1) (lowL m G) q| :=
    Finset.sum_coe_sort (withCoin (m + 1) p) fun q => |θraw α β (m + 1) (lowL m G) q|
  rw [h1]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _).trans ?_
  refine (sum_abs_θraw_le hν).trans ?_
  have h2 := pow_lowL_le m G
  have h3 : (0 : ℝ) ≤ (2 ^ lowL m G - 1) / 2 ^ (m + 1) :=
    div_nonneg (by linarith [one_le_pow₀ (M₀ := ℝ) (n := lowL m G) one_le_two]) (by positivity)
  have h4 : (0 : ℝ) ≤ 8 * Real.pi * |ρ α β| + 2 * |χ α| := by positivity
  calc _ ≤ (8 * Real.pi * |ρ α β| + 2 * |χ α|) * (1 / 2 ^ G) := mul_le_mul_of_nonneg_left h2 h4
    _ ≤ cPh α β * (1 / 2 ^ G) := by gcongr; unfold cPh; linarith
    _ = _ := by ring

/-- The factor `κ_c` of the coins of the phase -/
def κ6 (α β : ℝ) (m p G : ℕ) : ℝ := 1 / ∏ q : KQ6 m p, (Real.cos (θ6 α β G q) + Real.sin (θ6 α β G q))

lemma θ6_mem (hα : -1 < α) (hβ : -1 < β) (hG : cPh α β ≤ 2 ^ G) (q : KQ6 m p) : 0 ≤ θ6 α β G q ∧ θ6 α β G q ≤ 1 := by
  refine ⟨abs_nonneg _, ?_⟩
  have h1 := sum_θ6_le hα hβ (G := G) (m := m) (p := p)
  have h2 : θ6 α β G q ≤ ∑ q, θ6 α β G q := Finset.single_le_sum (fun q _ => abs_nonneg _) (mem_univ q)
  have h3 : cPh α β / 2 ^ G ≤ 1 := (div_le_one (by positivity)).2 hG
  linarith

lemma κ6_mem (hα : -1 < α) (hβ : -1 < β) (hG : cPh α β ≤ 2 ^ G) :
    0 < κ6 α β m p G ∧ κ6 α β m p G ≤ 1 ∧ 1 - cPh α β / 2 ^ G ≤ κ6 α β m p G := by
  have h0 (q : KQ6 m p) := θ6_mem hα hβ hG q
  have h1 (q : KQ6 m p) : 1 ≤ Real.cos (θ6 α β G q) + Real.sin (θ6 α β G q) := by
    obtain ⟨h2, h3⟩ := cos_sin_nonneg (h0 q).1 (h0 q).2
    have h4 := Real.sin_sq_add_cos_sq (θ6 α β G q)
    nlinarith
  have h2 : 1 ≤ ∏ q : KQ6 m p, (Real.cos (θ6 α β G q) + Real.sin (θ6 α β G q)) := one_le_prod₀ fun q _ => h1 q
  have h3 : ∏ q : KQ6 m p, (Real.cos (θ6 α β G q) + Real.sin (θ6 α β G q)) ≤ Real.exp (∑ q : KQ6 m p, θ6 α β G q) := by
    rw [Real.exp_sum]
    refine prod_le_prod₀ (fun q _ => (zero_le_one.trans (h1 q))) fun q _ => ?_
    have h4 := Real.add_one_le_exp (θ6 α β G q)
    have h5 := Real.sin_le (h0 q).1
    have h6 := Real.cos_le_one (θ6 α β G q)
    linarith
  have h4 := sum_θ6_le hα hβ (G := G) (m := m) (p := p)
  have h5 : Real.exp (-(cPh α β / 2 ^ G)) ≤ κ6 α β m p G := by
    rw [κ6, le_div_iff₀ (by linarith)]
    calc _ ≤ Real.exp (-(cPh α β / 2 ^ G)) * Real.exp (cPh α β / 2 ^ G) :=
          mul_le_mul_of_nonneg_left (h3.trans (Real.exp_le_exp.2 h4)) (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  refine ⟨by unfold κ6; positivity, by unfold κ6; exact (div_le_one (by linarith)).2 h2, ?_⟩
  linarith [Real.add_one_le_exp (-(cPh α β / 2 ^ G))]

end Coins

/-! ### The entries of the block of one step -/

section Entry

variable {α β : ℝ} {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]
  {A : unitaryGroup (Fin 2) ℂ} {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2}
  {aL : Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TM ιE → ℝ} {aR : Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TM ιE → ℝ}
  {wL : Fin 2 × Fin 2 × (Fin (m + 2) × Fin 2 × Fin (2 ^ C)) → TL C₀ C → ℝ}
  {wR : Fin 2 × Fin 2 × Fin 2 × (Fin (m + 1) × Fin (2 ^ C)) → TL C₀ C → ℝ}
  {sq : KQ → Fin 2} {oL oR : KQ → Option (Fin (m + 1))}

/-- **The entries of the block of one step**: the wave with the phases of the groups and of the coins, the rest part
and the part of the ends -/
lemma block6_entry (U : LL m W C₀ C ιE KQ A aL wL fun y => ∑ q, (FsL oL q y : ℕ))
    (R : RL m W C₀ C ιE KQ A aR wR fun y => ∑ t, (FsR sq oR t y : ℕ)) (hA : IsHad A) (hζ : Small W ζ)
    (haL0 : ∀ κ, aL κ none = 0) (hw0 : ∀ κ, κ.2.1 = 0 → wL κ = 0)
    (hwJ : ∀ κ d, (∀ g, validL g → keyLg g = κ.2.2 → dLg g ≠ d) → wL κ d = 0) (hwR0 : ∀ κ, κ.2.1 = 0 → wR κ = 0)
    (haL1 : ∀ κ, κ.1 = 1 → aL κ = 0) (hwL1 : ∀ κ, κ.1 = 1 → wL κ = 0) (haR1 : ∀ κ, κ.1 = 1 → aR κ = 0)
    (hwR1 : ∀ κ, κ.1 = 1 → wR κ = 0) {P γ : ℝ} {θ : KQ → ℝ} (hθ : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1)
    (hq : ∀ t, chances6 (m := m) (W := W) P γ θ t ∈ Set.Icc (0 : ℝ) 1) {Q : Matrix (Bits (Reg m W C₀ C ιE KQ)) (Bits (Reg m W C₀ C ιE KQ)) ℂ}
    (hQ : ∀ x y, (Q * pad ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Ext m C₀ C ιE) (Coins m W ∅ ⊕ KQ)) x y =
      if x ∘ Sum.inl = y then ((√(weight (chances6 P γ θ) (x ∘ Sum.inr)) : ℝ) : ℂ) else 0)
    {Φ : Bits (Fin (m + 1)) → Bits (Fin (m + 1)) → ℝ} {c : ℝ}
    (hmain : ∀ k j, (mainX aL aR k j 0 : ℂ) - Complex.I * (mainX aL aR k j 1 : ℂ) = Complex.exp ((Φ k j : ℝ) * Complex.I) / (c : ℂ))
    {Rw : Bits (Fin (m + 1)) → Bits (Fin (m + 1)) → ℝ} {c' : ℝ} (hrest : ∀ k j, restPart A aL aR wL wR k j = ((c' * Rw k j : ℝ) : ℂ))
    (k j : Bits (Fin (m + 1))) :
    block (loE m W C₀ C ιE KQ) (loE m W C₀ C ιE KQ) (Qᴴ * ((U.circᴴ * (midR A ζ δ * R.circ)) * Q)) k j =
      (1 - P) * ((((1 / ∏ q, (Real.cos (θ q) + Real.sin (θ q))) / c : ℝ) : ℂ) *
        (((wave k j * Complex.exp ((Φ k j + ∑ q, θ q * zq sq oL oR k j q : ℝ) * Complex.I)).re : ℝ) : ℂ) + ((c' * Rw k j : ℝ) : ℂ)) +
      P * endsPart W ζ δ γ k j := by
  have h : (((Complex.exp ((Φ k j : ℝ) * Complex.I) / (c : ℂ) * wave k j *
      ((((1 / ∏ q, (Real.cos (θ q) + Real.sin (θ q))) : ℝ) : ℂ) * Complex.exp ((∑ q, θ q * zq sq oL oR k j q : ℝ) * Complex.I))).re : ℝ) : ℂ) =
      (((1 / ∏ q, (Real.cos (θ q) + Real.sin (θ q))) / c : ℝ) : ℂ) *
        (((wave k j * Complex.exp ((Φ k j + ∑ q, θ q * zq sq oL oR k j q : ℝ) * Complex.I)).re : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.re_ofReal_mul, Complex.ofReal_add, add_mul, Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [block_whole (fun t => hq t) hQ (only_whole U R) k j, entry_avg U R hA hζ haL0 hw0 hwJ hwR0 haL1 hwL1 haR1 hwR1 P γ hθ k j,
    hmain, hrest, h]

end Entry

/-! ### The error of one step -/

section Error

variable {α β : ℝ} {m p : ℕ}

/-- The phase of the top digits plus the phases of the coins that we keep -/
def phase6 (α β : ℝ) (m p G : ℕ) (k j : Bits (Fin (m + 1))) : ℝ :=
  a α β (2 ^ (m + 1)) (label (hiPart (lowL m G) k)) * b α β (2 ^ (m + 1)) (label (hiPart (lowL m G) j)) +
    ∑ q ∈ withCoin (m + 1) p, θraw α β (m + 1) (lowL m G) q * (sg (digo k q.2.1) * sg (digo j q.2.2))

/-- The rest at the smallest labels of the classes in the window -/
def restW (α β : ℝ) (m Cw C : ℕ) (k j : Bits (Fin (m + 1))) : ℝ :=
  if Win (m + 1) Cw (label k).size (label (unf j)).size then
    R α β (2 ^ (m + 1)) (cK C (finFunctionFinEquiv k)) (lab (2 ^ (m + 1)) (j (Fin.last m)) (cI C ⟨label (unf j), label_unf_lt j⟩))
  else 0

/-- **The error of one step** from the formula for the entries of its block -/
lemma step6_error (hα : -1 < α) (hβ : -1 < β) (hp : 1 ≤ p) {Cn Cw C G : ℕ} {γ γ' CR Crest s P₀ cE c : ℝ}
    (hγ' : 0 < γ') (hγγ' : γ' ≤ γ) (hCn : 2 ≤ γ' * (Cn - 1)) (hCw : Cw + 2 ≤ Cn) (hCR : 0 ≤ CR) (hs : 0 ≤ s) (hP₀ : 0 ≤ P₀) (hCrest : 0 ≤ Crest)
    (hrest : ∀ W : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ,
      ‖reMat (of fun k j => W k j * Complex.exp ((phase6 α β m p G k j : ℝ) * Complex.I)) -
        reMat (of fun k j => W k j * Complex.exp ((a α β (2 ^ (m + 1)) (label k) * b α β (2 ^ (m + 1)) (label j) : ℝ) * Complex.I))‖ ≤
        Crest * ‖W‖ / 2 ^ p)
    {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ}
    (hR : ∀ x, √(2 ^ (m + 1)) * |Idx.entryR α β (wireIdx m p hp) x| ≤
      CR * ((2 : ℝ) ^ (-(((wireIdx m p hp).gap x : ℝ) / 2)) * (2 : ℝ) ^ (-(γ * |((wireIdx m p hp).gap x : ℝ)|))))
    (hζ : ∀ x, (wireIdx m p hp).near Cn x → |(ζ x + 1) / 2 ^ (3 * p) - Idx.value6 α β cE C Cw γ' (wireIdx m p hp) x| ≤ 2 / 2 ^ p)
    (hc : (1 - P₀) * c = s) (hcE : P₀ * cE = s) {B : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ}
    (hB : ∀ k j, B k j = (1 - P₀) * (((c : ℝ) : ℂ) * (((wave k j * Complex.exp ((phase6 α β m p G k j : ℝ) * Complex.I)).re : ℝ) : ℂ) +
      ((c * restW α β m Cw C k j : ℝ) : ℂ)) + P₀ * endsPart (3 * p) ζ ((wireIdx m p hp).nearDigit Cn) γ' k j) :
    ‖B - (s : ℂ) • onLabels (V α β (2 ^ (m + 1)))‖ ≤
      s * (Crest * 2 / 2 ^ p) + P₀ * (2 * ((2 + |cE| * CR) / 2 ^ p) * ∑' q : ℤ, ((2 : ℝ) ^ (-(γ' / 2))) ^ q.natAbs) := by
  set W : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ := of fun k j => wave k j
  set D : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ := of fun k j => ((let ι := wireIdx m p hp; let x := Sum.elim (snoc k) (una j);
      ((ι.nearDigit Cn x).val : ℝ) * ((ζ x + 1) / 2 ^ (3 * p)) * (wq γ' (ι.gap x) * (1 / √2 * (1 / √2) ^ (ι.k x).size *
        (1 / √2) ^ (ι.i x).size)) - cE * Idx.entryE α β C Cw ι x : ℝ) : ℂ)
  have h1 : B - (s : ℂ) • onLabels (V α β (2 ^ (m + 1))) =
      (s : ℂ) • (reMat (of fun k j => W k j * Complex.exp ((phase6 α β m p G k j : ℝ) * Complex.I)) -
        reMat (of fun k j => W k j * Complex.exp ((a α β (2 ^ (m + 1)) (label k) * b α β (2 ^ (m + 1)) (label j) : ℝ) * Complex.I))) +
      (P₀ : ℂ) • D := by
    refine Matrix.ext fun k j => ?_
    have hV : onLabels (V α β (2 ^ (m + 1))) k j = ((L α β (2 ^ (m + 1)) (finFunctionFinEquiv k) (finFunctionFinEquiv j) : ℝ) : ℂ) +
        onLabels (R α β (2 ^ (m + 1))) k j := by
      simp only [onLabels, Matrix.map_apply, submatrix_apply, R, Matrix.sub_apply]
      push_cast; ring
    have hE : Idx.entryR α β (wireIdx m p hp) (Sum.elim (snoc k) (una j)) =
        Idx.entryE α β C Cw (wireIdx m p hp) (Sum.elim (snoc k) (una j)) + restW α β m Cw C k j := by
      unfold Idx.entryE Idx.winD
      rw [entryR_mask_wire hα hβ hp C k j, restW]
      simp only [wireIdx_k, wireIdx_i, show (wireIdx m p hp).m = m from rfl]
      split_ifs <;> simp
    have hc' := congrArg ((↑) : ℝ → ℂ) hc
    have hcE' := congrArg ((↑) : ℝ → ℂ) hcE
    push_cast at hc' hcE'
    rw [Matrix.sub_apply, hB k j, Matrix.smul_apply, hV, onLabels_R hα hβ hp k j, ← re_wave k j, hE]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, D, W, reMat, Matrix.map_apply, of_apply, endsPart,
      Idx.gap, wireIdx_k, wireIdx_i, show (wireIdx m p hp).m = m from rfl]
    push_cast
    linear_combination ((((wave k j * Complex.exp ((phase6 α β m p G k j : ℝ) * Complex.I)).re : ℝ) : ℂ) +
      (restW α β m Cw C k j : ℂ)) * hc' + (Idx.entryE α β C Cw (wireIdx m p hp) (Sum.elim (snoc k) (una j)) : ℂ) * hcE'
  rw [h1]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hs, Real.norm_of_nonneg hP₀]
  refine add_le_add (mul_le_mul_of_nonneg_left ((hrest W).trans ?_) hs)
    (mul_le_mul_of_nonneg_left (norm_endsE_le hγ' hγγ' hCn hCw hCR hp hR hζ) hP₀)
  gcongr
  exact norm_wave_le

end Error

/-! ### One step -/

section Step

variable {α β : ℝ}

lemma chances6_mem {m W : ℕ} {KQ : Type} {P γ : ℝ} {θ : KQ → ℝ} (hγ : 0 < γ) (hP : P ∈ Set.Icc (0 : ℝ) 1)
    (hθ : ∀ q, 0 ≤ θ q ∧ θ q ≤ 1) (t : Coins m W ∅ ⊕ KQ) : chances6 P γ θ t ∈ Set.Icc (0 : ℝ) 1 := by
  rcases t with t | q
  · rcases t with t | t | t | t
    · exact hP
    · norm_num [chances6, chances]
    · rcases t with t | t
      · exact ⟨by change (0 : ℝ) ≤ 2 ^ (-γ); positivity, Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith)⟩
      · norm_num [chances6, chances, linkCoins]
    · norm_num [chances6, chances]
  · exact chance_mem (hθ q).1 (hθ q).2

/-- All vectors of the positions on the groups are in the budget. -/
lemma ssq_Y'_le {m G d : ℕ} {ι : Type} [Fintype ι] {Y : Fin (2 ^ (m + 1)) → Fin 2 → Fin d → ℝ}
    {Q : Fin 2 → Fin (2 ^ (m + 1) / 2) → Fin (2 ^ (m + 1)) → ℝ} {Λa τ : ℝ} {Y' : Bits (Fin (m + 1 - lowL m G)) → Fin 2 → ι → ℝ}
    (hQ : ∀ σ i k, 0 ≤ Q σ i k) (hB : ∀ σ e i, ssq (Y (lab (2 ^ (m + 1)) e i)) + ∑ k, Q σ i k ≤ Λa) (hτ : 0 ≤ τ)
    (hY' : ∀ j, ssq (Y' (gK m G j)) ≤ (1 + τ) * ssq (Y j)) (γ : Bits (Fin (m + 1 - lowL m G))) : ssq (Y' γ) ≤ (1 + τ) * Λa := by
  obtain ⟨j, rfl⟩ := gK_surj (m := m) (G := G) γ
  have h1 := fin_lab (finFunctionFinEquiv.symm j)
  rw [Equiv.apply_symm_apply] at h1
  have h2 := hB 0 (finFunctionFinEquiv.symm j (Fin.last m)) ⟨label (unf (finFunctionFinEquiv.symm j)), label_unf_lt _⟩
  rw [← h1] at h2
  have h3 : 0 ≤ ∑ k, Q 0 ⟨label (unf (finFunctionFinEquiv.symm j)), label_unf_lt _⟩ k := sum_nonneg fun k _ => hQ _ _ k
  refine (hY' j).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith

set_option maxHeartbeats 400000 in
/-- **One step approximates a multiple of `V`** (Theorem 6). If `Λ_N ≤ Λ₀ < 1 / s` on a set of sizes, a block of a circuit with one
Fourier transform approximates `s V` for these sizes. -/
theorem exists_step6 (hα : -1 < α) (hβ : -1 < β) {s : ℝ} (hs : 0 < s) {Λ₀ : ℝ} (hΛ₀ : Λ₀ < 1 / s) {𝒩 : Set ℕ}
    (h𝒩 : ∀ N ∈ 𝒩, LambdaN α β N ≤ Λ₀) : ∃ K : ℕ, ∀ m p : ℕ, 1 ≤ m → 1 ≤ p → 2 ^ (m + 1) ∈ 𝒩 →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (e : Fin (m + 1) ↪ κ) (W : Matrix (Bits κ) (Bits κ) ℂ),
      Fintype.card κ ≤ K * (m + p ^ 2) ∧ Exact (m + 2) W 1 ((K * (m + p ^ 3) : ℕ) : ℝ) (K * (m + p ^ 2)) ∧
      ‖block e e W - (s : ℂ) • onLabels (V α β (2 ^ (m + 1)))‖ ≤ K / 2 ^ p := by
  -- the constants of the rest, of the phase and the Hadamard gate
  obtain ⟨γ, hγ, -, CR, hCR, hR⟩ := Idx.exists_entryR_bound hα hβ
  obtain ⟨γ', hγ'e⟩ : ∃ γ', γ' = γ / 2 := ⟨_, rfl⟩
  have hγ' : 0 < γ' := by rw [hγ'e]; positivity
  have hγγ' : γ' ≤ γ := by rw [hγ'e]; linarith
  obtain ⟨Crest, hCrest, hrest⟩ := norm_rest_le hα hβ
  obtain ⟨A, hA⟩ := exists_hadamard
  -- the margin of the budget and the chance of the branch of the ends
  set δ := 1 / s - Λ₀ with hδe
  have hδ : 0 < δ := sub_pos.2 hΛ₀
  set P₀ := min (1 / 2) (s * δ / 8)
  have hP₀ : 0 < P₀ := lt_min (by norm_num) (by positivity)
  have hP₀1 : P₀ ≤ 1 / 2 := min_le_left _ _
  have hP₀2 : P₀ ≤ s * δ / 8 := min_le_right _ _
  set cE := s / P₀
  have hcE : P₀ * cE = s := mul_div_cancel₀ s hP₀.ne'
  -- the window
  have hr : (2 : ℝ) ^ (-γ') < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set c₁ := √2 / ((1 - (2 : ℝ) ^ (-γ')) ^ 2 / 2)
  have hc₁ : 0 < c₁ := by
    have : (0 : ℝ) < 1 - 2 ^ (-γ') := by linarith
    positivity
  obtain ⟨Cw, hCw⟩ : ∃ Cw : ℕ, |cE| * CR * c₁ * 2 ^ (-((γ - γ') * (Cw + 1))) ≤ 1 / 2 := by
    have hy : (2 : ℝ) ^ (-(γ - γ')) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * (|cE| * CR * c₁ + 1))) hy
    refine ⟨n, ?_⟩
    have h1 : (2 : ℝ) ^ (-((γ - γ') * (n + 1))) ≤ ((2 : ℝ) ^ (-(γ - γ'))) ^ n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have h2 : 0 ≤ |cE| * CR * c₁ := by positivity
    calc _ ≤ |cE| * CR * c₁ * (1 / (2 * (|cE| * CR * c₁ + 1))) := by gcongr; exact h1.trans hn.le
      _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  set Cn := Cw + 2 + ⌈2 / γ'⌉₊
  have hCn : 2 ≤ γ' * (Cn - 1) := by
    have h1 := mul_le_mul_of_nonneg_left (Nat.le_ceil (2 / γ')) hγ'.le
    have h2 : γ' * (2 / γ') = 2 := mul_div_cancel₀ 2 hγ'.ne'
    have h3 : 0 ≤ γ' * ((Cw : ℝ) + 1) := by positivity
    simp only [Cn]
    push_cast
    linarith
  have hCwn : Cw + 2 ≤ Cn := by omega
  set η := 1 / (4 * (|cE| * c₁ * 2 ^ ((1 / 2 + γ') * Cw) + 1))
  have hη : 0 < η := by positivity
  have hη' : |cE| * (2 * η) * (c₁ * 2 ^ ((1 / 2 + γ') * Cw)) ≤ 1 / 2 := by
    have h1 : 0 ≤ |cE| * c₁ * 2 ^ ((1 / 2 + γ') * (Cw : ℝ)) := by positivity
    calc _ = (|cE| * c₁ * 2 ^ ((1 / 2 + γ') * Cw)) / (2 * (|cE| * c₁ * 2 ^ ((1 / 2 + γ') * Cw) + 1)) := by
          simp only [η]; field_simp; ring
      _ ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨C₁, hC₁, hE⟩ := Idx.entryE_win hα hβ Cw hη
  set ε' := δ / (8 * (2 * 2 ^ Cw + 2 * Cw + 1))
  have hε' : 0 < ε' := by positivity
  have hε'K : ε' * (2 * 2 ^ Cw + 2 * Cw + 1) = δ / 8 := by simp only [ε']; field_simp
  obtain ⟨C₂, hC₂, hcw⟩ := class_weights hα hβ Cw hε'
  -- the number of top digits
  obtain ⟨G, hG1, hG2, hG3⟩ : ∃ G : ℕ, cPh α β ≤ 2 ^ G ∧ cPh α β / (2 ^ G * s) ≤ δ / 8 ∧
      2 * cPh α β / √(2 ^ G) * (|Λ₀| + δ) ≤ δ / 8 := by
    have hc := cPh_pos (α := α) (β := β)
    have h0 : (0 : ℝ) ≤ 8 * cPh α β / (s * δ) := by positivity
    have h0' : (0 : ℝ) ≤ 16 * cPh α β * (|Λ₀| + δ) / δ := by positivity
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (cPh α β + 8 * cPh α β / (s * δ) + 16 * cPh α β * (|Λ₀| + δ) / δ + 1) one_lt_two
    have h1 : (1 : ℝ) ≤ 2 ^ n := by linarith
    have h2 : (2 : ℝ) ^ n ≤ 2 ^ (2 * n) := pow_le_pow_right₀ one_le_two (by omega)
    have h3 : √((2 : ℝ) ^ (2 * n)) = 2 ^ n := by rw [pow_mul', Real.sqrt_sq (by positivity)]
    refine ⟨2 * n, by linarith, ?_, ?_⟩
    · have h4 : 8 * cPh α β / (s * δ) * (s * δ) = 8 * cPh α β := div_mul_cancel₀ _ (by positivity)
      have h5 : 8 * cPh α β / (s * δ) * (s * δ) ≤ 2 ^ (2 * n) * (s * δ) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      rw [div_le_iff₀ (by positivity)]
      linarith
    · have h4 : 16 * cPh α β * (|Λ₀| + δ) / δ * δ = 16 * cPh α β * (|Λ₀| + δ) := div_mul_cancel₀ _ hδ.ne'
      have h5 : 16 * cPh α β * (|Λ₀| + δ) / δ * δ ≤ 2 ^ n * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      rw [h3, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
  set C := max (max C₁ C₂) G
  have hC₁C : C₁ ≤ C := le_max_of_le_left (le_max_left _ _)
  have hC₂C : C₂ ≤ C := le_max_of_le_left (le_max_right _ _)
  have hGC : G ≤ C := le_max_right _ _
  have hC : 1 ≤ C := hC₁.trans hC₁C
  -- the digits of the branch of the ends
  obtain ⟨Cd, hd⟩ := Idx.exists_digits_of (S := Idx.setting6 Cn C Cw) (fun ι => rfl) (Idx.good_value6 (C₀ := Cn) hα hβ hC hγ' cE)
  set K' := 4 * (Cn + Cd + 1)
  -- the constant of the error, and the bounds of the sizes of the registers
  set Tq := ∑' q : ℤ, ((2 : ℝ) ^ (-(γ' / 2))) ^ q.natAbs
  have hT : 0 ≤ Tq := tsum_nonneg fun q => by positivity
  set Berr := s * (Crest * 2) + P₀ * (2 * (2 + |cE| * CR) * Tq) with hBerr
  set cI := 4 * 2 ^ G * (2 ^ G + 1)
  set q₀ := (cI + 1) ^ 2 * (C + 1) * (2 ^ C + 1) ^ 2 * (Cw + 1) ^ 2
  set X₀ := 2 ^ C * ((2 * Cw + 1) * (2 * 2 ^ C))
  refine ⟨10 ^ 9 * (q₀ + cI + K' + X₀ + 1) + ⌈Berr⌉₊, fun m p hm hp hN => ?_⟩
  -- an admissible normalization near the smallest one, and the encoding on the groups of phases
  obtain ⟨Λa, hΛa, d, X, Y, P, Qa, hXY, hPQ, hBX, hBY⟩ := exists_admissible_lt (α := α) (β := β) (2 ^ (m + 1))
    (by positivity : (0 : ℝ) < δ / 8)
  have hΛa' : Λa < Λ₀ + δ / 8 := hΛa.trans_le (by linarith [h𝒩 _ hN])
  obtain ⟨ι, _, X', Y', hι, hEnc, hX', hY'⟩ := exists_enc6 hα hβ m G hXY
  let _ : DecidableEq ι := Classical.decEq ι
  set τ := 2 * cPh α β / √(2 ^ G) with hτe
  have hτ : 0 ≤ τ := by have := cPh_pos (α := α) (β := β); positivity
  -- the factor of the coins and the normalization
  obtain ⟨hκ0, hκ1, hκ2⟩ := κ6_mem hα hβ (m := m) (p := p) hG1
  set κc := κ6 α β m p G with hκce
  set Λ := (1 - P₀) * κc / s with hΛe
  have hΛ : 0 < Λ := div_pos (mul_pos (by linarith) hκ0) hs
  have hsΛ : (1 - P₀) * (κc / Λ) = s := by
    have : 1 - P₀ ≠ 0 := by linarith
    rw [hΛe]; field_simp
  -- the budget
  have hΛge : Λ₀ + 3 * δ / 4 ≤ Λ := by
    have h1 : (1 - P₀) * (1 - cPh α β / 2 ^ G) ≤ (1 - P₀) * κc := mul_le_mul_of_nonneg_left hκ2 (by linarith)
    have h2 : 0 ≤ P₀ * (cPh α β / 2 ^ G) := by have := cPh_pos (α := α) (β := β); positivity
    have h3 : P₀ / s ≤ δ / 8 := by rw [div_le_iff₀ hs]; linarith
    have h4 : cPh α β / 2 ^ G / s ≤ δ / 8 := by rw [div_div]; exact hG2
    have h5 : 1 / s = Λ₀ + δ := by rw [hδe]; ring
    calc Λ₀ + 3 * δ / 4 ≤ 1 / s - P₀ / s - cPh α β / 2 ^ G / s := by linarith
      _ = (1 - P₀ - cPh α β / 2 ^ G) / s := by ring
      _ ≤ (1 - P₀) * κc / s := by gcongr; linarith
  have hτΛ : τ * Λa ≤ δ / 8 :=
    (mul_le_mul_of_nonneg_left (show Λa ≤ |Λ₀| + δ by linarith [le_abs_self Λ₀]) hτ).trans hG3
  have hbud : (1 + τ) * Λa + ε' * (2 * 2 ^ Cw + 2 * Cw + 1) < Λ := by linarith
  have hε'2 : 0 ≤ ε' * (2 * Cw + 1) := by positivity
  have hε'3 : 0 ≤ ε' * 2 ^ Cw := by positivity
  have hbL : (1 + τ) * Λa + 2 * ε' * 2 ^ Cw ≤ Λ := by
    have : ε' * (2 * 2 ^ Cw + 2 * Cw + 1) = 2 * ε' * 2 ^ Cw + ε' * (2 * Cw + 1) := by ring
    linarith
  have hbR : (1 + τ) * Λa + ε' * (2 * Cw + 1) ≤ Λ := by
    have : ε' * (2 * 2 ^ Cw + 2 * Cw + 1) = 2 * (ε' * 2 ^ Cw) + ε' * (2 * Cw + 1) := by ring
    linarith
  -- the weights of the classes and the bounds of the vectors
  obtain ⟨hfLR, hfL, hfR⟩ := hcw C hC₂C (m + 1) (by omega) P Qa hPQ
  have hXl (γ) : ssq (X' γ) ≤ (1 + τ) * Λa := ssq_X'_le (fun k σ i => (hPQ k σ i).1) hBX hτ hX' γ
  have hYl (γ) : ssq (Y' γ) ≤ (1 + τ) * Λa := ssq_Y'_le (fun σ i k => (hPQ k σ i).2.1) hBY hτ hY' γ
  have hXL (γ) : ssq (X' γ) < Λ := (hXl γ).trans_lt (by linarith)
  have hYL (γ) : ssq (Y' γ) < Λ := (hYl γ).trans_lt (by linarith)
  -- the layers of the two sides
  have hκsq : κc ^ 2 ≤ 1 := pow_le_one₀ hκ0.le hκ1
  have haL := sum_aL6 (C := C) (G := G) hΛ fun γ => (hXL γ).le
  have hwL := sum_wL6_le (α := α) (β := β) (C₀ := Cw) (κc := κc) hκsq hε'.le hGC (fun k σ i => (hPQ k σ i).1) hBX hτ hX' hfL hbL
  have hcL := comp_FsL (m := m) (W := 3 * p) (C₀ := Cw) (C := C) (ιE := ι) (KQ := KQ6 m p) (oL := oL6)
  obtain ⟨U, hU⟩ := exists_LL hA haL hwL (FsL oL6) hcL
  have haR := sum_aR6_le (C := C) (G := G) hΛ fun γ => (hYL γ).le
  have hwR := sum_wR6_le (C₀ := Cw) (by omega) (fun σ i k => (hPQ k σ i).2.1) hBY hτ hY' hfR hbR
  have hcR := comp_FsR (m := m) (W := 3 * p) (C₀ := Cw) (C := C) (ιE := ι) (KQ := KQ6 m p) (sq := sq6 α β G) (oR := oR6)
  obtain ⟨Rl, hRl⟩ := exists_RL hA haR hwR (FsR (sq6 α β G) oR6) hcR
  -- the digits of the branch of the ends and the middle part
  have hval : ∀ x ∈ {x | (wireIdx m p hp).near Cn x}, |Idx.value6 α β cE C Cw γ' (wireIdx m p hp) x| ≤ 1 / 2 := fun x _ =>
    Idx.abs_value6_le hγ' hγγ' (wireIdx m p hp) x (hR _ hm x) (hE C hC₁C _ x) hη' hCw
  obtain ⟨ζ, Gs, hζ1, hζ2, hζ3, hζ4⟩ : ∃ (ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ) (Gs : Set (Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2)),
      Small (3 * p) ζ ∧ Has Gs ζ ∧ Reach (Cd * p ^ 2) {f | f ∈ Idx.list6 Cn C Cw Cd (wireIdx m p hp)} (Cd * p ^ 3) (Cd * p ^ 2) Gs ∧
        ∀ x, (wireIdx m p hp).near Cn x → |(ζ x + 1) / 2 ^ (3 * p) - Idx.value6 α β cE C Cw γ' (wireIdx m p hp) x| ≤ 2 / 2 ^ p :=
    hd (wireIdx m p hp) hval
  have hlen : (Idx.list6 Cn C Cw Cd (wireIdx m p hp)).length ≤ 30 * K' * (m + 1 + p) := by
    have h3 : (Idx.list Cn (wireIdx m p hp) Cd).length = 5 + 7 * ((Cd + 1) * p) := Idx.length_list Cn _ Cd
    have h4 : (Idx.maskList Cn C Cd (wireIdx m p hp)).length = 5 + 7 * ((Cd + 1) * p) :=
      Idx.length_list Cn (Idx.mask C (wireIdx m p hp)) Cd
    simp only [Idx.list6, List.length_append, List.length_singleton, h3, h4]
    have h1 : (Cd + 1) * p ≤ (Cn + Cd + 1) * (m + 1 + p) := Nat.mul_le_mul (by omega) (by omega)
    have h2 : 1 ≤ (Cn + Cd + 1) * (m + 1 + p) := Nat.one_le_iff_ne_zero.2 (by positivity)
    have e : 30 * K' * (m + 1 + p) = 120 * ((Cn + Cd + 1) * (m + 1 + p)) := by simp only [K']; ring
    omega
  have hcL6 : 100 * (Cn + Cd + 1) * (m + 1 + p) ≤ 30 * K' * (m + 1 + p) := Nat.mul_le_mul_right _ (by omega)
  have hmem : (wireIdx m p hp).nearDigit Cn ∈ Idx.list6 Cn C Cw Cd (wireIdx m p hp) :=
    List.mem_append.2 (.inl (List.mem_append.2 (.inl (List.mem_append.2 (.inl (by
      simp only [List.mem_cons]; exact .inr (.inr (.inr (.inr (.inl rfl))))))))))
  have hM0 := exact_step_of Cd (comp_list6 Cn C Cw Cd hp) hcL6 hlen (by omega) hp hmem hζ2 hζ3 (S := ∅) (by simp) A
    (fun _ => 0) (fun _ => 0) (fun _ _ => 0) 0
  have hM := exact_midR (C₀ := Cw) (C := C) (ιE := ι) (KQ := KQ6 m p) hM0
  -- the preparation of the coins
  have hq := chances6_mem (m := m) (W := 3 * p) hγ' ⟨hP₀.le, by linarith⟩ (θ6_mem hα hβ hG1 (m := m) (p := p))
  obtain ⟨Qp, hQp1, hQp2⟩ := exists_prep (ι := (Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Ext m Cw C ι) (m := m + 2) hq
  have hW := exact_whole hU hRl hM hQp1
  -- the sizes of the registers
  have hι' : Fintype.card ι ≤ cI := hι
  have hp2 : p ≤ p ^ 2 := Nat.le_self_pow (by norm_num) p
  have hp3 : p ^ 2 ≤ p ^ 3 := Nat.pow_le_pow_right hp (by omega)
  have hk : Fintype.card (KQ6 m p) ≤ 18 * p ^ 2 := by
    rw [show Fintype.card (KQ6 m p) = (withCoin (m + 1) p).card from Fintype.card_coe _]
    calc _ ≤ 2 * (p + 2) ^ 2 := card_withCoin p
      _ ≤ 2 * (3 * p) ^ 2 := by gcongr; omega
      _ = 18 * p ^ 2 := by ring
  have hQR : QR Cw C ι ≤ q₀ := by
    show _ ≤ (cI + 1) ^ 2 * (C + 1) * (2 ^ C + 1) ^ 2 * (Cw + 1) ^ 2
    unfold QR; gcongr
  have hm2 : m + 1 ≤ 2 * (m + p ^ 2) := by omega
  have hQ2 : (m + 1) * QR Cw C ι ≤ 2 * ((m + p ^ 2) * q₀) := by
    calc _ ≤ (2 * (m + p ^ 2)) * q₀ := Nat.mul_le_mul hm2 hQR
      _ = _ := by ring
  have hQ3 : (m + 1) * QR Cw C ι ≤ 2 * ((m + p ^ 3) * q₀) := hQ2.trans (by gcongr)
  have hI2 : Fintype.card ι ≤ cI * (m + p ^ 2) := hι'.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hI3 : Fintype.card ι ≤ cI * (m + p ^ 3) := hι'.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hk' : (withCoin (m + 1) p).card ≤ 18 * p ^ 2 := (Fintype.card_coe _).symm.trans_le hk
  refine ⟨Reg m (3 * p) Cw C ι (KQ6 m p), inferInstance, inferInstance, loE m (3 * p) Cw C ι (KQ6 m p), _, ?_, hW.mono ?_ ?_, ?_⟩
  · simp only [Reg, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_unit,
      Fintype.card_coe, Finset.card_empty]
    have hY : (2 * Cw + 1) * 2 ^ C ≤ X₀ := by
      have := Nat.one_le_two_pow (n := C)
      calc (2 * Cw + 1) * 2 ^ C = 2 ^ C * ((2 * Cw + 1) * 1) := by ring
        _ ≤ 2 ^ C * ((2 * Cw + 1) * (2 * 2 ^ C)) := by gcongr; omega
    have h1 : (m + 1) * X₀ ≤ 2 * ((m + p ^ 2) * X₀) := by
      calc _ ≤ (2 * (m + p ^ 2)) * X₀ := Nat.mul_le_mul_right _ hm2
        _ = _ := by ring
    have h3 : X₀ ≤ (m + p ^ 2) * X₀ := Nat.le_mul_of_pos_left _ (by positivity)
    rw [show 2 ^ C * ((2 * Cw + 1) * (2 * 2 ^ C)) = X₀ from rfl]
    calc _ ≤ 37 * (m + p ^ 2) + 2 * (cI * (m + p ^ 2)) + 6 * ((m + p ^ 2) * X₀) := by omega
      _ = (37 + 2 * cI + 6 * X₀) * (m + p ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_sum, Fintype.card_unit,
      Fintype.card_coe, Finset.card_empty]
    have h5 : (300 : ℝ) * (m + 1) = ((300 * (m + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [h5]
    norm_cast
    have h6 : 200000 * K' * (m + p ^ 3) = 200000 * (K' * (m + p ^ 3)) := by ring
    calc _ ≤ 10 ^ 9 * ((m + p ^ 3) * q₀) + 10 ^ 9 * (cI * (m + p ^ 3)) + 10 ^ 9 * (K' * (m + p ^ 3)) + 10 ^ 9 * (m + p ^ 3) := by
          omega
      _ = 10 ^ 9 * (q₀ + cI + K' + 1) * (m + p ^ 3) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · unfold WRb
    simp only [Fintype.card_prod, Fintype.card_fin]
    have h6 : 30000 * K' * (m + p ^ 2) = 30000 * (K' * (m + p ^ 2)) := by ring
    calc _ ≤ 10 ^ 9 * ((m + p ^ 2) * q₀) + 10 ^ 9 * (cI * (m + p ^ 2)) + 10 ^ 9 * (K' * (m + p ^ 2)) + 10 ^ 9 * (m + p ^ 2) := by
          omega
      _ = 10 ^ 9 * (q₀ + cI + K' + 1) * (m + p ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · -- the error
    have hmain := mainX_eq (C := C) hΛ hGC hEnc
    have hrest6 := restPart_eq (α := α) (β := β) (C₀ := Cw) (κc := κc) (ε := ε') (Q := Qa) hA hC hΛ hXL
      (fun b => max_lt (hYL _) (hYL _)) hfLR
    have hB : ∀ k j, block (loE m (3 * p) Cw C ι (KQ6 m p)) (loE m (3 * p) Cw C ι (KQ6 m p))
        (Qpᴴ * ((U.circᴴ * (midR (W := 3 * p) (C₀ := Cw) (C := C) (ιE := ι) (KQ := KQ6 m p) A ζ ((wireIdx m p hp).nearDigit Cn) *
          Rl.circ)) * Qp)) k j =
        (1 - P₀) * (((κc / Λ : ℝ) : ℂ) * (((wave k j * Complex.exp ((phase6 α β m p G k j : ℝ) * Complex.I)).re : ℝ) : ℂ) +
          ((κc / Λ * restW α β m Cw C k j : ℝ) : ℂ)) + P₀ * endsPart (3 * p) ζ ((wireIdx m p hp).nearDigit Cn) γ' k j := fun k j => by
      rw [block6_entry (δ := (wireIdx m p hp).nearDigit Cn) U Rl hA hζ1 aL6_none wL6_zero wL6_J wR6_zero aL6_one wL6_one aR6_one wR6_one (θ6_mem hα hβ hG1) hq hQp2
        hmain hrest6 k j, sum_θ6_zq]
      rfl
    refine (step6_error hα hβ hp hγ' hγγ' hCn hCwn hCR.le hs.le hP₀.le hCrest (fun W => hrest (m + 1) (lowL m G) p W)
      (fun x => hR _ hm x) hζ4 hsΛ hcE hB).trans ?_
    have h1 : s * (Crest * 2 / 2 ^ p) + P₀ * (2 * ((2 + |cE| * CR) / 2 ^ p) * Tq) = Berr / 2 ^ p := by rw [hBerr]; ring
    rw [h1]
    gcongr
    have h2 := Nat.le_ceil Berr
    have h3 : (0 : ℝ) ≤ 10 ^ 9 * (q₀ + cI + K' + X₀ + 1) := by positivity
    push_cast
    linarith

end Step

end T6

end Jacobi
