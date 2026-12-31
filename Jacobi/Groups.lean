import Mathlib

open Finset

noncomputable section

namespace Jacobi

/-! ### Phase encodings (eq:phaseenc) and how we simplify them -/

variable {I J ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `X, Y` encode the phase `φ`: the sums of products for `s = 0` and `s = 1` are `cos φ` and `-sin φ` (eq:phaseenc). -/
def Enc (X : I → Fin 2 → ι → ℝ) (Y : J → Fin 2 → ι → ℝ) (φ : I → J → ℝ) : Prop :=
  ∀ k j, ∑ c, X k 0 c * Y j 0 c = Real.cos (φ k j) ∧ ∑ c, X k 1 c * Y j 1 c = -Real.sin (φ k j)

/-- The squared norm of a vector of an encoding -/
def ssq (x : Fin 2 → ι → ℝ) : ℝ := ∑ s, ∑ c, x s c ^ 2

lemma ssq_nonneg (x : Fin 2 → ι → ℝ) : 0 ≤ ssq x := by unfold ssq; positivity

/-! #### The sum of two phases (eq:addphase) -/

/-- The vectors `X` of eq:addphase -/
def addX (X₁ : I → Fin 2 → ι → ℝ) (X₂ : I → Fin 2 → κ → ℝ) (k : I) (s : Fin 2) (c : Fin 2 × ι × κ) : ℝ :=
  X₁ k c.1 c.2.1 * X₂ k (s + c.1) c.2.2

/-- The vectors `Y` of eq:addphase -/
def addY (Y₁ : J → Fin 2 → ι → ℝ) (Y₂ : J → Fin 2 → κ → ℝ) (j : J) (s : Fin 2) (c : Fin 2 × ι × κ) : ℝ :=
  (if c.1 = 1 ∧ s + c.1 = 1 then -1 else 1) * Y₁ j c.1 c.2.1 * Y₂ j (s + c.1) c.2.2

lemma sum_triple (f : Fin 2 × ι × κ → ℝ) : ∑ c, f c = ∑ s, ∑ a, ∑ b, f (s, a, b) := by
  rw [Fintype.sum_prod_type]; exact Finset.sum_congr rfl fun s _ => Fintype.sum_prod_type _

lemma Enc.add {X₁ : I → Fin 2 → ι → ℝ} {Y₁ : J → Fin 2 → ι → ℝ} {X₂ : I → Fin 2 → κ → ℝ} {Y₂ : J → Fin 2 → κ → ℝ}
    {φ₁ φ₂ : I → J → ℝ} (h₁ : Enc X₁ Y₁ φ₁) (h₂ : Enc X₂ Y₂ φ₂) : Enc (addX X₁ X₂) (addY Y₁ Y₂) (φ₁ + φ₂) := by
  intro k j
  have e (s : Fin 2) : ∑ c, addX X₁ X₂ k s c * addY Y₁ Y₂ j s c = ∑ s₁ : Fin 2, (if s₁ = 1 ∧ s + s₁ = 1 then -1 else 1) *
      ((∑ a, X₁ k s₁ a * Y₁ j s₁ a) * ∑ b, X₂ k (s + s₁) b * Y₂ j (s + s₁) b) := by
    rw [sum_triple]
    refine Finset.sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [addX, addY]; ring
  obtain ⟨h1, h2⟩ := h₁ k j
  obtain ⟨h3, h4⟩ := h₂ k j
  have h5 : (1 : Fin 2) + 1 = 0 := rfl
  refine ⟨?_, ?_⟩
  · rw [e, Fin.sum_univ_two]
    simp [h1, h2, h3, h4, Real.cos_add]; ring
  · rw [e, Fin.sum_univ_two]
    simp [h1, h2, h3, h4, h5, Real.sin_add]

lemma ssq_addX (X₁ : I → Fin 2 → ι → ℝ) (X₂ : I → Fin 2 → κ → ℝ) (k : I) : ssq (addX X₁ X₂ k) = ssq (X₁ k) * ssq (X₂ k) := by
  have h (s₁ : Fin 2) : ∑ s : Fin 2, ∑ b, X₂ k (s + s₁) b ^ 2 = ∑ s : Fin 2, ∑ b, X₂ k s b ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun _ => rfl
  unfold ssq
  simp only [sum_triple, addX, mul_pow]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [← h s₁, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]

lemma ssq_addY (Y₁ : J → Fin 2 → ι → ℝ) (Y₂ : J → Fin 2 → κ → ℝ) (j : J) : ssq (addY Y₁ Y₂ j) = ssq (Y₁ j) * ssq (Y₂ j) := by
  have h (s₁ : Fin 2) : ∑ s : Fin 2, ∑ b, Y₂ j (s + s₁) b ^ 2 = ∑ s : Fin 2, ∑ b, Y₂ j s b ^ 2 :=
    Fintype.sum_equiv (Equiv.addRight s₁) _ _ fun _ => rfl
  have h1 (s s₁ : Fin 2) : (if s₁ = 1 ∧ s + s₁ = 1 then (-1 : ℝ) else 1) ^ 2 = 1 := by split_ifs <;> norm_num
  unfold ssq
  simp only [sum_triple, addY, mul_pow, h1, one_mul]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [← h s₁, Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]

/-! #### A small phase that depends on two groups -/

section Shift

variable {Γ : Type*} [Fintype Γ] [DecidableEq Γ] (t : ℝ)

/-- The vectors `x` for the shift: `x⁰ = (1, √t e_γ)` and `x¹ = √t e_γ` -/
def shX (γ : Γ) (s : Fin 2) : Option Γ → ℝ
  | none => if s = 0 then 1 else 0
  | some γ' => if γ' = γ then √t else 0

/-- The vectors `y` for the shift: `y⁰ = (1, (cos Δ - 1)/√t)` and `y¹ = -sin Δ/√t` -/
def shY (Δ : Γ → J → ℝ) (j : J) (s : Fin 2) : Option Γ → ℝ
  | none => if s = 0 then 1 else 0
  | some γ' => (if s = 0 then Real.cos (Δ γ' j) - 1 else -Real.sin (Δ γ' j)) / √t

variable {t}

lemma enc_sh (ht : 0 < t) (Δ : Γ → J → ℝ) : Enc (shX t) (shY t Δ) Δ := by
  have h : √t ≠ 0 := (Real.sqrt_pos.2 ht).ne'
  intro γ j
  simp only [Fintype.sum_option, shX, shY, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  refine ⟨?_, ?_⟩ <;> field_simp <;> simp

lemma ssq_shX (ht : 0 ≤ t) (γ : Γ) : ssq (shX t γ) = 1 + 2 * t := by
  simp only [ssq, Fin.sum_univ_two, Fintype.sum_option, shX, ite_pow, ite_true, Real.sq_sqrt ht]
  norm_num; ring

omit [DecidableEq Γ] in
lemma ssq_shY (ht : 0 < t) (Δ : Γ → J → ℝ) (j : J) : ssq (shY t Δ j) ≤ 1 + (∑ γ, Δ γ j ^ 2) / t := by
  have h1 (x : ℝ) : (Real.cos x - 1) ^ 2 + Real.sin x ^ 2 ≤ x ^ 2 := by
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := x), Real.cos_sq_add_sin_sq x, Real.cos_le_one x]
  simp only [ssq, Fin.sum_univ_two, Fintype.sum_option, shY, div_pow, Real.sq_sqrt ht.le]
  norm_num
  rw [← Finset.sum_div, ← Finset.sum_div, add_assoc, ← add_div, ← Finset.sum_add_distrib]
  gcongr with γ
  exact h1 _

end Shift

/-! #### Fewer entries: the orthogonal projection on the span of the vectors `X` -/

section Proj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {W : Submodule ℝ E}

lemma sum_coord (b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W) {x : E} (hx : x ∈ W) (y : E) :
    ∑ c, inner ℝ ((b c : W) : E) x * inner ℝ ((b c : W) : E) y = inner ℝ x y := by
  have h := congrArg (fun w : W => inner ℝ (w : E) y) (b.sum_repr ⟨x, hx⟩)
  simp only [b.repr_apply_apply, Submodule.coe_sum, Submodule.coe_smul, sum_inner, real_inner_smul_left,
    Submodule.coe_inner] at h
  exact h

lemma sum_coord_le (b : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W) (y : E) :
    ∑ c, inner ℝ ((b c : W) : E) y ^ 2 ≤ inner ℝ y y := by
  have h := (b.orthonormal.comp_linearIsometry W.subtypeₗᵢ).sum_inner_products_le y (s := Finset.univ)
  simp only [Function.comp_apply, Submodule.coe_subtypeₗᵢ, Submodule.coe_subtype, Real.norm_eq_abs, sq_abs] at h
  rwa [real_inner_self_eq_norm_sq]

/-- The projection on the span of the vectors `X` does not change the products and does not increase the norms of the
vectors `Y`. Afterwards, there are at most `card I` entries for each `s`. -/
lemma exists_proj [Fintype I] {d : ℕ} {X : I → Fin 2 → Fin d → ℝ} {Y : J → Fin 2 → Fin d → ℝ} {φ : I → J → ℝ} (h : Enc X Y φ) :
    ∃ (r : Fin 2 → ℕ) (X' : I → Fin 2 → (Σ s, Fin (r s)) → ℝ) (Y' : J → Fin 2 → (Σ s, Fin (r s)) → ℝ),
      (∀ s, r s ≤ Fintype.card I) ∧ Enc X' Y' φ ∧ (∀ k, ssq (X' k) = ssq (X k)) ∧ ∀ j, ssq (Y' j) ≤ ssq (Y j) := by
  let v (x : Fin d → ℝ) : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 x
  have hv (x y : Fin d → ℝ) : inner ℝ (v x) (v y) = ∑ c, x c * y c := by simp [v, PiLp.inner_apply, mul_comm]
  let W (s : Fin 2) : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ (Set.range fun k => v (X k s))
  let b (s : Fin 2) := stdOrthonormalBasis ℝ (W s)
  let co (x : I ⊕ J → Fin 2 → Fin d → ℝ) (k : I ⊕ J) (s : Fin 2) (c : Σ s, Fin (Module.finrank ℝ (W s))) : ℝ :=
    if c.1 = s then inner ℝ ((b c.1 c.2 : W c.1) : EuclideanSpace ℝ (Fin d)) (v (x k c.1)) else 0
  let x : I ⊕ J → Fin 2 → Fin d → ℝ := Sum.elim X Y
  have h1 (k : I ⊕ J) (s : Fin 2) (f : ℝ → ℝ → ℝ) (hf : f 0 0 = 0) (l : I ⊕ J) :
      ∑ c, f (co x k s c) (co x l s c) = ∑ c, f (inner ℝ ((b s c : W s) : EuclideanSpace ℝ (Fin d)) (v (x k s)))
        (inner ℝ ((b s c : W s) : EuclideanSpace ℝ (Fin d)) (v (x l s))) := by
    rw [Fintype.sum_sigma, Finset.sum_eq_single s (fun s' _ hs => by simp [co, hs, hf]) (by simp)]
    simp [co]
  have hX (k : I) (s : Fin 2) : v (X k s) ∈ W s := Submodule.subset_span ⟨k, rfl⟩
  refine ⟨fun s => Module.finrank ℝ (W s), fun k => co x (.inl k), fun j => co x (.inr j), fun s => finrank_range_le_card _,
    fun k j => ?_, fun k => ?_, fun j => ?_⟩
  · have e (s : Fin 2) : ∑ c, co x (.inl k) s c * co x (.inr j) s c = ∑ c, X k s c * Y j s c := by
      rw [h1 _ s (· * ·) (mul_zero 0)]
      exact (sum_coord (b s) (hX k s) _).trans (hv _ _)
    exact ⟨(e 0).trans (h k j).1, (e 1).trans (h k j).2⟩
  · unfold Jacobi.ssq
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [h1 (.inl k) s (fun a _ => a ^ 2) (by norm_num) (.inl k)]
    have := sum_coord (b s) (hX k s) (v (X k s))
    rw [hv] at this
    simp only [pow_two]; exact this
  · unfold Jacobi.ssq
    refine Finset.sum_le_sum fun s _ => ?_
    rw [h1 (.inr j) s (fun a _ => a ^ 2) (by norm_num) (.inr j)]
    have := sum_coord_le (b s) (v (Y j s))
    rw [hv] at this
    simp only [pow_two] at this ⊢; exact this

end Proj

/-! #### One vector for each group of labels (Steps 3 to 5) -/

/-- **Steps 3 to 5.** In each group of labels, we take a label with the smallest norm. We project, and we correct the
phase with a shift. The new vectors encode the phase `Φ` of the groups exactly, they have at most `4 G (G + 1)` entries
for `G` groups, and their norms are hardly larger than the norms at all labels of the group. -/
theorem exists_group_enc [Fintype I] [Fintype J] {Γ Γ' : Type} [Fintype Γ] [DecidableEq Γ] [Nonempty Γ] (g : I → Γ) (h : J → Γ')
    (hg : Function.Surjective g) (hh : Function.Surjective h) {d : ℕ} {X : I → Fin 2 → Fin d → ℝ} {Y : J → Fin 2 → Fin d → ℝ}
    {φ : I → J → ℝ} (hXY : Enc X Y φ) (Φ : Γ → Γ' → ℝ) {δ : ℝ} (hδ : 0 < δ) (hΦ : ∀ k j, |Φ (g k) (h j) - φ k j| ≤ δ) :
    ∃ (ι : Type) (_ : Fintype ι) (X' : Γ → Fin 2 → ι → ℝ) (Y' : Γ' → Fin 2 → ι → ℝ),
      Fintype.card ι ≤ 4 * Fintype.card Γ * (Fintype.card Γ + 1) ∧ Enc X' Y' Φ ∧
      (∀ k, ssq (X' (g k)) ≤ (1 + 2 * (√(Fintype.card Γ) * δ)) * ssq (X k)) ∧
      ∀ j, ssq (Y' (h j)) ≤ (1 + 2 * (√(Fintype.card Γ) * δ)) * ssq (Y j) := by
  classical
  have hk (γ : Γ) : ∃ k, g k = γ ∧ ∀ k', g k' = γ → ssq (X k) ≤ ssq (X k') := by
    obtain ⟨k, hk, hk'⟩ := Finset.exists_min_image (univ.filter fun k => g k = γ) (fun k => ssq (X k))
      (by obtain ⟨k, rfl⟩ := hg γ; exact ⟨k, by simp⟩)
    exact ⟨k, (mem_filter.1 hk).2, fun k' hk'' => hk' k' (by simp [hk''])⟩
  have hj (γ' : Γ') : ∃ j, h j = γ' ∧ ∀ j', h j' = γ' → ssq (Y j) ≤ ssq (Y j') := by
    obtain ⟨j, hj, hj'⟩ := Finset.exists_min_image (univ.filter fun j => h j = γ') (fun j => ssq (Y j))
      (by obtain ⟨j, rfl⟩ := hh γ'; exact ⟨j, by simp⟩)
    exact ⟨j, (mem_filter.1 hj).2, fun j' hj'' => hj' j' (by simp [hj''])⟩
  choose kr hkr1 hkr2 using hk
  choose jr hjr1 hjr2 using hj
  have h1 : Enc (fun γ => X (kr γ)) (fun γ' => Y (jr γ')) fun γ γ' => φ (kr γ) (jr γ') := fun γ γ' => hXY _ _
  obtain ⟨r, X₁, Y₁, hr, h2, h3, h4⟩ := exists_proj h1
  set t := √(Fintype.card Γ) * δ with ht'
  have hG : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have ht : 0 < t := by positivity
  set Δ : Γ → Γ' → ℝ := fun γ γ' => Φ γ γ' - φ (kr γ) (jr γ')
  have h7 : ((fun γ γ' => φ (kr γ) (jr γ')) + Δ) = Φ := by funext γ γ'; simp [Δ]
  refine ⟨_, inferInstance, addX X₁ (shX t), addY Y₁ (shY t Δ), ?_, h7 ▸ h2.add (enc_sh ht Δ), fun k => ?_, fun j => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Fintype.card_option, Fin.sum_univ_two]
    have := hr 0
    have := hr 1
    nlinarith
  · rw [ssq_addX, h3, ssq_shX ht.le]
    calc ssq (X (kr (g k))) * (1 + 2 * t) ≤ ssq (X k) * (1 + 2 * t) :=
          mul_le_mul_of_nonneg_right (hkr2 _ k rfl) (by positivity)
      _ = _ := by ring
  · rw [ssq_addY]
    have h8 : ∑ γ, Δ γ (h j) ^ 2 ≤ Fintype.card Γ * δ ^ 2 := by
      calc _ ≤ ∑ _γ : Γ, δ ^ 2 := Finset.sum_le_sum fun γ _ => by
            have := hΦ (kr γ) (jr (h j))
            rw [hkr1, hjr1] at this
            exact sq_le_sq' (abs_le.1 this).1 (abs_le.1 this).2
        _ = _ := by simp
    have h9 : ssq (shY t Δ (h j)) ≤ 1 + 2 * t := by
      refine (ssq_shY ht Δ (h j)).trans ?_
      have h10 : (Fintype.card Γ : ℝ) * δ ^ 2 = t * t := by
        rw [ht', mul_mul_mul_comm, Real.mul_self_sqrt hG.le]; ring
      have h11 : (∑ γ, Δ γ (h j) ^ 2) / t ≤ t := by rw [div_le_iff₀ ht]; linarith
      linarith
    calc ssq (Y₁ (h j)) * ssq (shY t Δ (h j)) ≤ ssq (Y j) * (1 + 2 * t) :=
          mul_le_mul ((h4 _).trans (hjr2 _ j rfl)) h9 (ssq_nonneg _) (ssq_nonneg _)
      _ = _ := by ring

end Jacobi
