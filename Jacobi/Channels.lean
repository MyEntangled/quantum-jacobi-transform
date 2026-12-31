import Jacobi.TraceNorm
import Jacobi.Impl

open Matrix WithLp Kronecker
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace Jacobi

variable {α β γ δ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
  [Fintype δ] [DecidableEq δ]

/-! ### The trace norm is the largest value of `|tr (E A)|` for a contraction `E` -/

lemma traceNorm_nonneg (A : Matrix δ δ ℂ) : 0 ≤ traceNorm A := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _

/-- A self-adjoint idempotent matrix has at most the norm one. -/
lemma norm_le_one_of_idem {P : Matrix δ δ ℂ} (h1 : Pᴴ = P) (h2 : P * P = P) : ‖P‖ ≤ 1 := by
  have h := l2_opNorm_conjTranspose_mul_self P
  rw [h1, h2] at h
  nlinarith [norm_nonneg P]

/-- There is a contraction `E` with `tr (E A) = ‖A‖₁`. -/
lemma exists_dual (A : Matrix δ δ ℂ) : ∃ E : Matrix δ δ ℂ, ‖E‖ ≤ 1 ∧ (E * A).trace = traceNorm A := by
  set hA := isHermitian_conjTranspose_mul_self A
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix δ δ ℂ, U = hA.eigenvectorUnitary.1 := ⟨_, rfl⟩
  set lam := hA.eigenvalues
  have hU : Uᴴ * U = 1 := hUdef ▸ Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hlam (i : δ) : 0 ≤ lam i := (posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  have hspec : Aᴴ * A = U * diagonal (fun i => (lam i : ℂ)) * Uᴴ := hUdef ▸ hA.spectral_theorem
  obtain ⟨B, hBdef⟩ : ∃ B, B = A * U := ⟨_, rfl⟩
  have hB : Bᴴ * B = diagonal fun i => (lam i : ℂ) := by
    rw [hBdef, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ, hspec]
    simp only [Matrix.mul_assoc, hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  let c : δ → ℂ := fun i => ((if lam i = 0 then 0 else 1 / √(lam i) : ℝ) : ℂ)
  have hc (i : δ) : star (c i) = c i := Complex.conj_ofReal _
  have hc1 (i : δ) : c i * (lam i : ℂ) = (√(lam i) : ℝ) := by
    simp only [c]; split_ifs with h
    · simp [h]
    · have h' : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h)
      have key : 1 / √(lam i) * lam i = √(lam i) := by
        rw [div_mul_eq_mul_div, one_mul, div_eq_iff (Real.sqrt_pos.2 h').ne', Real.mul_self_sqrt h'.le]
      exact_mod_cast key
  have hc2 (i : δ) : c i * c i * (lam i : ℂ) * (c i * c i) = c i * c i := by
    simp only [c]; split_ifs with h
    · simp
    · have h' : 0 < lam i := lt_of_le_of_ne (hlam i) (Ne.symm h)
      have key : 1 / √(lam i) * (1 / √(lam i)) * lam i = 1 := by
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt h'.le, one_div_mul_cancel h'.ne']
      have key' : ((1 / √(lam i) : ℝ) : ℂ) * ((1 / √(lam i) : ℝ) : ℂ) * (lam i : ℂ) = 1 := by exact_mod_cast key
      rw [key', one_mul]
  have hD : (diagonal c)ᴴ = diagonal c := by rw [diagonal_conjTranspose, show star c = c from funext hc]
  have hD' : (diagonal fun i => c i * c i)ᴴ = diagonal fun i => c i * c i := by
    rw [diagonal_conjTranspose, show star (fun i => c i * c i) = fun i => c i * c i from funext fun i => by
      simp only [Pi.star_apply, star_mul', hc]]
  refine ⟨U * diagonal c * Bᴴ, ?_, ?_⟩
  · obtain ⟨P, hPdef⟩ : ∃ P, P = B * diagonal (fun i => c i * c i) * Bᴴ := ⟨_, rfl⟩
    have h1 : (U * diagonal c * Bᴴ)ᴴ * (U * diagonal c * Bᴴ) = P := by
      rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal c) (diagonal c), diagonal_mul_diagonal]
      simp only [hPdef, Matrix.mul_assoc]
    have h2 : Pᴴ = P := by
      rw [hPdef, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hD', Matrix.mul_assoc]
    have h3 : P * P = P := by
      rw [hPdef]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Bᴴ B, hB, ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal,
        ← Matrix.mul_assoc (diagonal _) (diagonal _), diagonal_mul_diagonal]
      simp only [hc2]
    have h4 := l2_opNorm_conjTranspose_mul_self (U * diagonal c * Bᴴ)
    rw [h1] at h4
    nlinarith [norm_le_one_of_idem h2 h3, norm_nonneg (U * diagonal c * Bᴴ), norm_nonneg P]
  · have h5 : U * diagonal c * Bᴴ * A = U * (diagonal c * (Bᴴ * A)) := by simp only [Matrix.mul_assoc]
    rw [h5, trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc, ← hBdef, hB, diagonal_mul_diagonal, trace_diagonal, traceNorm]
    push_cast
    exact Finset.sum_congr rfl fun i _ => hc1 i

/-- A bound on `|tr (E A)|` for all contractions `E` is a bound on the trace norm. -/
lemma traceNorm_le_of {A : Matrix δ δ ℂ} {c : ℝ} (h : ∀ E : Matrix δ δ ℂ, ‖E‖ ≤ 1 → ‖(E * A).trace‖ ≤ c) : traceNorm A ≤ c := by
  obtain ⟨E, hE, h1⟩ := exists_dual A
  have := h E hE
  rwa [h1, Complex.norm_real, Real.norm_of_nonneg (traceNorm_nonneg A)] at this

lemma traceNorm_add_le (A B : Matrix δ δ ℂ) : traceNorm (A + B) ≤ traceNorm A + traceNorm B :=
  traceNorm_le_of fun E hE => by
    rw [Matrix.mul_add, trace_add]
    exact (norm_add_le _ _).trans (add_le_add ((norm_trace_mul_le E A).trans (mul_le_of_le_one_left (traceNorm_nonneg A) hE))
      ((norm_trace_mul_le E B).trans (mul_le_of_le_one_left (traceNorm_nonneg B) hE)))

lemma traceNorm_neg (A : Matrix δ δ ℂ) : traceNorm (-A) = traceNorm A := by
  have key (A : Matrix δ δ ℂ) : traceNorm (-A) ≤ traceNorm A := traceNorm_le_of fun E hE => by
    rw [Matrix.mul_neg, trace_neg, norm_neg]
    exact (norm_trace_mul_le E A).trans (mul_le_of_le_one_left (traceNorm_nonneg A) hE)
  exact le_antisymm (key A) (by simpa using key (-A))

lemma traceNorm_sub_le (A B C : Matrix δ δ ℂ) : traceNorm (A - C) ≤ traceNorm (A - B) + traceNorm (B - C) := by
  rw [show A - C = (A - B) + (B - C) by abel]; exact traceNorm_add_le _ _

lemma sub_submatrix' {α' β' : Type*} (A B : Matrix δ δ ℂ) (f : α' → δ) (g : β' → δ) :
    (A - B).submatrix f g = A.submatrix f g - B.submatrix f g := rfl

lemma traceNorm_zero : traceNorm (0 : Matrix δ δ ℂ) = 0 :=
  le_antisymm (traceNorm_le_of fun E _ => by simp) (traceNorm_nonneg _)

lemma trace_submatrix_equiv (A : Matrix δ δ ℂ) (e : α ≃ δ) : (A.submatrix e e).trace = A.trace :=
  e.sum_comp fun i => A i i

lemma traceNorm_submatrix_le (A : Matrix δ δ ℂ) (e : α ≃ δ) : traceNorm (A.submatrix e e) ≤ traceNorm A :=
  traceNorm_le_of fun E hE => by
    have h : E * A.submatrix e e = (E.submatrix e.symm e.symm * A).submatrix e e := by
      rw [← submatrix_mul_equiv _ _ _ e, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
    rw [h, trace_submatrix_equiv]
    exact (norm_trace_mul_le _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg A)
      ((norm_submatrix_le E e.symm.injective e.symm.injective).trans hE))

lemma traceNorm_submatrix (A : Matrix δ δ ℂ) (e : α ≃ δ) : traceNorm (A.submatrix e e) = traceNorm A := by
  refine le_antisymm (traceNorm_submatrix_le A e) ?_
  have := traceNorm_submatrix_le (A.submatrix e e) e.symm
  rwa [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at this

/-- The norm of an entry is at most the norm of the matrix. -/
lemma norm_entry_le (M : Matrix β α ℂ) (x : β) (y : α) : ‖M x y‖ ≤ ‖M‖ := by
  have h := sum_norm_mulVec_le M (Pi.single y 1)
  have h1 : ∑ y', ‖(Pi.single y (1 : ℂ) : α → ℂ) y'‖ ^ 2 = 1 := by
    rw [Finset.sum_eq_single y (fun b _ hb => by simp [hb]) (by simp)]; simp
  rw [h1, mul_one, mulVec_single_one] at h
  have h2 : ‖M x y‖ ^ 2 ≤ ‖M‖ ^ 2 :=
    (Finset.single_le_sum (f := fun x => ‖Mᵀ y x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ x)).trans h
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- `|tr (E ρ)| ≤ ‖E‖ tr ρ` for a positive semidefinite matrix `ρ` -/
lemma norm_trace_mul_le_of_posSemidef {ρ : Matrix δ δ ℂ} (hρ : ρ.PosSemidef) (E : Matrix δ δ ℂ) :
    ‖(E * ρ).trace‖ ≤ ‖E‖ * ρ.trace.re := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix δ δ ℂ, U = hρ.1.eigenvectorUnitary.1 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : δ → ℝ, d = hρ.1.eigenvalues := ⟨_, rfl⟩
  have hU : Uᴴ * U = 1 := hUdef ▸ Unitary.coe_star_mul_self hρ.1.eigenvectorUnitary
  have hd0 (i : δ) : 0 ≤ d i := hd ▸ hρ.eigenvalues_nonneg i
  have hspec : ρ = U * diagonal (fun i => (d i : ℂ)) * Uᴴ := hd ▸ hUdef ▸ hρ.1.spectral_theorem
  have h2 : ρ.trace.re = ∑ i, d i := by rw [hρ.1.trace_eq_sum_eigenvalues, hd]; simp
  have h1 : (E * ρ).trace = ∑ i, (Uᴴ * E * U) i i * (d i : ℂ) := by
    rw [hspec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    simp [trace, mul_diagonal]
  have h3 : ‖Uᴴ * E * U‖ ≤ ‖E‖ := by
    calc ‖Uᴴ * E * U‖ ≤ ‖Uᴴ‖ * ‖E‖ * ‖U‖ := (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ 1 * ‖E‖ * 1 := by
        have h4 := norm_le_one_of_unitary hU
        rw [l2_opNorm_conjTranspose]; gcongr
      _ = ‖E‖ := by ring
  rw [h1, h2, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hd0 i)]
  exact mul_le_mul_of_nonneg_right ((norm_entry_le _ i i).trans h3) (hd0 i)

/-- A state has trace norm at most one. -/
lemma traceNorm_le_of_posSemidef {ρ : Matrix δ δ ℂ} (hρ : ρ.PosSemidef) : traceNorm ρ ≤ ρ.trace.re :=
  traceNorm_le_of fun E hE => (norm_trace_mul_le_of_posSemidef hρ E).trans
    (mul_le_of_le_one_left (by rw [hρ.1.trace_eq_sum_eigenvalues]; simpa using Finset.sum_nonneg fun i _ => hρ.eigenvalues_nonneg i) hE)

/-- `‖X ρ Yᴴ‖₁ ≤ ‖X‖ ‖Y‖` for a state `ρ` -/
lemma traceNorm_mul_mul_le {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (X Y : Matrix β α ℂ) :
    traceNorm (X * ρ * Yᴴ) ≤ ‖X‖ * ‖Y‖ :=
  traceNorm_le_of fun E hE => by
    rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    refine (norm_trace_mul_le_of_posSemidef hρ _).trans ?_
    rw [htr, Complex.one_re, mul_one]
    calc ‖Yᴴ * E * X‖ ≤ ‖Yᴴ‖ * ‖E‖ * ‖X‖ := (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
      _ ≤ ‖Y‖ * 1 * ‖X‖ := by rw [l2_opNorm_conjTranspose]; gcongr
      _ = ‖X‖ * ‖Y‖ := by ring

/-! ### Maps with Kraus operators -/

section Kraus

variable {A B : Type*} [Fintype A] [Fintype B]

/-- The map `ρ ↦ ∑ a, K a * ρ * (K a)ᴴ` with the Kraus operators `K` -/
def kmap (K : A → Matrix β α ℂ) (ρ : Matrix α α ℂ) : Matrix β β ℂ := ∑ a, K a * ρ * (K a)ᴴ

/-- The Kraus operators `K` give a map that preserves the trace. -/
def IsTP (K : A → Matrix β α ℂ) : Prop := ∑ a, (K a)ᴴ * K a = 1

lemma kmap_sub (K : A → Matrix β α ℂ) (ρ σ : Matrix α α ℂ) : kmap K (ρ - σ) = kmap K ρ - kmap K σ := by
  simp only [kmap, Matrix.mul_sub, Matrix.sub_mul, Finset.sum_sub_distrib]

lemma kmap_add (K : A → Matrix β α ℂ) (ρ σ : Matrix α α ℂ) : kmap K (ρ + σ) = kmap K ρ + kmap K σ := by
  simp only [kmap, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

lemma kmap_comp (K : A → Matrix β α ℂ) (L : B → Matrix γ β ℂ) (ρ : Matrix α α ℂ) :
    kmap L (kmap K ρ) = kmap (fun p : B × A => L p.1 * K p.2) ρ := by
  simp only [kmap, Matrix.mul_sum, Matrix.sum_mul, Fintype.sum_prod_type, conjTranspose_mul, Matrix.mul_assoc]

lemma kmap_equiv (e : B ≃ A) (K : A → Matrix β α ℂ) : kmap (K ∘ e) = kmap K :=
  funext fun ρ => e.sum_comp fun a => K a * ρ * (K a)ᴴ

/-- Two maps commute if their Kraus operators commute. -/
lemma kmap_comm {K : A → Matrix α α ℂ} {L : B → Matrix α α ℂ} (h : ∀ a b, K a * L b = L b * K a) :
    kmap K ∘ kmap L = kmap L ∘ kmap K := by
  funext ρ
  rw [Function.comp_apply, Function.comp_apply, kmap_comp, kmap_comp,
    ← kmap_equiv (Equiv.prodComm A B) (fun p : B × A => L p.1 * K p.2)]
  refine congrArg (kmap · ρ) (funext fun p => ?_)
  simp [h]

lemma IsTP.comp {K : A → Matrix β α ℂ} {L : B → Matrix γ β ℂ} (hK : IsTP K) (hL : IsTP L) :
    IsTP (fun p : B × A => L p.1 * K p.2) := by
  rw [IsTP, Fintype.sum_prod_type, Finset.sum_comm]
  calc ∑ a, ∑ b, (L b * K a)ᴴ * (L b * K a) = ∑ a, (K a)ᴴ * (∑ b, (L b)ᴴ * L b) * K a := by
        simp only [conjTranspose_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [show ∑ b, (L b)ᴴ * L b = 1 from hL]; simp only [Matrix.mul_one]; exact hK

/-- The dual of a map that preserves the trace does not increase the norm. -/
lemma norm_dual_le {K : A → Matrix β α ℂ} (hK : IsTP K) (E : Matrix β β ℂ) : ‖∑ a, (K a)ᴴ * E * K a‖ ≤ ‖E‖ := by
  classical
  unfold IsTP at hK
  let S : Matrix (A × β) α ℂ := .of fun p x => K p.1 p.2 x
  let D : Matrix (A × β) (A × β) ℂ := .of fun p q => if p.1 = q.1 then E p.2 q.2 else 0
  have h1 : Sᴴ * S = 1 := by
    rw [← hK]; ext x y
    simp [S, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]
  have h2 : ∑ a, (K a)ᴴ * E * K a = Sᴴ * D * S := by
    ext x y
    simp only [S, D, Matrix.mul_apply, Matrix.sum_apply, conjTranspose_apply, of_apply, Fintype.sum_prod_type, mul_ite,
      mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : ‖D‖ ≤ ‖E‖ := norm_le_of_split (Equiv.refl _) (Equiv.refl _) E fun x y => rfl
  have h4 := norm_le_one_of_unitary h1
  rw [h2]
  calc ‖Sᴴ * D * S‖ ≤ ‖Sᴴ‖ * ‖D‖ * ‖S‖ := (l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (l2_opNorm_mul _ _) (norm_nonneg _))
    _ ≤ 1 * ‖E‖ * 1 := by rw [l2_opNorm_conjTranspose]; gcongr
    _ = ‖E‖ := by ring

/-- A map that preserves the trace does not increase the trace norm. -/
lemma traceNorm_kmap_le {K : A → Matrix β α ℂ} (hK : IsTP K) (X : Matrix α α ℂ) : traceNorm (kmap K X) ≤ traceNorm X :=
  traceNorm_le_of fun E hE => by
    have h : (E * kmap K X).trace = ((∑ a, (K a)ᴴ * E * K a) * X).trace := by
      simp only [kmap, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rw [h]
    exact (norm_trace_mul_le _ _).trans (mul_le_of_le_one_left (traceNorm_nonneg X) ((norm_dual_le hK E).trans hE))

lemma posSemidef_kmap {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) (K : A → Matrix β α ℂ) : (kmap K ρ).PosSemidef :=
  posSemidef_sum _ fun a _ => hρ.mul_mul_conjTranspose_same (K a)

lemma trace_kmap {K : A → Matrix β α ℂ} (hK : IsTP K) (ρ : Matrix α α ℂ) : (kmap K ρ).trace = ρ.trace := by
  have h (a : A) : (K a * ρ * (K a)ᴴ).trace = ((K a)ᴴ * K a * ρ).trace := by
    rw [trace_mul_comm, ← Matrix.mul_assoc]
  rw [kmap, trace_sum]
  simp only [h]
  rw [← trace_sum, ← Matrix.sum_mul, show ∑ a, (K a)ᴴ * K a = 1 from hK, Matrix.one_mul]

lemma kmap_submatrix {α' β' : Type*} [Fintype α'] [Fintype β'] (K : A → Matrix β α ℂ) (e : α' ≃ α) (e' : β' ≃ β)
    (X : Matrix α' α' ℂ) : kmap (fun a => (K a).submatrix e' e) X = (kmap K (X.submatrix e.symm e.symm)).submatrix e' e' := by
  have h (a : A) : (K a).submatrix e' e * X * ((K a).submatrix e' e)ᴴ =
      (K a * X.submatrix e.symm e.symm * (K a)ᴴ).submatrix e' e' := by
    rw [conjTranspose_submatrix, ← submatrix_mul_equiv _ _ _ e, ← submatrix_mul_equiv _ _ _ e, submatrix_submatrix,
      Equiv.symm_comp_self, submatrix_id_id]
  simp only [kmap, h]
  ext x y; simp [Matrix.sum_apply]

/-- `K ⊗ 1` -/
lemma IsTP.kronecker {K : A → Matrix β α ℂ} (hK : IsTP K) : IsTP fun a => K a ⊗ₖ (1 : Matrix γ γ ℂ) := by
  have h (a : A) : (K a ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (K a ⊗ₖ 1) = ((K a)ᴴ * K a) ⊗ₖ (1 : Matrix γ γ ℂ) := by
    rw [conjTranspose_kronecker, conjTranspose_one]
    exact (mul_kronecker_mul _ _ _ _).symm.trans (by rw [Matrix.one_mul])
  have h2 : ∑ a, ((K a)ᴴ * K a) ⊗ₖ (1 : Matrix γ γ ℂ) = (∑ a, (K a)ᴴ * K a) ⊗ₖ (1 : Matrix γ γ ℂ) := by
    ext x y; simp [Matrix.sum_apply, Finset.sum_mul]
  unfold IsTP
  calc ∑ a, (K a ⊗ₖ (1 : Matrix γ γ ℂ))ᴴ * (K a ⊗ₖ 1) = ∑ a, ((K a)ᴴ * K a) ⊗ₖ (1 : Matrix γ γ ℂ) :=
        Finset.sum_congr rfl fun a _ => h a
    _ = 1 := by rw [h2, show ∑ a, (K a)ᴴ * K a = 1 from hK, one_kronecker_one]

lemma tensorId_kmap (K : A → Matrix β α ℂ) : tensorId (γ := γ) (kmap K) = kmap fun a => K a ⊗ₖ (1 : Matrix γ γ ℂ) := by
  funext ρ; ext ⟨x, g⟩ ⟨y, g'⟩
  simp [tensorId, kmap, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply]

end Kraus

/-! ### Channels -/

/-- A map with Kraus operators that preserves the trace -/
def IsChannel (Φ : Matrix α α ℂ → Matrix β β ℂ) : Prop :=
  ∃ (n : ℕ) (K : Fin n → Matrix β α ℂ), IsTP K ∧ Φ = kmap K

section Channel

variable {A : Type*} [Fintype A]

lemma isChannel_kmap {K : A → Matrix β α ℂ} (hK : IsTP K) : IsChannel (kmap K) := by
  classical
  refine ⟨_, K ∘ (Fintype.equivFin A).symm, ?_, (kmap_equiv _ K).symm⟩
  unfold IsTP at hK ⊢
  rw [← hK]
  exact (Fintype.equivFin A).symm.sum_comp fun a => (K a)ᴴ * K a

lemma isChannel_conj {U : Matrix β α ℂ} (hU : Uᴴ * U = 1) : IsChannel fun ρ : Matrix α α ℂ => (U * ρ * Uᴴ : Matrix β β ℂ) := by
  have h : (fun ρ : Matrix α α ℂ => (U * ρ * Uᴴ : Matrix β β ℂ)) = kmap fun _ : Unit => U := funext fun ρ => by simp [kmap]
  rw [h]; exact isChannel_kmap (by simpa [IsTP] using hU)

lemma isChannel_id : IsChannel (id : Matrix α α ℂ → Matrix α α ℂ) := by
  have h : (id : Matrix α α ℂ → Matrix α α ℂ) = fun ρ => 1 * ρ * 1ᴴ := funext fun ρ => by simp
  rw [h]; exact isChannel_conj (by simp)

/-- Other labels -/
lemma isChannel_submatrix (e : β ≃ α) : IsChannel fun X : Matrix α α ℂ => X.submatrix e e := by
  have h1 : (fun X : Matrix α α ℂ => X.submatrix e e) = fun X => ((1 : Matrix α α ℂ).submatrix e id * X *
      ((1 : Matrix α α ℂ).submatrix e id)ᴴ : Matrix β β ℂ) := funext fun X => by
    ext i j; simp [Matrix.mul_apply, Matrix.one_apply]
  rw [h1]
  refine isChannel_conj ?_
  rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv _ _ _ e, Matrix.one_mul, submatrix_id_id]

variable {Φ : Matrix α α ℂ → Matrix β β ℂ} {Ψ : Matrix β β ℂ → Matrix γ γ ℂ}

lemma IsChannel.comp (hΦ : IsChannel Φ) (hΨ : IsChannel Ψ) : IsChannel (Ψ ∘ Φ) := by
  obtain ⟨n, K, hK, rfl⟩ := hΦ
  obtain ⟨m, L, hL, rfl⟩ := hΨ
  have h : kmap L ∘ kmap K = kmap fun p : Fin m × Fin n => L p.1 * K p.2 := funext fun ρ => kmap_comp K L ρ
  rw [h]; exact isChannel_kmap (hK.comp hL)

lemma IsChannel.map_sub (hΦ : IsChannel Φ) (ρ σ : Matrix α α ℂ) : Φ (ρ - σ) = Φ ρ - Φ σ := by
  obtain ⟨n, K, -, rfl⟩ := hΦ; exact kmap_sub K ρ σ

lemma IsChannel.map_add (hΦ : IsChannel Φ) (ρ σ : Matrix α α ℂ) : Φ (ρ + σ) = Φ ρ + Φ σ := by
  obtain ⟨n, K, -, rfl⟩ := hΦ; exact kmap_add K ρ σ

lemma IsChannel.traceNorm_le (hΦ : IsChannel Φ) (X : Matrix α α ℂ) : traceNorm (Φ X) ≤ traceNorm X := by
  obtain ⟨n, K, hK, rfl⟩ := hΦ; exact traceNorm_kmap_le hK X

lemma IsChannel.posSemidef (hΦ : IsChannel Φ) {ρ : Matrix α α ℂ} (hρ : ρ.PosSemidef) : (Φ ρ).PosSemidef := by
  obtain ⟨n, K, -, rfl⟩ := hΦ; exact posSemidef_kmap hρ K

lemma IsChannel.trace (hΦ : IsChannel Φ) (ρ : Matrix α α ℂ) : (Φ ρ).trace = ρ.trace := by
  obtain ⟨n, K, hK, rfl⟩ := hΦ; exact trace_kmap hK ρ

lemma IsChannel.tensor (hΦ : IsChannel Φ) : IsChannel (tensorId (γ := δ) Φ) := by
  obtain ⟨n, K, hK, rfl⟩ := hΦ
  rw [tensorId_kmap]; exact isChannel_kmap hK.kronecker

lemma tensorId_comp (Φ : Matrix α α ℂ → Matrix β β ℂ) (Ψ : Matrix β β ℂ → Matrix γ γ ℂ) :
    tensorId (γ := δ) (Ψ ∘ Φ) = tensorId Ψ ∘ tensorId Φ := rfl

end Channel

/-! ### Distances in diamond norm -/

section Diamond

variable {Φ Ψ Ξ : Matrix α α ℂ → Matrix β β ℂ} {a b ε : ℝ}

lemma DiamondLe.trans (h1 : DiamondLe Φ Ψ a) (h2 : DiamondLe Ψ Ξ b) : DiamondLe Φ Ξ (a + b) :=
  fun r ρ hρ htr => (traceNorm_sub_le _ _ _).trans (add_le_add (h1 r ρ hρ htr) (h2 r ρ hρ htr))

lemma DiamondLe.mono (h : DiamondLe Φ Ψ a) (hab : a ≤ b) : DiamondLe Φ Ψ b :=
  fun r ρ hρ htr => (h r ρ hρ htr).trans hab

lemma DiamondLe.refl (Φ : Matrix α α ℂ → Matrix β β ℂ) : DiamondLe Φ Φ 0 :=
  fun r ρ _ _ => by rw [sub_self, traceNorm_zero]

/-- A channel after the maps -/
lemma DiamondLe.comp_left {T : Matrix β β ℂ → Matrix γ γ ℂ} (hT : IsChannel T) (h : DiamondLe Φ Ψ ε) :
    DiamondLe (T ∘ Φ) (T ∘ Ψ) ε := fun r ρ hρ htr => by
  rw [tensorId_comp, tensorId_comp, Function.comp_apply, Function.comp_apply, ← hT.tensor.map_sub]
  exact (hT.tensor.traceNorm_le _).trans (h r ρ hρ htr)

/-- A channel before the maps -/
lemma DiamondLe.comp_right {P : Matrix γ γ ℂ → Matrix α α ℂ} (hP : IsChannel P) (h : DiamondLe Φ Ψ ε) :
    DiamondLe (Φ ∘ P) (Ψ ∘ P) ε := fun r ρ hρ htr => by
  rw [tensorId_comp, tensorId_comp]
  exact h r _ (hP.tensor.posSemidef hρ) ((hP.tensor.trace ρ).trans htr)

/-- The reference system may have any finite set of labels. -/
lemma DiamondLe.le (h : DiamondLe Φ Ψ ε) {ρ : Matrix (α × δ) (α × δ) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    traceNorm (tensorId Φ ρ - tensorId Ψ ρ) ≤ ε := by
  let e : Fin (Fintype.card δ) ≃ δ := (Fintype.equivFin δ).symm
  have h1 := h _ (ρ.submatrix ((Equiv.refl α).prodCongr e) ((Equiv.refl α).prodCongr e)) (hρ.submatrix _)
    ((trace_submatrix_equiv ρ ((Equiv.refl α).prodCongr e)).trans htr)
  have h2 (Φ' : Matrix α α ℂ → Matrix β β ℂ) : tensorId Φ' (ρ.submatrix ((Equiv.refl α).prodCongr e) ((Equiv.refl α).prodCongr e)) =
      (tensorId Φ' ρ).submatrix ((Equiv.refl β).prodCongr e) ((Equiv.refl β).prodCongr e) := rfl
  rwa [h2, h2, ← sub_submatrix', traceNorm_submatrix] at h1

end Diamond

/-! ### Maps on some of the qubits -/

section Embed

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The labels of the qubits in the register `e` and of the other qubits -/
def regSplit (e : κ ↪ ι) : Bits κ × ({q // ∀ a, e a ≠ q} → Fin 2) ≃ Bits ι := (Equiv.prodComm _ _).trans (split e).symm

/-- The map `Φ` on the qubits `e`, and the identity on all other qubits -/
def embedMap (e : κ ↪ ι) (Φ : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ) (X : Matrix (Bits ι) (Bits ι) ℂ) :
    Matrix (Bits ι) (Bits ι) ℂ :=
  (tensorId Φ (X.submatrix (regSplit e) (regSplit e))).submatrix (regSplit e).symm (regSplit e).symm

lemma embedMap_comp (e : κ ↪ ι) (Φ Ψ : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ) :
    embedMap e (Φ ∘ Ψ) = embedMap e Φ ∘ embedMap e Ψ := by
  funext X
  simp only [embedMap, Function.comp_apply, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id, tensorId_comp]

lemma IsChannel.embed {Φ : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ} (hΦ : IsChannel Φ) (e : κ ↪ ι) :
    IsChannel (embedMap e Φ) :=
  ((isChannel_submatrix (regSplit e)).comp hΦ.tensor).comp (isChannel_submatrix (regSplit e).symm)

lemma onQubits_eq_submatrix (e : κ ↪ ι) (M : Matrix (Bits κ) (Bits κ) ℂ) :
    onQubits e M = (M ⊗ₖ (1 : Matrix ({q // ∀ a, e a ≠ q} → Fin 2) _ ℂ)).submatrix (regSplit e).symm (regSplit e).symm := by
  ext x y
  obtain ⟨p, rfl⟩ := (split e).symm.surjective x
  obtain ⟨p', rfl⟩ := (split e).symm.surjective y
  rw [onQubits_split]
  simp [regSplit, Matrix.one_apply]

lemma embedMap_kmap {A : Type*} [Fintype A] (e : κ ↪ ι) (K : A → Matrix (Bits κ) (Bits κ) ℂ) :
    embedMap e (kmap K) = kmap fun a => onQubits e (K a) := by
  funext X
  simp only [onQubits_eq_submatrix]
  rw [kmap_submatrix, Equiv.symm_symm, embedMap, tensorId_kmap]

/-- A distance in diamond norm stays the same on more qubits. -/
lemma DiamondLe.embed {Φ Ψ : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ} {ε : ℝ} (h : DiamondLe Φ Ψ ε)
    (e : κ ↪ ι) : DiamondLe (embedMap e Φ) (embedMap e Ψ) ε := fun r ρ hρ htr => by
  let π : Bits κ × (({q // ∀ a, e a ≠ q} → Fin 2) × Fin r) ≃ Bits ι × Fin r :=
    (Equiv.prodAssoc _ _ _).symm.trans ((regSplit e).prodCongr (Equiv.refl _))
  have h1 (Φ' : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ) :
      tensorId (embedMap e Φ') ρ = (tensorId Φ' (ρ.submatrix π π)).submatrix π.symm π.symm := rfl
  rw [h1, h1, ← sub_submatrix', traceNorm_submatrix]
  exact h.le (hρ.submatrix _) ((trace_submatrix_equiv ρ π).trans htr)

end Embed

/-! ### The map of a circuit with measurements -/

section Act

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The map of a circuit with measurements after the earlier outcomes `r` -/
def act (l : List (Step ι)) (r : List (Fin 2)) (ρ : Matrix (Bits ι) (Bits ι) ℂ) : Matrix (Bits ι) (Bits ι) ℂ :=
  ((kraus l r).map fun K => K * ρ * Kᴴ).sum

lemma act_eq_kmap (l : List (Step ι)) (r : List (Fin 2)) :
    act l r = kmap fun i : Fin (kraus l r).length => (kraus l r)[i.1] :=
  funext fun ρ => (Fin.sum_univ_fun_getElem (kraus l r) fun K => K * ρ * Kᴴ).symm

lemma isChannel_act (l : List (Step ι)) (r : List (Fin 2)) : IsChannel (act l r) := by
  rw [act_eq_kmap]
  refine isChannel_kmap ?_
  unfold IsTP
  rw [Fin.sum_univ_fun_getElem (kraus l r) fun K => Kᴴ * K]
  exact kraus_sum l r

lemma act_nil (r : List (Fin 2)) : act ([] : List (Step ι)) r = id := funext fun ρ => by simp [act, kraus]

lemma act_gate (g : List (Fin 2) → Gate ι) (s : Finset ι) (hs : s.card ≤ 3) (h : ∀ r, (g r).support ⊆ s)
    (l : List (Step ι)) (r : List (Fin 2)) (ρ : Matrix (Bits ι) (Bits ι) ℂ) :
    act (.gate g s hs h :: l) r ρ = act l r ((g r).matrix * ρ * (g r).matrixᴴ) := by
  simp only [act, kraus, List.map_map]
  congr 1
  refine List.map_congr_left fun K _ => ?_
  simp [conjTranspose_mul, Matrix.mul_assoc]

lemma act_measure (q : ι) (l : List (Step ι)) (r : List (Fin 2)) (ρ : Matrix (Bits ι) (Bits ι) ℂ) :
    act (.measure q :: l) r ρ = act l (0 :: r) (proj q 0 * ρ * proj q 0) + act l (1 :: r) (proj q 1 * ρ * proj q 1) := by
  have h (b : Fin 2) : ((kraus l (b :: r)).map (· * proj q b)).map (fun K => K * ρ * Kᴴ) =
      (kraus l (b :: r)).map fun K => K * (proj q b * ρ * proj q b) * Kᴴ := by
    rw [List.map_map]
    refine List.map_congr_left fun K _ => ?_
    simp [conjTranspose_mul, proj_conjTranspose, Matrix.mul_assoc]
  simp only [act, kraus, List.map_append, List.sum_append, h]

lemma act_add (l : List (Step ι)) (r : List (Fin 2)) (ρ σ : Matrix (Bits ι) (Bits ι) ℂ) :
    act l r (ρ + σ) = act l r ρ + act l r σ := by
  rw [act_eq_kmap]; exact kmap_add _ _ _

/-- The circuit does not depend on earlier outcomes. -/
def Indep (l : List (Step ι)) : Prop := ∀ r, act l r = act l []

lemma act_append {l₂ : List (Step ι)} (h : Indep l₂) : ∀ (l₁ : List (Step ι)) (r : List (Fin 2))
    (ρ : Matrix (Bits ι) (Bits ι) ℂ), act (l₁ ++ l₂) r ρ = act l₂ [] (act l₁ r ρ)
  | [], r, ρ => by rw [List.nil_append, h r, act_nil]; rfl
  | .gate g s hs h' :: l₁, r, ρ => by rw [List.cons_append, act_gate, act_append h l₁, act_gate]
  | .measure q :: l₁, r, ρ => by
      rw [List.cons_append, act_measure, act_append h l₁, act_append h l₁, act_measure, act_add]

lemma Indep.append {l₁ l₂ : List (Step ι)} (h₁ : Indep l₁) (h₂ : Indep l₂) : Indep (l₁ ++ l₂) := fun r =>
  funext fun ρ => by rw [act_append h₂, act_append h₂, h₁ r]

/-! ### A circuit on some of the qubits -/

lemma Gate.support_map (e : κ ↪ ι) (g : Gate κ) : (g.map e).support = g.support.map e := by
  cases g <;> simp [Gate.map, Gate.support, Finset.map_insert]

lemma proj_map (e : κ ↪ ι) (q : κ) (b : Fin 2) : proj (e q) b = onQubits e (proj q b) := by
  ext x y
  simp only [proj, onQubits, diagonal_apply, of_apply, Function.comp_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2 <;> try rfl
    exact absurd (funext fun q' => if hq : ∃ a, e a = q' then by obtain ⟨a, rfl⟩ := hq; exact congrFun h2 a
      else h1 q' (not_exists.1 hq)) h

/-- The circuit `l` on the qubits `e`. Its gates see only the outcomes of the measurements of `l`, and `j` is the number of
these measurements so far. -/
def embedSteps (e : κ ↪ ι) : ℕ → List (Step κ) → List (Step ι)
  | _, [] => []
  | j, .gate g s hs h :: l => .gate (fun r => (g (r.take j)).map e) (s.map e) (by rwa [Finset.card_map])
      (fun r => by rw [Gate.support_map]; exact Finset.map_subset_map.2 (h _)) :: embedSteps e j l
  | j, .measure q :: l => .measure (e q) :: embedSteps e (j + 1) l

lemma kraus_embedSteps (e : κ ↪ ι) : ∀ (l : List (Step κ)) (j : ℕ) (r : List (Fin 2)),
    kraus (embedSteps e j l) r = (kraus l (r.take j)).map (onQubits e)
  | [], j, r => by simp [embedSteps, kraus, onQubits_one]
  | .gate g s hs h :: l, j, r => by
      simp only [embedSteps, kraus, kraus_embedSteps e l j r, List.map_map]
      refine List.map_congr_left fun K _ => ?_
      simp [Gate.map_matrix, onQubits_mul]
  | .measure q :: l, j, r => by
      simp only [embedSteps, kraus, kraus_embedSteps e l (j + 1), List.take_succ_cons, List.map_append, List.map_map]
      congr 1 <;> refine List.map_congr_left fun K _ => ?_ <;> simp [proj_map, onQubits_mul]

lemma act_embedSteps (e : κ ↪ ι) (l : List (Step κ)) (r : List (Fin 2)) :
    act (embedSteps e 0 l) r = embedMap e (act l []) := by
  funext ρ
  rw [act, kraus_embedSteps, List.take_zero, act_eq_kmap l [], embedMap_kmap, List.map_map]
  exact (Fin.sum_univ_fun_getElem (kraus l []) fun K => onQubits e K * ρ * (onQubits e K)ᴴ).symm

lemma indep_embedSteps (e : κ ↪ ι) (l : List (Step κ)) : Indep (embedSteps e 0 l) := fun r => by
  rw [act_embedSteps, act_embedSteps]

lemma length_embedSteps (e : κ ↪ ι) : ∀ (j : ℕ) (l : List (Step κ)), (embedSteps e j l).length = l.length
  | _, [] => rfl
  | j, .gate .. :: l => congrArg (· + 1) (length_embedSteps e j l)
  | j, .measure _ :: l => congrArg (· + 1) (length_embedSteps e (j + 1) l)

end Act

lemma trace_mul_kmap {A : Type*} [Fintype A] (K : A → Matrix β α ℂ) (E : Matrix β β ℂ) (X : Matrix α α ℂ) :
    (E * kmap K X).trace = ((∑ a, (K a)ᴴ * E * K a) * X).trace := by
  simp only [kmap, Matrix.mul_sum, Matrix.sum_mul, trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc (E * (K a * X * (K a)ᴴ)).trace = ((E * K a * X) * (K a)ᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = ((K a)ᴴ * (E * K a * X)).trace := trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-! ### Operators on disjoint registers -/

section Disjoint

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

lemma onQubits_inl_apply (X : Matrix (Bits κ) (Bits κ) ℂ) (u v : Bits (κ ⊕ κ')) :
    onQubits .inl X u v = if u ∘ Sum.inr = v ∘ Sum.inr then X (u ∘ Sum.inl) (v ∘ Sum.inl) else 0 := by
  have h : (∀ q, (∀ a, (Function.Embedding.inl : κ ↪ κ ⊕ κ') a ≠ q) → u q = v q) ↔ u ∘ Sum.inr = v ∘ Sum.inr :=
    ⟨fun h => funext fun b => h _ fun a => Sum.inl_ne_inr, by rintro h (a | b) hq; exacts [absurd rfl (hq a), congrFun h b]⟩
  simp only [onQubits, of_apply, h]; rfl

lemma onQubits_inr_apply (Y : Matrix (Bits κ') (Bits κ') ℂ) (u v : Bits (κ ⊕ κ')) :
    onQubits .inr Y u v = if u ∘ Sum.inl = v ∘ Sum.inl then Y (u ∘ Sum.inr) (v ∘ Sum.inr) else 0 := by
  have h : (∀ q, (∀ a, (Function.Embedding.inr : κ' ↪ κ ⊕ κ') a ≠ q) → u q = v q) ↔ u ∘ Sum.inl = v ∘ Sum.inl :=
    ⟨fun h => funext fun b => h _ fun a => Sum.inr_ne_inl, by rintro h (a | b) hq; exacts [congrFun h a, absurd rfl (hq b)]⟩
  simp only [onQubits, of_apply, h]; rfl

lemma onQubits_inl_kron (X : Matrix (Bits κ) (Bits κ) ℂ) : onQubits (.inl : κ ↪ κ ⊕ κ') X =
    (X ⊗ₖ (1 : Matrix (Bits κ') (Bits κ') ℂ)).submatrix (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.sumArrowEquivProdArrow _ _ _) := by
  ext u v
  simp [onQubits_inl_apply, Matrix.one_apply]; rfl

lemma onQubits_inr_kron (Y : Matrix (Bits κ') (Bits κ') ℂ) : onQubits (.inr : κ' ↪ κ ⊕ κ') Y =
    ((1 : Matrix (Bits κ) (Bits κ) ℂ) ⊗ₖ Y).submatrix (Equiv.sumArrowEquivProdArrow _ _ _) (Equiv.sumArrowEquivProdArrow _ _ _) := by
  ext u v
  simp [onQubits_inr_apply, Matrix.one_apply]; rfl

/-- Operators on disjoint registers commute. -/
lemma onQubits_comm (e : κ ↪ ι) (e' : κ' ↪ ι) (h : ∀ a b, e a ≠ e' b) (X : Matrix (Bits κ) (Bits κ) ℂ)
    (Y : Matrix (Bits κ') (Bits κ') ℂ) : onQubits e X * onQubits e' Y = onQubits e' Y * onQubits e X := by
  let E : κ ⊕ κ' ↪ ι := ⟨Sum.elim e e', e.injective.sumElim e'.injective h⟩
  have h1 : onQubits e X = onQubits E (onQubits .inl X) := by rw [onQubits_trans]; rfl
  have h2 : onQubits e' Y = onQubits E (onQubits .inr Y) := by rw [onQubits_trans]; rfl
  rw [h1, h2, ← onQubits_mul, ← onQubits_mul, onQubits_inl_kron, onQubits_inr_kron, submatrix_mul_equiv, submatrix_mul_equiv,
    ← mul_kronecker_mul, ← mul_kronecker_mul]
  simp only [Matrix.mul_one, Matrix.one_mul]

lemma kmap_onQubits_comm {A B : Type*} [Fintype A] [Fintype B] (e : κ ↪ ι) (e' : κ' ↪ ι) (h : ∀ a b, e a ≠ e' b)
    (K : A → Matrix (Bits κ) (Bits κ) ℂ) (L : B → Matrix (Bits κ') (Bits κ') ℂ) :
    kmap (fun a => onQubits e (K a)) ∘ kmap (fun b => onQubits e' (L b)) =
      kmap (fun b => onQubits e' (L b)) ∘ kmap (fun a => onQubits e (K a)) :=
  kmap_comm fun _ _ => onQubits_comm e e' h _ _

lemma onQubits_sum {A : Type*} [Fintype A] (e : κ ↪ ι) (f : A → Matrix (Bits κ) (Bits κ) ℂ) :
    onQubits e (∑ a, f a) = ∑ a, onQubits e (f a) := by
  ext x y
  simp only [onQubits, of_apply, Matrix.sum_apply]
  split_ifs <;> simp

end Disjoint


/-! ### Partial traces, loading of the data, and resets of ancillas -/

section Trace

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- The isometry that loads the data into the qubits `i` and sets all other qubits to `|0⟩` -/
def loadMat (i : κ ↪ ι) : Matrix (Bits ι) (Bits κ) ℂ := .of fun u x => if u = load i x then 1 else 0

/-- The partial trace over all qubits outside of `o` -/
def trOut (o : κ ↪ ι) (X : Matrix (Bits ι) (Bits ι) ℂ) : Matrix (Bits κ) (Bits κ) ℂ :=
  .of fun x y => ∑ u, ∑ v, if u ∘ o = x ∧ v ∘ o = y ∧ ∀ q ∉ Set.range o, u q = v q then X u v else 0

/-- The map that loads the data -/
def loadMap (i : κ ↪ ι) (ρ : Matrix (Bits κ) (Bits κ) ℂ) : Matrix (Bits ι) (Bits ι) ℂ := loadMat i * ρ * (loadMat i)ᴴ

lemma channel_eq (i o : κ ↪ ι) (l : List (Step ι)) : channel i o l = trOut o ∘ act l [] ∘ loadMap i := rfl

lemma trace_trOut (o : κ ↪ ι) (E : Matrix (Bits κ) (Bits κ) ℂ) (X : Matrix (Bits ι) (Bits ι) ℂ) :
    (E * trOut o X).trace = (onQubits o E * X).trace := by
  have h (u v : Bits ι) : (∀ q ∉ Set.range o, u q = v q) ↔ ∀ q, (∀ a, o a ≠ q) → v q = u q :=
    ⟨fun h q hq => (h q fun ⟨a, ha⟩ => hq a ha).symm, fun h q hq => (h q fun a ha => hq ⟨a, ha⟩).symm⟩
  calc (E * trOut o X).trace = ∑ p : Bits κ × Bits κ, ∑ q : Bits ι × Bits ι,
        if q.1 ∘ o = p.2 ∧ q.2 ∘ o = p.1 ∧ ∀ r ∉ Set.range o, q.1 r = q.2 r then E p.1 p.2 * X q.1 q.2 else 0 := by
        simp only [trace, diag, Matrix.mul_apply, trOut, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero, Fintype.sum_prod_type]
    _ = ∑ q : Bits ι × Bits ι, ∑ p : Bits κ × Bits κ,
        if q.1 ∘ o = p.2 ∧ q.2 ∘ o = p.1 ∧ ∀ r ∉ Set.range o, q.1 r = q.2 r then E p.1 p.2 * X q.1 q.2 else 0 :=
        Finset.sum_comm
    _ = (onQubits o E * X).trace := by
        simp only [trace, diag, Matrix.mul_apply, onQubits, Matrix.of_apply, ite_mul, zero_mul, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        simp only [ite_and, Finset.sum_ite_eq, Finset.mem_univ, ite_true, h]

lemma trOut_trans (e : κ ↪ κ') (e' : κ' ↪ ι) (X : Matrix (Bits ι) (Bits ι) ℂ) :
    trOut (e.trans e') X = trOut e (trOut e' X) :=
  ext_iff_trace_mul_left.2 fun E => by rw [trace_trOut, trace_trOut, trace_trOut, onQubits_trans]

lemma load_trans (e : κ ↪ κ') (e' : κ' ↪ ι) (x : Bits κ) : load (e.trans e') x = load e' (load e x) := by
  funext q
  simp only [load]
  by_cases hq : ∃ b, e' b = q
  · obtain ⟨b, rfl⟩ := hq
    rw [e'.injective.extend_apply]
    by_cases hb : ∃ a, e a = b
    · obtain ⟨a, rfl⟩ := hb
      exact ((e.trans e').injective.extend_apply _ _ a).trans (e.injective.extend_apply _ _ a).symm
    · rw [Function.extend_apply' _ _ _ hb, Function.extend_apply' (f := ⇑(e.trans e')) x 0 (e' b) fun ⟨a, ha⟩ => hb ⟨a, e'.injective ha⟩]
      rfl
  · rw [Function.extend_apply' _ _ _ hq, Function.extend_apply' (f := ⇑(e.trans e')) x 0 q fun ⟨a, ha⟩ => hq ⟨e a, ha⟩]

lemma loadMat_trans (e : κ ↪ κ') (e' : κ' ↪ ι) : loadMat (e.trans e') = loadMat e' * loadMat e := by
  ext u x
  simp only [loadMat, Matrix.mul_apply, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, load_trans]

lemma pad_isometry : (pad κ κ')ᴴ * pad κ κ' = 1 := by
  ext x y
  rw [mul_pad, conjTranspose_apply, pad, of_apply, Matrix.one_apply, apply_ite star, star_one, star_zero]
  exact if_congr ⟨fun h => funext fun q => (congrFun h (.inl q)).symm, fun h => by rw [h]⟩ rfl rfl

lemma loadMat_isometry (i : κ ↪ ι) : (loadMat i)ᴴ * loadMat i = 1 := by
  ext x y
  simp [loadMat, Matrix.mul_apply, Matrix.one_apply, (load_injective i).eq_iff, eq_comm]

lemma isChannel_loadMap (i : κ ↪ ι) : IsChannel (loadMap i) := isChannel_conj (loadMat_isometry i)

/-- The Kraus operators of the partial trace over the second register -/
def trKraus (w : Bits κ') : Matrix (Bits κ) (Bits (κ ⊕ κ')) ℂ := .of fun x a => if a = Sum.elim x w then 1 else 0

lemma eq_sumElim_iff {u : Bits (κ ⊕ κ')} {x : Bits κ} {w : Bits κ'} : u = Sum.elim x w ↔ u ∘ Sum.inl = x ∧ u ∘ Sum.inr = w :=
  ⟨fun h => h ▸ ⟨rfl, rfl⟩, fun ⟨h1, h2⟩ => by rw [← h1, ← h2, Sum.elim_comp_inl_inr]⟩

lemma sum_trKraus (M : Matrix (Bits κ) (Bits κ) ℂ) :
    ∑ w : Bits κ', (trKraus (κ := κ) w)ᴴ * M * trKraus (κ := κ) w = onQubits .inl M := by
  ext a b
  rw [onQubits_inl_apply, Matrix.sum_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, trKraus, Matrix.of_apply, eq_sumElim_iff, ite_and, star_ite, star_one, star_zero,
    ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

lemma trOut_inl : trOut (.inl : κ ↪ κ ⊕ κ') = kmap (trKraus (κ := κ)) :=
  funext fun X => ext_iff_trace_mul_left.2 fun E => by rw [trace_trOut, trace_mul_kmap, sum_trKraus]

lemma isChannel_trOut_inl : IsChannel (trOut (.inl : κ ↪ κ ⊕ κ')) := by
  rw [trOut_inl]
  refine isChannel_kmap ?_
  have := sum_trKraus (κ := κ) (κ' := κ') 1
  simp only [Matrix.mul_one] at this
  rw [IsTP, this, onQubits_one]

lemma trOut_inl_pad (ρ : Matrix (Bits κ) (Bits κ) ℂ) : trOut .inl (pad κ κ' * ρ * (pad κ κ')ᴴ) = ρ := by
  refine ext_iff_trace_mul_left.2 fun E => ?_
  have h : onQubits (.inl : κ ↪ κ ⊕ κ') E * pad κ κ' = pad κ κ' * E := Exact.onQubits_inl_mul_pad E
  rw [trace_trOut, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, trace_mul_comm (pad κ κ' * E * ρ), ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, pad_isometry, Matrix.one_mul]

/-- A circuit that acts only on the data -/
lemma trOut_onQubits_pad (W ρ : Matrix (Bits κ) (Bits κ) ℂ) :
    trOut .inl (onQubits (.inl : κ ↪ κ ⊕ κ') W * (pad κ κ' * ρ * (pad κ κ')ᴴ) * (onQubits (.inl : κ ↪ κ ⊕ κ') W)ᴴ) =
      W * ρ * Wᴴ := by
  have h : onQubits (.inl : κ ↪ κ ⊕ κ') W * pad κ κ' = pad κ κ' * W := Exact.onQubits_inl_mul_pad W
  have h' : (pad κ κ')ᴴ * (onQubits (.inl : κ ↪ κ ⊕ κ') W)ᴴ = Wᴴ * (pad κ κ')ᴴ := by
    rw [← conjTranspose_mul, h, conjTranspose_mul]
  rw [← trOut_inl_pad (κ' := κ') (W * ρ * Wᴴ)]
  congr 1
  calc _ = (onQubits (.inl : κ ↪ κ ⊕ κ') W * pad κ κ') * ρ * ((pad κ κ')ᴴ * (onQubits (.inl : κ ↪ κ ⊕ κ') W)ᴴ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, h']; simp only [Matrix.mul_assoc]

end Trace


/-! ### Resets of ancillas -/

section Reset

variable {ι κ κ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

/-- The Kraus operators of the reset of the qubits `e` to `|0⟩` -/
def resetKraus (e : κ ↪ ι) (w : Bits κ) : Matrix (Bits ι) (Bits ι) ℂ := onQubits e (single 0 w 1)

/-- The reset of the qubits `e` to `|0⟩` -/
def reset (e : κ ↪ ι) : Matrix (Bits ι) (Bits ι) ℂ → Matrix (Bits ι) (Bits ι) ℂ := kmap (resetKraus e)

lemma isTP_resetKraus (e : κ ↪ ι) : IsTP (resetKraus e) := by
  rw [IsTP]
  simp only [resetKraus, ← onQubits_conjTranspose, ← onQubits_mul, conjTranspose_single, star_one, single_mul_single_same,
    mul_one]
  rw [← onQubits_sum, sum_single_one, onQubits_one]

lemma resetKraus_inr (w : Bits κ') : resetKraus (.inr : κ' ↪ κ ⊕ κ') w = pad κ κ' * trKraus (κ := κ) w := by
  ext a b
  have h0 : (∀ k, a (.inr k) = 0) ↔ 0 = a ∘ Sum.inr := ⟨fun h => funext fun k => (h k).symm, fun h k => (congrFun h k).symm⟩
  rw [resetKraus, onQubits_inr_apply, pad_mul, trKraus]
  simp only [Matrix.of_apply, single_apply, eq_sumElim_iff, h0]
  by_cases h1 : a ∘ Sum.inl = b ∘ Sum.inl <;> by_cases h2 : 0 = a ∘ Sum.inr <;> simp [h1, h2, eq_comm]

/-- The reset of the second register is the partial trace followed by the loading of the data. -/
lemma reset_inr (X : Matrix (Bits (κ ⊕ κ')) (Bits (κ ⊕ κ')) ℂ) :
    reset (.inr : κ' ↪ κ ⊕ κ') X = pad κ κ' * trOut .inl X * (pad κ κ')ᴴ := by
  rw [trOut_inl, reset, kmap, kmap, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [resetKraus_inr, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

lemma resetKraus_mul_loadMat (e : κ' ↪ ι) (i : κ ↪ ι) (h : ∀ a b, e a ≠ i b) (w : Bits κ') :
    resetKraus e w * loadMat i = if w = 0 then loadMat i else 0 := by
  ext u x
  have h1 : load i x ∘ e = 0 := funext fun a => Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => h a b hb.symm
  have h2 : ((∀ q, (∀ a, e a ≠ q) → u q = load i x q) ∧ 0 = u ∘ e) ↔ u = load i x := by
    refine ⟨fun ⟨h3, h4⟩ => funext fun q => ?_, fun h3 => ⟨fun q _ => h3 ▸ rfl, h3 ▸ h1.symm⟩⟩
    by_cases hq : ∃ a, e a = q
    · obtain ⟨a, rfl⟩ := hq
      exact (congrFun h4 a).symm.trans (congrFun h1 a).symm
    · exact h3 q (not_exists.1 hq)
  by_cases hw : w = 0
  · subst hw
    rw [ite_eq_left rfl, Matrix.mul_apply]
    simp only [resetKraus, loadMat, onQubits, Matrix.of_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true, h1, single_apply, ← h2, ite_and]
  · rw [ite_eq_right hw, Matrix.zero_apply, Matrix.mul_apply]
    simp [resetKraus, loadMat, onQubits, single_apply, h1, hw]

/-- Ancillas that were just loaded with `|0⟩` stay the same under a reset. -/
lemma reset_loadMap (e : κ' ↪ ι) (i : κ ↪ ι) (h : ∀ a b, e a ≠ i b) (ρ : Matrix (Bits κ) (Bits κ) ℂ) :
    reset e (loadMap i ρ) = loadMap i ρ := by
  have h1 (w : Bits κ') : resetKraus e w * loadMap i ρ * (resetKraus e w)ᴴ = if w = 0 then loadMap i ρ else 0 := by
    have h2 : resetKraus e w * loadMap i ρ * (resetKraus e w)ᴴ =
        (resetKraus e w * loadMat i) * ρ * (resetKraus e w * loadMat i)ᴴ := by
      simp only [loadMap, conjTranspose_mul, Matrix.mul_assoc]
    rw [h2, resetKraus_mul_loadMat e i h]
    split_ifs <;> simp [loadMap]
  simp only [reset, kmap, h1, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

lemma trOut_kmap (o : κ ↪ ι) {A : Type*} [Fintype A] {K : A → Matrix (Bits ι) (Bits ι) ℂ} (hK : IsTP K)
    (h : ∀ a (E : Matrix (Bits κ) (Bits κ) ℂ), (K a)ᴴ * onQubits o E = onQubits o E * (K a)ᴴ) (X : Matrix (Bits ι) (Bits ι) ℂ) :
    trOut o (kmap K X) = trOut o X :=
  ext_iff_trace_mul_left.2 fun E => by
    have h1 : ∑ a, (K a)ᴴ * onQubits o E * K a = onQubits o E := by
      simp only [h, Matrix.mul_assoc, ← Matrix.mul_sum]; rw [hK, Matrix.mul_one]
    rw [trace_trOut, trace_trOut, trace_mul_kmap, h1]

/-- The final partial trace makes a reset of other qubits superfluous. -/
lemma trOut_reset (o : κ ↪ ι) (e : κ' ↪ ι) (h : ∀ a b, e a ≠ o b) (X : Matrix (Bits ι) (Bits ι) ℂ) :
    trOut o (reset e X) = trOut o X :=
  trOut_kmap o (isTP_resetKraus e) (fun w E => by rw [resetKraus, ← onQubits_conjTranspose, onQubits_comm e o h]) X

end Reset

/-! ### Exchange of one part at a time -/

section Hybrid

variable {τ : Type*}

/-- The maps `F t` one after the other, the first one first -/
def seq (F : τ → Matrix δ δ ℂ → Matrix δ δ ℂ) : List τ → Matrix δ δ ℂ → Matrix δ δ ℂ
  | [] => id
  | t :: S => seq F S ∘ F t

lemma seq_cons (F : τ → Matrix δ δ ℂ → Matrix δ δ ℂ) (t : τ) (S : List τ) : seq F (t :: S) = seq F S ∘ F t := rfl

lemma seq_comm {F : τ → Matrix δ δ ℂ → Matrix δ δ ℂ} {Z : Matrix δ δ ℂ → Matrix δ δ ℂ} :
    ∀ {S : List τ}, (∀ t ∈ S, Z ∘ F t = F t ∘ Z) → Z ∘ seq F S = seq F S ∘ Z
  | [], _ => rfl
  | t :: S, h => funext fun ρ => by
      have h1 : Z (F t ρ) = F t (Z ρ) := congrFun (h t (by simp)) ρ
      show Z (seq F S (F t ρ)) = seq F S (F t (Z ρ))
      rw [← h1]
      exact congrFun (seq_comm fun s hs => h s (List.mem_cons_of_mem t hs)) _

lemma IsChannel.seq {F : τ → Matrix δ δ ℂ → Matrix δ δ ℂ} (hF : ∀ t, IsChannel (F t)) : ∀ S, IsChannel (Jacobi.seq F S)
  | [] => isChannel_id
  | t :: S => (hF t).comp (IsChannel.seq hF S)

/-- Exchange of one part at a time: if every part `A t` is close to `U t` on the states whose ancillas of `t` are
reset by `Z t`, then the whole circuit is close, with the sum of the errors. -/
lemma diamondLe_seq {A U Z : τ → Matrix δ δ ℂ → Matrix δ δ ℂ} {ε : τ → ℝ} {T : Matrix δ δ ℂ → Matrix β β ℂ}
    (hT : IsChannel T) (hA : ∀ t, IsChannel (A t)) (hU : ∀ t, IsChannel (U t)) (hTZ : ∀ t, T ∘ Z t = T)
    (h : ∀ t, DiamondLe (Z t ∘ A t ∘ Z t) (Z t ∘ U t ∘ Z t) (ε t)) (S : List τ)
    (hS : S.Pairwise fun s t => Z t ∘ A s = A s ∘ Z t ∧ Z s ∘ U t = U t ∘ Z s)
    {P : Matrix α α ℂ → Matrix δ δ ℂ} (hP : IsChannel P) (hZ : ∀ t ∈ S, Z t ∘ P = P) :
    DiamondLe (T ∘ seq A S ∘ P) (T ∘ seq U S ∘ P) (S.map ε).sum := by
  induction S generalizing P with
  | nil => simpa [seq] using DiamondLe.refl (T ∘ P)
  | cons s S ih =>
    rw [List.pairwise_cons] at hS
    have h1 : DiamondLe (T ∘ seq A S ∘ (A s ∘ P)) (T ∘ seq U S ∘ (A s ∘ P)) (S.map ε).sum :=
      ih hS.2 (hP.comp (hA s)) fun t ht => funext fun ρ => by
        have h2 : Z t (P ρ) = P ρ := congrFun (hZ t (List.mem_cons_of_mem s ht)) ρ
        have h3 : Z t (A s (P ρ)) = A s (Z t (P ρ)) := congrFun (hS.1 t ht).1 (P ρ)
        show Z t (A s (P ρ)) = A s (P ρ)
        rw [h3, h2]
    have hc (Y : Matrix δ δ ℂ) : T (seq U S (Z s Y)) = T (seq U S Y) :=
      (congrArg T (congrFun (seq_comm fun t ht => (hS.1 t ht).2) Y).symm).trans (congrFun (hTZ s) _)
    have h2 (X : Matrix δ δ ℂ → Matrix δ δ ℂ) : T ∘ seq U S ∘ (X ∘ P) = ((T ∘ seq U S) ∘ (Z s ∘ X ∘ Z s)) ∘ P :=
      funext fun ρ => by
        have h3 : Z s (P ρ) = P ρ := congrFun (hZ s (by simp)) ρ
        show T (seq U S (X (P ρ))) = T (seq U S (Z s (X (Z s (P ρ)))))
        rw [hc, h3]
    have h4 : DiamondLe (T ∘ seq U S ∘ (A s ∘ P)) (T ∘ seq U S ∘ (U s ∘ P)) (ε s) := by
      rw [h2 (A s), h2 (U s)]
      exact ((h s).comp_left ((IsChannel.seq hU S).comp hT)).comp_right hP
    rw [seq_cons, seq_cons, List.map_cons, List.sum_cons, add_comm]
    exact h1.trans h4

end Hybrid

end Jacobi
