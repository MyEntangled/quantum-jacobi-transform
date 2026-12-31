import Jacobi.Measure

open Matrix WithLp
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

set_option linter.unusedSectionVars false

namespace Jacobi

variable {ι κ δ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype δ] [DecidableEq δ]

/-- The trace norm is dual to the operator norm. -/
lemma norm_trace_mul_le (E A : Matrix δ δ ℂ) : ‖(E * A).trace‖ ≤ ‖E‖ * traceNorm A := by
  set hA := isHermitian_conjTranspose_mul_self A
  set b := hA.eigenvectorBasis
  have h1 : (E * A).trace = ∑ i, inner ℂ (b i) (toEuclideanLin (E * A) (b i)) := by
    rw [← LinearMap.trace_eq_sum_inner, toEuclideanLin_eq_toLin_orthonormal, Matrix.trace_toLin_eq]
  rw [h1, traceNorm, Finset.mul_sum]
  refine norm_sum_le_of_le _ fun i _ => (norm_inner_le_norm _ _).trans ?_
  have h2 : ‖toLp 2 (A *ᵥ ofLp (b i))‖ = √(hA.eigenvalues i) := by
    rw [hA.eigenvalues_eq i, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec, EuclideanSpace.norm_eq]
    congr 1
    simp [dotProduct, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, b, -Complex.ofReal_pow]
  rw [b.norm_eq_one, one_mul, ← h2, toLpLin_apply, ← mulVec_mulVec]
  exact l2_opNorm_mulVec E _

/-- The probability of the outcome `c` for the qubit `b` of the state `ρ` -/
def prob (ρ : Matrix (Bits κ) (Bits κ) ℂ) (b : κ) (c : Fin 2) : ℂ := (proj b c * ρ).trace

lemma norm_proj_le (b : κ) (c : Fin 2) : ‖proj b c‖ ≤ 1 := by
  rw [proj, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  intro x; split_ifs <;> simp

/-- Probabilities change by at most the error in diamond norm. -/
lemma DiamondLe.norm_prob_sub_le {Φ Ψ : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ} {ε : ℝ}
    (h : DiamondLe Φ Ψ ε) {ρ : Matrix (Bits κ) (Bits κ) ℂ} (hρ : ρ.PosSemidef) (h1 : ρ.trace = 1) (b : κ) (c : Fin 2) :
    ‖prob (Φ ρ) b c - prob (Ψ ρ) b c‖ ≤ ε := by
  let f : Bits κ × Fin 1 → Bits κ := Prod.fst
  have h2 := h 1 (ρ.submatrix f f) (hρ.submatrix f) (by simpa [trace, Fintype.sum_prod_type, f] using h1)
  have h3 (Φ : Matrix (Bits κ) (Bits κ) ℂ → Matrix (Bits κ) (Bits κ) ℂ) :
      tensorId Φ (ρ.submatrix f f) = (Φ ρ).submatrix f f := rfl
  have h4 : prob (Φ ρ) b c - prob (Ψ ρ) b c = ((diagonal fun x : Bits κ × Fin 1 => if x.1 b = c then (1 : ℂ) else 0) *
      ((Φ ρ).submatrix f f - (Ψ ρ).submatrix f f)).trace := by
    simp [prob, proj, trace, Fintype.sum_prod_type, f, diagonal_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h3, h3] at h2
  rw [h4]
  refine (norm_trace_mul_le _ _).trans (le_trans (mul_le_of_le_one_left ?_ ?_) h2)
  · exact Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  · rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro x; split_ifs <;> simp

/-! ### A qubit without a gate -/

lemma load_injective (e : κ ↪ ι) : Function.Injective (load e) := fun x y h => by
  ext q; simpa [load, e.injective.extend_apply] using congrArg Fin.val (congrFun h (e q))

lemma trace_mul_sum_eq {P M : Matrix δ δ ℂ} : ∀ L : List (Matrix δ δ ℂ), (∀ K ∈ L, P * K = K * P) →
    (P * (L.map fun K => K * M * Kᴴ).sum).trace = ((L.map fun K => Kᴴ * K).sum * (P * M)).trace
  | [], _ => by simp
  | K :: L, hL => by
    have h : (P * (K * M * Kᴴ)).trace = (Kᴴ * K * (P * M)).trace := by
      rw [mul_assoc K, ← mul_assoc P, hL K List.mem_cons_self, mul_assoc K, trace_mul_comm K, ← mul_assoc P, mul_assoc,
        trace_mul_comm (P * M)]
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, mul_add, add_mul, trace_add, trace_add, h,
      trace_mul_sum_eq L fun K hK => hL K (List.mem_cons_of_mem _ hK)]

/-- If no gate acts on a qubit of the output, then the outcomes of a measurement of this qubit have the
same probabilities at the beginning and at the end. -/
lemma prob_channel (i o : κ ↪ ι) (l : List (Step ι)) (b : κ) (hb : o b ∉ touched l) (c : Fin 2)
    (ρ : Matrix (Bits κ) (Bits κ) ℂ) :
    prob (channel i o l ρ) b c = ∑ y, if load i y (o b) = c then ρ y y else 0 := by
  set E : Matrix (Bits ι) (Bits κ) ℂ := .of fun u x => if u = load i x then 1 else 0 with hE
  set σ := ((kraus l []).map fun K => K * (E * ρ * Eᴴ) * Kᴴ).sum with hσ
  -- the partial trace does not change the probabilities
  have h1 : prob (channel i o l ρ) b c = (proj (o b) c * σ).trace := by
    have h (u v : Bits ι) (x : Bits κ) :
        (u ∘ o = x ∧ v ∘ o = x ∧ ∀ q ∉ Set.range o, u q = v q) ↔ v = u ∧ x = u ∘ o := by
      refine ⟨fun h => ⟨?_, h.1.symm⟩, fun h => by simp [h]⟩
      ext q; by_cases hq : q ∈ Set.range o
      · obtain ⟨q, rfl⟩ := hq; exact congrArg Fin.val (congrFun (h.1.trans h.2.1.symm) q).symm
      · rw [h.2.2 q hq]
    have h' (x : Bits κ) : channel i o l ρ x x = ∑ u, if x = u ∘ o then σ u u else 0 := by
      simp only [channel, of_apply, h, ← hE, ← hσ]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.sum_eq_single u (fun v _ hv => by simp [hv]) (by simp)]
      simp
    simp only [prob, proj, trace, diag_apply, diagonal_mul, h', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single (u ∘ o) (fun v _ hv => by simp [hv]) (by simp)]
    simp
  -- the Kraus operators commute with the projection
  rw [h1, hσ, trace_mul_sum_eq _ fun K hK => kraus_fixes l [] hb K hK c, kraus_sum, one_mul]
  have h2 (u : Bits ι) : (E * ρ * Eᴴ) u u = ∑ y, if u = load i y then ρ y y else 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [conjTranspose_apply, hE, of_apply]
    split_ifs with h
    · simp [Matrix.mul_apply, h, (load_injective i).eq_iff]
    · simp
  simp only [proj, trace, diag_apply, diagonal_mul, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single (load i y) (fun v _ hv => by simp [hv]) (by simp)]
  simp

end Jacobi
