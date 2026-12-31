import Jacobi.Gates
import Jacobi.Amplify
import Jacobi.TraceNorm

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### The number of gates for the amplification -/

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {m : ℕ}

omit [Fintype κ] in
lemma comp_zeros (s : Finset κ) : Comp (wires κ) (2 * s.card) {fun x => ∏ q ∈ s, (1 + x q)} := by
  have h := wires_const κ
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact .var h.2
  | insert q s hq ih =>
    rw [card_insert_of_notMem hq]
    simp only [prod_insert hq]
    exact (((Comp.var h.2).add h (.var (wire q))).mul h ih).mono subset_rfl (by omega) subset_rfl

/-- The isometry that writes the data in the register `e` -/
lemma isometry_basis (e : ν ↪ κ) : (basis (load e))ᴴ * basis (load e) = 1 := by
  refine Matrix.ext fun x y => ?_
  refine (mul_basis _ _ x y).trans ?_
  by_cases h : x = y
  · subst h; simp [basis, conjTranspose_apply]
  · simp [basis, conjTranspose_apply, (load_injective e).eq_iff, h, Ne.symm h]

omit [Fintype ν] [DecidableEq ν] in
lemma block_eq (e : ν ↪ κ) (U : Matrix (Bits κ) (Bits κ) ℂ) : (basis (load e))ᴴ * (U * basis (load e)) = block e e U := by
  refine Matrix.ext fun x y => ?_
  rw [Matrix.mul_apply, block, submatrix_apply, Fintype.sum_eq_single (load e x) fun z hz => by simp [basis, hz], mul_basis]
  simp [basis]

/-- The reflection about the states in which all other qubits are in `|0⟩` -/
lemma exact_reflection (e : ν ↪ κ) :
    Exact m (1 - (2 : ℂ) • (basis (load e) * (basis (load e))ᴴ)) 0 (24 * Fintype.card κ + 5) (2 * Fintype.card κ + 2) := by
  classical
  let s : Finset κ := univ.filter fun q => ∀ a, e a ≠ q
  let f (x : Bits κ) : Fin 2 := ∏ q ∈ s, (1 + x q)
  have hs : (s.card : ℝ) ≤ Fintype.card κ := by exact_mod_cast s.card_le_univ
  have h1 := (Avail.of_comp (m := m) (comp_zeros s)).layer (.refl κ) [(f, .phase Real.pi)] (by simp [f, Ctrl.Avoids])
  have h2 (x : Bits κ) : f x = 1 ↔ ∃ y, load e y = x := by
    constructor
    · refine fun h => ⟨x ∘ e, funext fun q => ?_⟩
      by_cases hq : ∃ a, e a = q
      · obtain ⟨a, rfl⟩ := hq; exact e.injective.extend_apply _ _ a
      · refine (Function.extend_apply' _ _ _ hq).trans ?_
        by_contra h3
        have h4 : x q = 1 := by simp only [Pi.zero_apply] at h3; omega
        have h5 : (1 + x q) * ∏ q' ∈ s.erase q, (1 + x q') = 1 := (mul_prod_erase s (fun q => 1 + x q) (mem_filter.2 ⟨mem_univ q, not_exists.1 hq⟩)).trans h
        rw [h4, show (1 : Fin 2) + 1 = 0 from rfl, Fin.zero_mul] at h5
        exact absurd h5 (by decide)
    · rintro ⟨y, rfl⟩
      refine prod_eq_one fun q hq => ?_
      rw [show load e y q = 0 from Function.extend_apply' _ _ _ (not_exists.2 (mem_filter.1 hq).2), add_zero]
  have h3 : (([(f, .phase Real.pi)] : List ((Bits κ → Fin 2) × Ctrl κ)).map (Ctrl.pull (.refl κ))).reverse.prod = 1 - (2 : ℂ) • (basis (load e) * (basis (load e))ᴴ) := by
    rw [List.map_singleton, List.reverse_singleton, List.prod_singleton]
    refine Matrix.ext fun x y => ?_
    have h4 : (basis (load e) * (basis (load e))ᴴ) x y = if x = y ∧ f y = 1 then 1 else 0 := by
      simp only [Matrix.mul_apply, basis, conjTranspose_apply, of_apply]
      split_ifs with h
      · obtain ⟨rfl, h5⟩ := h
        obtain ⟨z, rfl⟩ := (h2 x).1 h5
        rw [Fintype.sum_eq_single z fun z' hz' => by simp [(load_injective e).eq_iff, hz'.symm]]
        simp
      · refine sum_eq_zero fun z _ => ?_
        by_contra h5
        have h6 : x = load e z ∧ y = load e z := by
          constructor <;> by_contra h7 <;> simp [h7] at h5
        exact h ⟨h6.1.trans h6.2.symm, (h2 y).2 ⟨z, h6.2.symm⟩⟩
    rw [Matrix.sub_apply, Matrix.smul_apply, h4]
    by_cases h5 : x = y
    · subst h5
      by_cases h6 : f x = 1
      · simp [Ctrl.pull, Ctrl.matrix, h6, Function.comp_def]; norm_num
      · simp [Ctrl.pull, Ctrl.matrix, h6, Function.comp_def]
    · simp [Ctrl.pull, Ctrl.matrix, h5]
  rw [h3] at h1
  refine h1.mono ?_ ?_
  · push_cast [List.length_singleton]; linarith
  · have := s.card_le_univ; omega

/-- The number of gates for `r` rounds of the amplification -/
lemma Exact.amplify {W Z : Matrix (Bits κ) (Bits κ) ℂ} {g g' : ℝ} {w : ℕ} (hW : Exact m W 1 g w) (hZ : Exact m Z 0 g' w) :
    ∀ r : ℕ, Exact m (Jacobi.amplify W Z r) (2 * r + 1) ((2 * r + 1) * g + 2 * r * g') w
  | 0 => by simpa [Jacobi.amplify] using hW
  | r + 1 => by
    have h := (((hW.amplify hZ r).mul hZ).mul hW.inv).mul hZ |>.mul hW
    rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 0 + 1 + 0 + 1 by ring]
    exact h.mono (by push_cast; linarith) le_rfl

end Jacobi
