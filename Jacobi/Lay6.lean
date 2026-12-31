import Jacobi.Cossin
import Jacobi.OneHot

/-!
# Layers of gates and their effect on the rows of a product

We describe each layer of the circuits of Theorem 6 by its effect on the rows of a product `G * B`: the row `y` of `G * B`
is a combination of the rows of `B` at states that differ from `y` only in the targets of the layer.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

section Reg

variable {Z R R' : Type*}

/-- The state `y` with the register `r` set to `v` -/
def upd (r : R ↪ Z) (v : Bits R) (y : Bits Z) : Bits Z := Function.extend r v y

lemma upd_apply (r : R ↪ Z) (v : Bits R) (y : Bits Z) (a : R) : upd r v y (r a) = v a := r.injective.extend_apply _ _ a

@[simp] lemma upd_comp (r : R ↪ Z) (v : Bits R) (y : Bits Z) : upd r v y ∘ r = v := funext (upd_apply r v y)

lemma upd_apply_of {r : R ↪ Z} {q : Z} (h : ∀ a, r a ≠ q) (v : Bits R) (y : Bits Z) : upd r v y q = y q :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => h a ha

lemma upd_comp_of {r : R ↪ Z} {r' : R' ↪ Z} (h : ∀ a a', r a ≠ r' a') (v : Bits R) (y : Bits Z) : upd r v y ∘ r' = y ∘ r' :=
  funext fun a' => upd_apply_of (fun a => h a a') v y

lemma upd_eq_iff (r : R ↪ Z) {y y' : Bits Z} {v : Bits R} : y' = upd r v y ↔ y' ∘ r = v ∧ ∀ q, (∀ a, r a ≠ q) → y' q = y q := by
  constructor
  · rintro rfl; exact ⟨upd_comp r v y, fun q hq => upd_apply_of hq v y⟩
  · rintro ⟨h1, h2⟩
    funext q
    by_cases h : ∃ a, r a = q
    · obtain ⟨a, rfl⟩ := h; rw [upd_apply, ← h1]; rfl
    · rw [upd_apply_of (fun a ha => h ⟨a, ha⟩), h2 q fun a ha => h ⟨a, ha⟩]

@[simp] lemma upd_self (r : R ↪ Z) (y : Bits Z) : upd r (y ∘ r) y = y := ((upd_eq_iff r).2 ⟨rfl, fun _ _ => rfl⟩).symm

@[simp] lemma upd_upd (r : R ↪ Z) (v v' : Bits R) (y : Bits Z) : upd r v (upd r v' y) = upd r v y :=
  (upd_eq_iff r).2 ⟨upd_comp r v _, fun q hq => by rw [upd_apply_of hq, upd_apply_of hq]⟩

lemma upd_comm {r : R ↪ Z} {r' : R' ↪ Z} (h : ∀ a a', r a ≠ r' a') (v : Bits R) (v' : Bits R') (y : Bits Z) :
    upd r v (upd r' v' y) = upd r' v' (upd r v y) := by
  refine (upd_eq_iff r').2 ⟨?_, fun q hq => ?_⟩
  · rw [upd_comp_of (fun a a' => h a a'), upd_comp]
  · by_cases h1 : ∃ a, r a = q
    · obtain ⟨a, rfl⟩ := h1; rw [upd_apply, upd_apply]
    · rw [upd_apply_of (fun a ha => h1 ⟨a, ha⟩), upd_apply_of hq, upd_apply_of (fun a ha => h1 ⟨a, ha⟩)]

lemma xorAt_eq_upd {s : ℕ} (d : Fin s ↪ Z) (h : Fin s → Fin 2) (y : Bits Z) : xorAt d h y = upd d (fun t => y (d t) + h t) y := rfl

lemma xorAt_xorAt {s : ℕ} (d : Fin s ↪ Z) (h : Fin s → Fin 2) (y : Bits Z) : xorAt d h (xorAt d h y) = y := by
  rw [xorAt_eq_upd, xorAt_eq_upd, upd_upd]
  refine ((upd_eq_iff d).2 ⟨funext fun t => ?_, fun q hq => rfl⟩).symm
  rw [Function.comp_apply, upd_apply, add_assoc, two_add, add_zero]

/-- Sums over the states that agree with `y` outside the register `r` -/
lemma sum_upd [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R] {M : Type*} [AddCommMonoid M] (r : R ↪ Z) (y : Bits Z)
    (F : Bits Z → M) (hF : ∀ v, F v ≠ 0 → ∀ q, (∀ a, r a ≠ q) → v q = y q) : ∑ v, F v = ∑ w : Bits R, F (upd r w y) := by
  rw [← Finset.sum_filter_of_ne (p := fun v => ∀ q, (∀ a, r a ≠ q) → v q = y q) fun v _ => hF v]
  symm
  refine Finset.sum_nbij' (fun w => upd r w y) (fun v => v ∘ r) (fun w _ => ?_) (fun v _ => mem_univ _) (fun w _ => upd_comp r w y)
    (fun v hv => ?_) (fun w _ => rfl)
  · simp only [mem_filter, mem_univ, true_and]; exact fun q hq => upd_apply_of hq _ _
  · simp only [mem_filter, mem_univ, true_and] at hv
    exact ((upd_eq_iff r).2 ⟨rfl, hv⟩).symm

end Reg

/-! ### Operations that change only some qubits -/

section Only

variable {Z κ : Type*} [Fintype Z] [DecidableEq Z] [Fintype κ] [DecidableEq κ]

/-- The operation `G` changes only the qubits in the set `S`. -/
def Only (S : Set Z) (G : Matrix (Bits Z) (Bits Z) ℂ) : Prop := ∀ y x, G y x ≠ 0 → ∀ q ∉ S, y q = x q

lemma Only.one (S : Set Z) : Only S (1 : Matrix (Bits Z) (Bits Z) ℂ) := fun y x h q _ => by
  by_contra h'; exact h (Matrix.one_apply_ne fun e => h' (e ▸ rfl))

lemma Only.mul {S : Set Z} {G G' : Matrix (Bits Z) (Bits Z) ℂ} (h : Only S G) (h' : Only S G') : Only S (G * G') := fun y x hyx q hq => by
  obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero hyx
  exact (h y v (left_ne_zero_of_mul hv) q hq).trans (h' v x (right_ne_zero_of_mul hv) q hq)

lemma Only.mono {S S' : Set Z} {G : Matrix (Bits Z) (Bits Z) ℂ} (h : Only S G) (hS : S ⊆ S') : Only S' G :=
  fun y x hyx q hq => h y x hyx q fun h' => hq (hS h')

lemma Only.conjTranspose {S : Set Z} {G : Matrix (Bits Z) (Bits Z) ℂ} (h : Only S G) : Only S Gᴴ := fun y x hyx q hq => by
  refine (h x y (fun h' => hyx ?_) q hq).symm
  rw [conjTranspose_apply, h', star_zero]

lemma only_pull (b : κ ↪ Z) (p : (Bits κ → Fin 2) × Ctrl Z) {S : Set Z} (hp : ∀ A t, p.2 = .refl A t → t ∈ S) :
    Only S (Ctrl.pull b p) := by
  obtain ⟨f, u⟩ := p
  cases u with
  | refl A t =>
    intro y x h q hq
    simp only [Ctrl.pull, Ctrl.matrix, of_apply] at h
    exact (ite_ne_right_iff.1 h).1 q fun h' => hq (h' ▸ hp A t rfl)
  | phase φ =>
    intro y x h q _
    simp only [Ctrl.pull, Ctrl.matrix, diagonal_apply] at h
    exact congrFun (ite_ne_right_iff.1 h).1 q

lemma only_prod {S : Set Z} : ∀ l : List (Matrix (Bits Z) (Bits Z) ℂ), (∀ G ∈ l, Only S G) → Only S l.prod
  | [], _ => by simpa using Only.one S
  | G :: l, h => by
    rw [List.prod_cons]
    exact (h G List.mem_cons_self).mul (only_prod l fun G' hG' => h G' (List.mem_cons_of_mem _ hG'))

lemma only_layer (b : κ ↪ Z) (l : List ((Bits κ → Fin 2) × Ctrl Z)) {S : Set Z} (hl : ∀ p ∈ l, ∀ A t, p.2 = .refl A t → t ∈ S) :
    Only S (l.map (Ctrl.pull b)).reverse.prod :=
  only_prod _ fun G hG => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hG)
    exact only_pull b p (hl p hp)

end Only

/-! ### Layers of NOT gates -/

section Not

variable {Z κ : Type*} [Fintype Z] [DecidableEq Z] [Fintype κ] [DecidableEq κ] {m s r w : ℕ} {g : ℝ}

/-- **A layer of NOT gates** on the qubits `d t`, controlled by the functions `f t` of the register `b`. The row `y` of a product is the row
of the second factor at the state in which the targets are flipped. -/
lemma exists_notRow {F : Set (Bits κ → Fin 2)} (h : Avail m F g r w) (b : κ ↪ Z) (d : Fin s ↪ Z) (hbd : ∀ a t, b a ≠ d t)
    (f : Fin s → Bits κ → Fin 2) (hf : ∀ t, f t ∈ F) :
    ∃ K : Matrix (Bits Z) (Bits Z) ℂ, Exact m K 0 (2 * g + 3 * s) (r + w) ∧ Only (Set.range d) K ∧
      ∀ {X : Type*} (B : Matrix (Bits Z) X ℂ) (y : Bits Z) (z : X), (K * B) y z = B (xorAt d (fun t => f t (y ∘ b)) y) z := by
  obtain ⟨K, h1, h2⟩ := exact_notLayer (X := Bits Z) h b d hbd f hf
  have h3 : K = basis fun y => xorAt d (fun t => f t (y ∘ b)) y := by
    have h4 := h2 id; rwa [basis_id, Matrix.mul_one] at h4
  have hb (y : Bits Z) : xorAt d (fun t => f t (y ∘ b)) y ∘ b = y ∘ b := by
    rw [xorAt_eq_upd]; exact upd_comp_of (fun a a' => (hbd a' a).symm) _ _
  have hinv (y : Bits Z) : xorAt d (fun t => f t (xorAt d (fun t => f t (y ∘ b)) y ∘ b)) (xorAt d (fun t => f t (y ∘ b)) y) = y := by
    rw [hb, xorAt_xorAt]
  refine ⟨K, h1, fun y x hyx q hq => ?_, fun B y z => ?_⟩
  · rw [h3, basis, of_apply] at hyx
    have h5 : y = xorAt d (fun t => f t (x ∘ b)) x := by by_contra h'; exact hyx (ite_eq_right h')
    rw [h5, xorAt_eq_upd, upd_apply_of fun a ha => hq ⟨a, ha⟩]
  · rw [h3, basis_mul_apply hinv]

end Not

/-! ### Layers of controlled gates on several qubits -/

section H

variable {Z κ : Type*} [Fintype Z] [DecidableEq Z] [Fintype κ] [DecidableEq κ] {m s r w : ℕ} {g : ℝ}

/-- The layer of gates `A` on the qubits `d t`, controlled by the functions `f t` of the register `b` -/
def hLayer (A : unitaryGroup (Fin 2) ℂ) (b : κ ↪ Z) (d : Fin s ↪ Z) (f : Fin s → Bits κ → Fin 2) : Matrix (Bits Z) (Bits Z) ℂ :=
  (((List.finRange s).map fun t => (f t, Ctrl.refl A (d t))).map (Ctrl.pull b)).reverse.prod

variable {A : unitaryGroup (Fin 2) ℂ} {b : κ ↪ Z} {d : Fin s ↪ Z} {f : Fin s → Bits κ → Fin 2}

lemma hLayer_apply (hbd : ∀ a t, b a ≠ d t) (x y : Bits Z) :
    hLayer A b d f x y = if ∀ q, (∀ t, d t ≠ q) → x q = y q then ∏ t, cond A (f t (y ∘ b)) (x (d t)) (y (d t)) else 0 := by
  rw [hLayer, List.map_map]
  refine (prod_targets d (fun t => Ctrl.pull b (f t, Ctrl.refl A (d t))) (fun y t => .of fun a a' => cond A (f t (y ∘ b)) a a')
    (fun y t a => ?_) (fun t x y => rfl) (List.nodup_finRange s) x y).trans ?_
  · rw [show Function.update y (d t) a ∘ b = y ∘ b from funext fun a' => Function.update_of_ne (hbd a' t) _ _]
  · simp only [List.mem_finRange, true_imp_iff, of_apply]
    rw [← Fin.prod_univ_def]

lemma only_hLayer : Only (Set.range d) (hLayer A b d f) :=
  only_layer b _ fun p hp A' t ht => by
    obtain ⟨t', -, rfl⟩ := List.mem_map.1 hp
    cases ht; exact ⟨t', rfl⟩

lemma exact_hLayer {F : Set (Bits κ → Fin 2)} (h : Avail m F g r w) (hbd : ∀ a t, b a ≠ d t) (hf : ∀ t, f t ∈ F) :
    Exact m (hLayer A b d f) 0 (2 * g + 3 * s) (r + w) := by
  have h1 := h.layer b ((List.finRange s).map fun t => (f t, Ctrl.refl A (d t))) (by
    simp only [List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun t => ⟨hf t, fun a => hbd a t⟩)
  rwa [List.length_map, List.length_finRange] at h1

/-- The row `y` of a product with the layer -/
lemma hLayer_row (hbd : ∀ a t, b a ≠ d t) {X : Type*} (B : Matrix (Bits Z) X ℂ) (y : Bits Z) (z : X) :
    (hLayer A b d f * B) y z = ∑ v : Bits (Fin s), (∏ t, cond A (f t (y ∘ b)) (y (d t)) (v t)) * B (upd d v y) z := by
  rw [Matrix.mul_apply]
  refine (sum_upd d y _ fun v hv => ?_).trans (Finset.sum_congr rfl fun v _ => ?_)
  · by_contra h
    rw [hLayer_apply hbd, ite_eq_right (fun h' => h fun q hq => (h' q hq).symm), zero_mul] at hv
    exact hv rfl
  · rw [hLayer_apply hbd, ite_eq_left (fun q hq => (upd_apply_of hq v y).symm), upd_comp_of (fun t a' => (hbd a' t).symm)]
    simp only [upd_apply]

end H

/-! ### Layers of controlled phases -/

section Phase

variable {Z κ : Type*} [Fintype Z] [DecidableEq Z] [Fintype κ] [DecidableEq κ] {m r w : ℕ} {g : ℝ}

/-- Phases `φ` that are controlled by functions of the register `b` -/
def phLayer (b : κ ↪ Z) (l : List ((Bits κ → Fin 2) × ℝ)) : Matrix (Bits Z) (Bits Z) ℂ :=
  ((l.map fun p => (p.1, Ctrl.phase p.2)).map (Ctrl.pull b)).reverse.prod

lemma phLayer_row (b : κ ↪ Z) (l : List ((Bits κ → Fin 2) × ℝ)) {X : Type*} (B : Matrix (Bits Z) X ℂ) (y : Bits Z) (z : X) :
    (phLayer b l * B) y z = Complex.exp (((l.map fun p => ((p.1 (y ∘ b)).val : ℝ) * p.2).sum : ℝ) * Complex.I) * B y z := by
  rw [phLayer, prod_phases, diagonal_mul]

lemma only_phLayer (b : κ ↪ Z) (l : List ((Bits κ → Fin 2) × ℝ)) (S : Set Z) : Only S (phLayer b l) :=
  only_layer b _ fun p hp A t ht => by
    obtain ⟨p', -, rfl⟩ := List.mem_map.1 hp
    cases ht

lemma exact_phLayer {F : Set (Bits κ → Fin 2)} (h : Avail m F g r w) (b : κ ↪ Z) (l : List ((Bits κ → Fin 2) × ℝ)) (hl : ∀ p ∈ l, p.1 ∈ F) :
    Exact m (phLayer b l) 0 (2 * g + 3 * l.length) (r + w) := by
  have h1 := h.layer b (l.map fun p => (p.1, Ctrl.phase p.2)) (by
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun p hp => ⟨hl p hp, trivial⟩)
  rwa [List.length_map] at h1

end Phase

/-! ### The preparation of a one-hot register -/

section OneHot

variable {Z δ K : Type*} [Fintype Z] [DecidableEq Z] [Fintype δ] [DecidableEq δ] [Fintype K] [DecidableEq K] {m D : ℕ}

lemma only_chainU (d : δ ↪ Z) (o : Fin D ↪ Z) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ) :
    ∀ t, Only (Set.range o) (chainU d o hdo key A t)
  | 0 => Only.one _
  | t + 1 => by
    rw [chainU]
    refine Only.mul ?_ (only_chainU d o hdo key A t)
    split_ifs with h
    · intro y x hyx q hq
      rw [chainLayer_apply] at hyx
      exact ((ite_ne_right_iff.1 hyx).1 q fun h' => hq (h' ▸ ⟨_, rfl⟩)).symm
    · exact Only.one _

/-- **The preparation of a one-hot register**, with its effect on the rows of a product. The register `o` must be `0` in the
states of the second factor. -/
theorem exists_oneHotRow (d : δ ↪ Z) (o : Fin D ↪ Z) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) {k₀ : ℕ}
    (hkey : Comp (wires δ) k₀ (Set.range fun κ x => if key x = κ then 1 else 0)) (v : K → Fin D → ℝ) (hv : ∀ κ, ∑ c, v κ c ^ 2 ≤ 1) :
    ∃ U : Matrix (Bits Z) (Bits Z) ℂ, Exact m U 0 (D * (2 * (1 + 6 * (k₀ + (D + 1) * 2 + Fintype.card K)) + 3 * Fintype.card K))
      (2 + (k₀ + (D + 1) * 2 + Fintype.card K)) ∧ Only (Set.range o) U ∧
      ∀ {X : Type*} (B : Matrix (Bits Z) X ℂ) (z : X), (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
        ((∑ c, if y ∘ o = oh c then (v (key (y ∘ d)) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key (y ∘ d)) c ^ 2) : ℂ) else 0) *
          B (upd o 0 y) z := by
  choose A hA using fun κ t => exists_angles (v κ) (hv κ) t
  refine ⟨chainU d o hdo key A D, exact_chainU d o hdo key A hkey D, only_chainU d o hdo key A D, fun B z hB y => ?_⟩
  have hd : upd o 0 y ∘ d = y ∘ d := upd_comp_of (fun a a' => (hdo a' a).symm) _ _
  rw [Matrix.mul_apply, Finset.sum_eq_single (upd o 0 y)]
  · rw [chainU_apply d o hdo key A v hA D le_rfl _ y (upd_comp o 0 y), ampT_full, hd,
      ite_eq_left fun q hq => (upd_apply_of hq 0 y).symm]
  · intro x _ hx
    by_cases h : x ∘ o = 0
    · rw [chainU_apply d o hdo key A v hA D le_rfl x y h, ite_eq_right, zero_mul]
      intro h'
      exact hx ((upd_eq_iff o).2 ⟨h, fun q hq => (h' q hq).symm⟩)
    · rw [show B x z = 0 by by_contra h'; exact h (hB x h'), mul_zero]
  · simp

end OneHot

/-! ### Operations that do not change the coins -/

section Blocks

variable {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ]

lemma eq_blocks {K : Matrix (Bits (ι ⊕ Γ)) (Bits (ι ⊕ Γ)) ℂ} (h : Only (Set.range Sum.inl) K) :
    K = blocks fun c x y => K (Sum.elim x c) (Sum.elim y c) := by
  ext x y
  simp only [blocks, of_apply]
  split_ifs with h1
  · rw [Sum.elim_comp_inl_inr, ← h1, Sum.elim_comp_inl_inr]
  · by_contra h2
    exact h1 (funext fun a => h x y h2 (.inr a) fun ⟨a', ha'⟩ => Sum.inl_ne_inr ha')

end Blocks

end Jacobi
