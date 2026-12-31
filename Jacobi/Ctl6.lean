import Jacobi.Lay6

/-!
# Layers whose controls are computable functions of all qubits

The controls of each layer are functions on all qubits that do not depend on the targets of the layer. We compute them from the
wires of all qubits, and restrict the computation to the qubits outside the targets.
-/

open Matrix Finset

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {Z R : Type*} [Fintype Z] [DecidableEq Z] [Fintype R] [DecidableEq R]

/-! ### The qubits outside a register -/

section Out

/-- The qubits outside the register `r` -/
abbrev Out (r : R ↪ Z) := {q : Z // q ∉ Set.range r}

/-- The embedding of the qubits outside `r` -/
def outE (r : R ↪ Z) : Out r ↪ Z := Function.Embedding.subtype _

/-- A state of the qubits outside `r`, with `0` on `r` -/
def ext0 (r : R ↪ Z) (x : Bits (Out r)) : Bits Z := fun q => if h : q ∈ Set.range r then 0 else x ⟨q, h⟩

lemma outE_ne (r : R ↪ Z) (a : Out r) (t : R) : outE r a ≠ r t := fun h => a.2 ⟨t, h.symm⟩

lemma ext0_comp (r : R ↪ Z) (y : Bits Z) : ext0 r (y ∘ outE r) = upd r 0 y := by
  funext q
  by_cases h : q ∈ Set.range r
  · obtain ⟨a, rfl⟩ := h
    rw [upd_apply]; simp [ext0]
  · rw [upd_apply_of fun a ha => h ⟨a, ha⟩]; simp [ext0, h, outE]

/-- Computations on all qubits give computations on the qubits outside `r`. -/
lemma Comp.out (r : R ↪ Z) {k : ℕ} {G : Set (Bits Z → Fin 2)} (h : Comp (wires Z) k G) :
    Comp (wires (Out r)) k ((· ∘ ext0 r) '' G) := by
  refine (h.comp (ext0 r)).mono ?_ le_rfl subset_rfl
  rintro _ ⟨f, (⟨q, rfl⟩ | hf), rfl⟩
  · by_cases hq : q ∈ Set.range r
    · exact .inr (.inl (funext fun x => by simp [ext0, hq]))
    · exact .inl ⟨⟨q, hq⟩, funext fun x => by simp [ext0, hq]⟩
  · rcases hf with rfl | hf
    · exact .inr (.inl rfl)
    · rw [Set.mem_singleton_iff.1 hf]; exact .inr (.inr rfl)

lemma image_range_comp {Y ι' : Type*} (F : ι' → Bits Z → Fin 2) (π : Y → Bits Z) :
    (· ∘ π) '' Set.range F = Set.range fun t => F t ∘ π := by
  rw [← Set.range_comp]; rfl

end Out

variable {s m k : ℕ}

/-! ### Layers of controlled NOT gates -/

/-- **A layer of controlled NOT gates** on the register `d`, controlled by the functions `F t` -/
theorem exists_xor (d : Fin s ↪ Z) (F : Fin s → Bits Z → Fin 2) (hF : ∀ t v y, F t (upd d v y) = F t y)
    (hc : Comp (wires Z) k (Set.range F)) :
    ∃ K : Matrix (Bits Z) (Bits Z) ℂ, Exact m K 0 (2 * (1 + 6 * k) + 3 * s : ℕ) (2 + k) ∧ Only (Set.range d) K ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (K * B) y z = B (xorAt d (fun t => F t y) y) z := by
  have h := Avail.of_comp (m := m) (hc.out d)
  rw [image_range_comp] at h
  obtain ⟨K, h1, h2, h3⟩ := exists_notRow h (outE d) d (outE_ne d) (fun t => F t ∘ ext0 d) (fun t => ⟨t, rfl⟩)
  refine ⟨K, by push_cast; simpa using h1, h2, fun B y z => ?_⟩
  rw [h3]
  simp only [Function.comp_apply, ext0_comp, hF]

lemma xorAt_zero (d : Fin s ↪ Z) (y : Bits Z) : xorAt d (fun _ => 0) y = y := by
  rw [xorAt_eq_upd]; simp only [add_zero]; exact upd_self d y

/-! ### Layers of controlled Hadamard gates -/

section Had

variable {A : unitaryGroup (Fin 2) ℂ}

/-- The property of the Hadamard gate -/
def IsHad (A : unitaryGroup (Fin 2) ℂ) : Prop := ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)

lemma star_cond (hA : IsHad A) (e a a' : Fin 2) : star (cond A e a' a) = cond A e a a' := by
  rcases two e with rfl | rfl
  · rw [cond_zero, cond_zero]; by_cases h : a = a' <;> simp [h, eq_comm]
  · rw [hA, hA, Complex.star_def, Complex.conj_ofReal]; congr 2; exact propext ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

/-- **A layer of controlled Hadamard gates** on the register `d`, controlled by the functions `F t` -/
theorem exists_had (hA : IsHad A) (d : Fin s ↪ Z) (F : Fin s → Bits Z → Fin 2) (hF : ∀ t v y, F t (upd d v y) = F t y)
    (hc : Comp (wires Z) k (Set.range F)) :
    ∃ K : Matrix (Bits Z) (Bits Z) ℂ, Exact m K 0 (2 * (1 + 6 * k) + 3 * s : ℕ) (2 + k) ∧ Only (Set.range d) K ∧ Kᴴ = K ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z,
        (K * B) y z = ∑ v : Bits (Fin s), (∏ t, cond A (F t y) (y (d t)) (v t)) * B (upd d v y) z := by
  have h := Avail.of_comp (m := m) (hc.out d)
  rw [image_range_comp] at h
  have hf (y : Bits Z) (t : Fin s) : (F t ∘ ext0 d) (y ∘ outE d) = F t y := by simp only [Function.comp_apply, ext0_comp, hF]
  refine ⟨hLayer A (outE d) d fun t => F t ∘ ext0 d, ?_, only_hLayer, ?_, fun B y z => ?_⟩
  · have := exact_hLayer (m := m) (A := A) h (outE_ne d) (f := fun t => F t ∘ ext0 d) fun t => ⟨t, rfl⟩
    push_cast; simpa using this
  · ext x y
    rw [conjTranspose_apply, hLayer_apply (outE_ne d), hLayer_apply (outE_ne d)]
    by_cases h1 : ∀ q, (∀ t, d t ≠ q) → y q = x q
    · have h2 : ∀ q, (∀ t, d t ≠ q) → x q = y q := fun q hq => (h1 q hq).symm
      have h3 : x ∘ outE d = y ∘ outE d := funext fun a => h2 _ fun t ht => outE_ne d a t ht.symm
      rw [ite_eq_left h1, ite_eq_left h2, star_prod, h3]
      exact prod_congr rfl fun t _ => star_cond hA _ _ _
    · have h2 : ¬∀ q, (∀ t, d t ≠ q) → x q = y q := fun h' => h1 fun q hq => (h' q hq).symm
      rw [ite_eq_right h1, ite_eq_right h2, star_zero]
  · rw [hLayer_row (outE_ne d)]
    simp only [hf]

/-- A layer whose controls are `0` does nothing. -/
lemma sum_had_zero (d : Fin s ↪ Z) (B : Matrix (Bits Z) (Bits Z) ℂ) (y z : Bits Z) :
    ∑ v : Bits (Fin s), (∏ t, cond A 0 (y (d t)) (v t)) * B (upd d v y) z = B y z := by
  rw [Finset.sum_eq_single (y ∘ d)]
  · rw [upd_self, prod_eq_one fun t _ => by rw [cond_zero]; simp, one_mul]
  · intro v _ hv
    obtain ⟨t, ht⟩ := Function.ne_iff.1 hv
    rw [prod_eq_zero (mem_univ t) (by rw [cond_zero]; exact ite_eq_right (fun h => ht (h.symm))), zero_mul]
  · simp

end Had

/-! ### Layers of controlled signs -/

lemma sign_row (F : Fin s → Bits Z → Fin 2) (B : Matrix (Bits Z) (Bits Z) ℂ) (y z : Bits Z) :
    (phLayer (.refl Z) ((List.finRange s).map fun t => (F t, Real.pi)) * B) y z = (-1) ^ (∑ t, (F t y : ℕ)) * B y z := by
  rw [phLayer_row]
  congr 1
  simp only [List.map_map]
  rw [← Fin.sum_univ_def]
  simp only [Function.comp_apply, Function.Embedding.coe_refl, Function.comp_id]
  rw [← Finset.sum_mul]
  have e : ((∑ t, ((F t y : ℕ) : ℝ)) * Real.pi : ℝ) = ((∑ t, (F t y : ℕ) : ℕ) : ℝ) * Real.pi := by push_cast; rfl
  rw [e, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc, Complex.exp_natCast_mul, Complex.exp_pi_mul_I]

/-- **A layer of controlled signs** `-1`, controlled by the functions `F t` -/
theorem exists_sign (F : Fin s → Bits Z → Fin 2) (hc : Comp (wires Z) k (Set.range F)) :
    ∃ K : Matrix (Bits Z) (Bits Z) ℂ, Exact m K 0 (2 * (1 + 6 * k) + 3 * s : ℕ) (2 + k) ∧ (∀ S, Only S K) ∧ Kᴴ = K ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (K * B) y z = (-1) ^ (∑ t, (F t y : ℕ)) * B y z := by
  set l := (List.finRange s).map fun t => (F t, Real.pi)
  have h := exact_phLayer (m := m) (Avail.of_comp (m := m) hc) (.refl Z) l (by
    simp only [l, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun t => ⟨t, rfl⟩)
  refine ⟨phLayer (.refl Z) l, by simpa [l] using h, fun S => only_phLayer _ _ S, ?_, sign_row F⟩
  have hdiag : phLayer (.refl Z) l = diagonal fun y => (-1) ^ (∑ t, (F t y : ℕ)) := by
    ext x y
    have := sign_row F (1 : Matrix (Bits Z) (Bits Z) ℂ) x y
    rw [Matrix.mul_one] at this
    rw [this, diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [hdiag, diagonal_conjTranspose]
  congr 1
  funext y
  simp

/-! ### One-hot registers -/

section OneHot

variable {D : ℕ} {K : Type*} [Fintype K] [DecidableEq K]

/-- **The preparation of a one-hot register** `o`, keyed by a computable function `key` of the other qubits -/
theorem exists_oh (o : Fin D ↪ Z) (key : Bits Z → K) (hkey : ∀ v y, key (upd o v y) = key y)
    (hk : Comp (wires Z) k (Set.range fun κ y => if key y = κ then 1 else 0)) (v : K → Fin D → ℝ) (hv : ∀ κ, ∑ c, v κ c ^ 2 ≤ 1) :
    ∃ U : Matrix (Bits Z) (Bits Z) ℂ, Exact m U 0 (D * (2 * (1 + 6 * (k + (D + 1) * 2 + Fintype.card K)) + 3 * Fintype.card K) : ℕ)
      (2 + (k + (D + 1) * 2 + Fintype.card K)) ∧ Only (Set.range o) U ∧
      (∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z, (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
        ((∑ c, if y ∘ o = oh c then (v (key y) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) else 0) *
          B (upd o 0 y) z) ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z (y : Bits Z), y ∘ o = 0 → (Uᴴ * B) y z =
        (∑ c, (v (key y) c : ℂ) * B (upd o (oh c) y) z) + (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) * B y z := by
  have hk' : Comp (wires (Out o)) k (Set.range fun κ x => if (key ∘ ext0 o) x = κ then 1 else 0) := by
    have := hk.out o
    rwa [image_range_comp] at this
  have hkey' (y : Bits Z) : (key ∘ ext0 o) (y ∘ outE o) = key y := by rw [Function.comp_apply, ext0_comp, hkey]
  obtain ⟨U, h1, h2, h3⟩ := exists_oneHotRow (m := m) (outE o) o (outE_ne o) (key ∘ ext0 o) hk' v hv
  have hrow : ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z, (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
      ((∑ c, if y ∘ o = oh c then (v (key y) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) else 0) *
        B (upd o 0 y) z := by
    intro B z hB y
    rw [h3 B z hB y, hkey']
  refine ⟨U, by push_cast; exact h1, h2, hrow, fun B z y hy => ?_⟩
  -- the column `y` of `U`
  have hcol (x : Bits Z) : U x y = ((∑ c, if x ∘ o = oh c then (v (key x) c : ℂ) else 0) +
      if x ∘ o = 0 then (√(1 - ∑ c, v (key x) c ^ 2) : ℂ) else 0) * if upd o 0 x = y then 1 else 0 := by
    have := hrow (1 : Matrix (Bits Z) (Bits Z) ℂ) y (fun x hx => by
      rw [Matrix.one_apply] at hx; rw [show x = y by by_contra h; exact hx (ite_eq_right h)]; exact hy) x
    rwa [Matrix.mul_one, Matrix.one_apply] at this
  have hy' : upd o 0 y = y := by rw [← hy, upd_self]
  rw [Matrix.mul_apply]
  simp only [conjTranspose_apply]
  rw [sum_upd o y _ fun x hx q hq => ?_]
  · simp only [hcol, upd_upd, hy', ite_true, mul_one, upd_comp, hkey]
    simp only [star_add, star_sum, star_ite, star_zero, Complex.star_def, Complex.conj_ofReal, add_mul, sum_mul, sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine sum_congr rfl fun c _ => ?_
      simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp
    · simp only [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp [hy']
  · rw [hcol] at hx
    have h4 : upd o 0 x = y := by by_contra h; apply hx; rw [ite_eq_right h, mul_zero, star_zero, zero_mul]
    rw [← h4, upd_apply_of hq]

end OneHot

end Jacobi

/-! ### Registers indexed by finite types -/

namespace Jacobi

variable {Z : Type*} [Fintype Z] [DecidableEq Z] {T : Type*} [Fintype T] [DecidableEq T] {m k : ℕ}

/-- The register `d` with its index set numbered -/
def numE (d : T ↪ Z) : Fin (Fintype.card T) ↪ Z := (Fintype.equivFin T).symm.toEmbedding.trans d

lemma range_numE (d : T ↪ Z) : Set.range (numE d) = Set.range d := by
  ext q; constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨t, rfl⟩; exact ⟨Fintype.equivFin T t, by simp [numE]⟩

lemma upd_numE (d : T ↪ Z) (v : Bits (Fin (Fintype.card T))) (y : Bits Z) : upd (numE d) v y = upd d (v ∘ Fintype.equivFin T) y := by
  refine ((upd_eq_iff (numE d)).2 ⟨funext fun t => ?_, fun q hq => upd_apply_of (r := d) (q := q)
    (fun a ha => hq (Fintype.equivFin T a) (by simp [numE, ha])) (v ∘ Fintype.equivFin T) y⟩).symm
  simp [numE, upd_apply]

/-- **A layer of controlled NOT gates** on a register indexed by a finite type -/
theorem exists_xorT (d : T ↪ Z) (F : T → Bits Z → Fin 2) (hF : ∀ t v y, F t (upd d v y) = F t y)
    (hc : Comp (wires Z) k (Set.range F)) :
    ∃ K : Matrix (Bits Z) (Bits Z) ℂ, Exact m K 0 (2 * (1 + 6 * k) + 3 * Fintype.card T : ℕ) (2 + k) ∧ Only (Set.range d) K ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) y z, (K * B) y z = B (upd d (fun t => y (d t) + F t y) y) z := by
  set e := Fintype.equivFin T
  obtain ⟨K, h1, h2, h3⟩ := exists_xor (m := m) (numE d) (fun t => F (e.symm t)) (fun t v y => by rw [upd_numE, hF])
    (hc.mono subset_rfl le_rfl (Set.range_subset_iff.2 fun t => ⟨_, rfl⟩))
  refine ⟨K, h1, range_numE d ▸ h2, fun B y z => ?_⟩
  rw [h3, xorAt_eq_upd, upd_numE]
  congr 2
  funext t
  simp [numE, e]

/-- The one-hot state of the index `t` -/
abbrev ohT (t : T) : Bits T := Pi.single t 1

lemma oh_comp_equiv (c : Fin (Fintype.card T)) : oh c ∘ Fintype.equivFin T = ohT ((Fintype.equivFin T).symm c) := by
  funext t
  simp only [Function.comp_apply, oh, ohT, Pi.single_apply, Equiv.eq_symm_apply]

lemma comp_numE (d : T ↪ Z) (y : Bits Z) : y ∘ numE d = (y ∘ d) ∘ (Fintype.equivFin T).symm := rfl

section OneHotT

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- **The preparation of a one-hot register** indexed by a finite type -/
theorem exists_ohT (o : T ↪ Z) (key : Bits Z → K) (hkey : ∀ v y, key (upd o v y) = key y)
    (hk : Comp (wires Z) k (Set.range fun κ y => if key y = κ then 1 else 0)) (v : K → T → ℝ) (hv : ∀ κ, ∑ c, v κ c ^ 2 ≤ 1) :
    ∃ U : Matrix (Bits Z) (Bits Z) ℂ, Exact m U 0 (Fintype.card T * (2 * (1 + 6 * (k + (Fintype.card T + 1) * 2 + Fintype.card K)) +
        3 * Fintype.card K) : ℕ) (2 + (k + (Fintype.card T + 1) * 2 + Fintype.card K)) ∧ Only (Set.range o) U ∧
      (∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z, (∀ x, B x z ≠ 0 → x ∘ o = 0) → ∀ y, (U * B) y z =
        ((∑ c, if y ∘ o = ohT c then (v (key y) c : ℂ) else 0) + if y ∘ o = 0 then (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) else 0) *
          B (upd o 0 y) z) ∧
      ∀ (B : Matrix (Bits Z) (Bits Z) ℂ) z (y : Bits Z), y ∘ o = 0 → (Uᴴ * B) y z =
        (∑ c, (v (key y) c : ℂ) * B (upd o (ohT c) y) z) + (√(1 - ∑ c, v (key y) c ^ 2) : ℂ) * B y z := by
  have hs (f : T → ℝ) : ∑ c, f ((Fintype.equivFin T).symm c) = ∑ t, f t := (Fintype.equivFin T).symm.sum_comp f
  have hz (y : Bits Z) : y ∘ numE o = 0 ↔ y ∘ o = 0 := by
    rw [comp_numE]; constructor
    · intro h; funext t; simpa using congrFun h (Fintype.equivFin T t)
    · intro h; rw [h]; rfl
  have hoh (y : Bits Z) (c : Fin (Fintype.card T)) : y ∘ numE o = oh c ↔ y ∘ o = ohT ((Fintype.equivFin T).symm c) := by
    rw [← oh_comp_equiv, comp_numE]; constructor
    · intro h; funext t; simpa using congrFun h (Fintype.equivFin T t)
    · intro h; rw [h]; funext c'; simp
  obtain ⟨U, h1, h2, h3, h4⟩ := exists_oh (m := m) (numE o) key (fun v y => by rw [upd_numE, hkey]) hk
    (fun κ c => v κ ((Fintype.equivFin T).symm c)) (fun κ => by rw [hs (fun t => v κ t ^ 2)]; exact hv κ)
  refine ⟨U, h1, range_numE o ▸ h2, fun B z hB y => ?_, fun B z y hy => ?_⟩
  · rw [h3 B z (fun x hx => (hz x).2 (hB x hx)) y, upd_numE]
    simp only [hoh, hz, hs (fun t => v (key y) t ^ 2)]
    congr 2
    exact (Fintype.equivFin T).symm.sum_comp fun t => if y ∘ o = ohT t then (v (key y) t : ℂ) else 0
  · rw [h4 B z y ((hz y).2 hy), hs (fun t => v (key y) t ^ 2)]
    congr 1
    refine (Finset.sum_congr rfl fun c _ => ?_).trans ((Fintype.equivFin T).symm.sum_comp fun t => (v (key y) t : ℂ) * B (upd o (ohT t) y) z)
    rw [upd_numE, oh_comp_equiv]

end OneHotT

end Jacobi
