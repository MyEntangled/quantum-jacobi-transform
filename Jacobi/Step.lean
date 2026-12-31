import Jacobi.Chains

open Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {ι ι' κ τ Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
  [Fintype Γ] [DecidableEq Γ]

/-! ### Layers of reflections and layers of phases -/

/-- The reflection `A X A†` if `e = 1`, and the identity if `e = 0` -/
def cond (A : unitaryGroup (Fin 2) ℂ) (e a a' : Fin 2) : ℂ := ∑ b, A.1 a (b + e) * star (A.1 a' b)

/-- Reflections on the qubits `d t` that are controlled by the functions `f t` -/
def refls (A : unitaryGroup (Fin 2) ℂ) (d : τ ↪ ι) (f : τ → Bits (κ ⊕ Γ) → Fin 2) : List ((Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι) :=
  Finset.univ.toList.map fun t => (f t, .refl A (d t))

lemma layer_refls {b : κ ↪ ι} {d : τ ↪ ι} (hb : ∀ a t, b a ≠ d t) (A : unitaryGroup (Fin 2) ℂ) (f : τ → Bits (κ ⊕ Γ) → Fin 2) (c : Bits Γ) (x y : Bits ι) :
    layer b (refls A d f) c x y = if ∀ q, (∀ t, d t ≠ q) → x q = y q then ∏ t, cond A (f t (Sum.elim (y ∘ b) c)) (x (d t)) (y (d t)) else 0 := by
  rw [layer, refls, List.map_map]
  refine (prod_targets d (fun t => Ctrl.pull b (fun y => f t (Sum.elim y c), .refl A (d t))) (fun y t => .of fun a a' => cond A (f t (Sum.elim (y ∘ b) c)) a a')
    (fun y t a => ?_) (fun t x y => rfl) (Finset.nodup_toList _) x y).trans ?_
  · rw [show Function.update y (d t) a ∘ b = y ∘ b from funext fun a' => Function.update_of_ne (hb a' t) _ _]
  · simp only [Finset.mem_toList, Finset.mem_univ, true_imp_iff, Finset.prod_map_toList]; rfl

/-- Phases that are controlled by functions -/
def phases (l : List ((Bits (κ ⊕ Γ) → Fin 2) × ℝ)) : List ((Bits (κ ⊕ Γ) → Fin 2) × Ctrl ι) := l.map fun p => (p.1, .phase p.2)

lemma layer_phases (b : κ ↪ ι) (c : Bits Γ) : ∀ l : List ((Bits (κ ⊕ Γ) → Fin 2) × ℝ),
    layer b (phases l) c = diagonal fun x : Bits ι => Complex.exp (((l.map fun p => ((p.1 (Sum.elim (x ∘ b) c)).val : ℝ) * p.2).sum : ℝ) * Complex.I)
  | [] => by simp [layer, phases]
  | p :: l => by
    have h1 : layer b (phases (p :: l)) c = layer b (phases l) c * Ctrl.pull b (fun y => p.1 (Sum.elim y c), .phase p.2) := by
      rw [layer, phases, List.map_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]; rfl
    rw [h1, layer_phases b c l, Ctrl.pull, Ctrl.matrix, diagonal_mul_diagonal]
    congr 1; funext x
    rw [List.map_cons, List.sum_cons]
    generalize p.1 (Sum.elim (x ∘ b) c) = a
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simp
    · rw [ite_eq_left rfl, show ((1 : Fin 2).val : ℝ) = 1 from Nat.cast_one, one_mul, ← Complex.exp_add]
      congr 1; push_cast; ring

lemma cond_one (e a a' : Fin 2) : cond 1 e a a' = if a = a' + e then 1 else 0 := by simp [cond, Matrix.one_apply]

lemma cond_zero (A : unitaryGroup (Fin 2) ℂ) (a a' : Fin 2) : cond A 0 a a' = if a = a' then 1 else 0 := by
  have h := congrFun (congrFun (mem_unitaryGroup_iff.1 A.2) a) a'
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa only [cond, add_zero, star_apply] using h

/-- A layer of NOT gates takes basis states to basis states. -/
lemma mul_layer_not {δ : Type*} {b : κ ↪ ι} {d : τ ↪ ι} (hb : ∀ a t, b a ≠ d t) (f : τ → Bits (κ ⊕ Γ) → Fin 2) (c : Bits Γ) {y y' : Bits ι}
    (h1 : ∀ q, (∀ t, d t ≠ q) → y' q = y q) (h2 : ∀ t, y' (d t) = y (d t) + f t (Sum.elim (y ∘ b) c)) (M : Matrix δ (Bits ι) ℂ) (v : δ) :
    (M * layer b (refls 1 d f) c) v y = M v y' := by
  have h3 (z : Bits ι) : layer b (refls 1 d f) c z y = if z = y' then 1 else 0 := by
    rw [layer_refls hb]
    simp only [cond_one, Fintype.prod_boole, ← ite_and]
    refine if_congr ?_ rfl rfl
    rw [eq_iff_of_embedding d, funext_iff]
    exact and_congr (forall₂_congr fun q hq => by rw [h1 q hq]) (forall_congr' fun t => by rw [← h2]; rfl)
  simp [Matrix.mul_apply, h3]

/-- **One step of the circuit** for a fixed state `c` of the coins. The register `ι` holds the state for the Fourier transform `U`. -/
def oneStep (A : unitaryGroup (Fin 2) ℂ) (U : Matrix (Bits ι) (Bits ι) ℂ) (f₁ f₆ : ι' → Bits (ι ⊕ Γ) → Fin 2) (f₂ f₄ : ι → Bits (ι' ⊕ Γ) → Fin 2)
    (l₃ : List ((Bits (ι ⊕ Γ) → Fin 2) × ℝ)) (l₅ : List ((Bits ((ι ⊕ ι') ⊕ Γ) → Fin 2) × ℝ)) (c : Bits Γ) : Matrix (Bits (ι ⊕ ι')) (Bits (ι ⊕ ι')) ℂ :=
  layer .inl (refls A .inr f₆) c * (layer (.refl _) (phases l₅) c * (layer .inr (refls A .inl f₄) c * (onQubits .inl U *
    (layer .inl (phases l₃) c * (layer .inr (refls 1 .inl f₂) c * layer .inl (refls 1 .inr f₁) c)))))

/-- The entries of one step. The register `ι'` starts and ends in the state `0`, and it is in the state `J` in between. -/
lemma oneStep_apply (A : unitaryGroup (Fin 2) ℂ) (U : Matrix (Bits ι) (Bits ι) ℂ) (f₁ f₆ : ι' → Bits (ι ⊕ Γ) → Fin 2) (f₂ f₄ : ι → Bits (ι' ⊕ Γ) → Fin 2)
    (l₃ : List ((Bits (ι ⊕ Γ) → Fin 2) × ℝ)) (l₅ : List ((Bits ((ι ⊕ ι') ⊕ Γ) → Fin 2) × ℝ)) (c : Bits Γ) (x y : Bits ι) {J : Bits ι'} {z : Bits ι}
    (hJ : ∀ t, J t = f₁ t (Sum.elim y c)) (hz : ∀ t, z t = y t + f₂ t (Sum.elim J c)) :
    oneStep A U f₁ f₆ f₂ f₄ l₃ l₅ c (Sum.elim x 0) (Sum.elim y 0) =
    (∏ t, cond A (f₆ t (Sum.elim x c)) 0 (J t)) *
      Complex.exp (((l₅.map fun p => ((p.1 (Sum.elim (Sum.elim x J) c)).val : ℝ) * p.2).sum : ℝ) * Complex.I) *
      (∑ w, (∏ t, cond A (f₄ t (Sum.elim J c)) (x t) (w t)) * U w z) *
      Complex.exp (((l₃.map fun p => ((p.1 (Sum.elim z c)).val : ℝ) * p.2).sum : ℝ) * Complex.I) := by
  rw [oneStep]
  simp only [← Matrix.mul_assoc]
  have h1 (M : Matrix (Bits (ι ⊕ ι')) (Bits (ι ⊕ ι')) ℂ) (N : Matrix (Bits ι) (Bits ι) ℂ) (N' : Matrix (Bits (ι ⊕ ι')) (Bits (ι ⊕ ι')) ℂ) (v : Bits (ι ⊕ ι')) (w : Bits ι)
      (hN : ∀ w' J', N' (Sum.elim w' J') (Sum.elim w J) = if J' = J then N w' w else 0) : (M * N') v (Sum.elim w J) = ∑ w', M v (Sum.elim w' J) * N w' w := by
    rw [Matrix.mul_apply, sum_bits]
    refine (Fintype.sum_eq_single J fun J' hJ' => Finset.sum_eq_zero fun w' _ => ?_).trans (Finset.sum_congr rfl fun w' _ => ?_)
    · rw [hN, ite_eq_right hJ', mul_zero]
    · rw [hN, ite_eq_left rfl]
  have h2 (w w' : Bits ι) (J' : Bits ι') : layer .inr (refls A .inl f₄) c (Sum.elim w' J') (Sum.elim w J) =
      if J' = J then (∏ t, cond A (f₄ t (Sum.elim J c)) (w' t) (w t)) else 0 := by
    rw [layer_refls (by simp)]
    exact if_congr (by simp [funext_iff]) rfl rfl
  have h3 (w w' : Bits ι) (J' : Bits ι') : onQubits .inl U (Sum.elim w' J') (Sum.elim w J) = if J' = J then U w' w else 0 := by
    rw [onQubits_inl_eq]; rfl
  have h4 (w : Bits ι) : layer .inl (refls A .inr f₆) c (Sum.elim x 0) (Sum.elim w J) = if x = w then ∏ t, cond A (f₆ t (Sum.elim w c)) 0 (J t) else 0 := by
    rw [layer_refls (by simp)]
    exact if_congr (by simp [funext_iff]) rfl rfl
  have h5 (M : Matrix (Bits (ι ⊕ ι')) (Bits (ι ⊕ ι')) ℂ) (v) : (M * layer .inl (refls 1 .inr f₁) c) v (Sum.elim y 0) = M v (Sum.elim y J) :=
    mul_layer_not (by simp) f₁ c (by simp) (fun t => (hJ t).trans (zero_add _).symm) M v
  have h6 (M : Matrix (Bits (ι ⊕ ι')) (Bits (ι ⊕ ι')) ℂ) (v) : (M * layer .inr (refls 1 .inl f₂) c) v (Sum.elim y J) = M v (Sum.elim z J) :=
    mul_layer_not (by simp) f₂ c (by simp) hz M v
  rw [h5, h6, layer_phases, layer_phases _ _ l₃, mul_diagonal, h1 _ _ _ _ _ (h3 z)]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h1 _ (of fun w' w => ∏ t, cond A (f₄ t (Sum.elim J c)) (w' t) (w t)) _ _ _ (h2 w), Fintype.sum_eq_single x fun w' hw' => by
    rw [mul_diagonal, h4, ite_eq_right hw'.symm, zero_mul, zero_mul], mul_diagonal, h4, ite_eq_left rfl, mul_assoc]
  rfl

/-! ### The number of gates -/

lemma Avail.of_comp {m k : ℕ} {G : Set (Bits κ → Fin 2)} (h : Comp ({f | ∃ q : κ, f = fun x => x q} ∪ {fun _ => 0, fun _ => 1}) k G) :
    Avail m G (1 + 6 * k) (2 + k) 0 := by
  obtain ⟨l, h1, h2, h3⟩ := h
  have h4 : (l.length : ℝ) ≤ k := by exact_mod_cast h2
  exact (Avail.base.chain h1).mono h3 (by linarith) (by omega) le_rfl

lemma exact_refls {n r w : ℕ} {g : ℝ} {b : κ ↪ ι} {d : τ ↪ ι} (hb : ∀ a t, b a ≠ d t) (A : unitaryGroup (Fin 2) ℂ) {f : τ → Bits (κ ⊕ Γ) → Fin 2}
    (h : Avail n (Set.range f) g r w) : Exact n (blocks (layer b (refls A d f))) 0 (2 * g + 3 * Fintype.card τ) (r + w) := by
  have := h.blocks b (refls A d f) (by
    simp only [refls, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun t => ⟨⟨t, rfl⟩, fun a => hb a t⟩)
  simpa [refls] using this

lemma exact_phases {n r w : ℕ} {g : ℝ} (b : κ ↪ ι) {l : List ((Bits (κ ⊕ Γ) → Fin 2) × ℝ)} (h : Avail n {f | ∃ p ∈ l, f = p.1} g r w) :
    Exact n (blocks (layer b (phases l))) 0 (2 * g + 3 * l.length) (r + w) := by
  have := h.blocks b (phases l) (by
    simp only [phases, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun p hp => ⟨⟨p, hp, rfl⟩, trivial⟩)
  simpa [phases] using this

/-- One step of the circuit for all states of the coins. It contains one Fourier transform. -/
lemma exact_oneStep {n r w : ℕ} {g : ℝ} (A : unitaryGroup (Fin 2) ℂ) {f₁ f₆ : ι' → Bits (Fin n ⊕ Γ) → Fin 2} {f₂ f₄ : Fin n → Bits (ι' ⊕ Γ) → Fin 2}
    {l₃ : List ((Bits (Fin n ⊕ Γ) → Fin 2) × ℝ)} {l₅ : List ((Bits ((Fin n ⊕ ι') ⊕ Γ) → Fin 2) × ℝ)}
    (h₁ : Avail n (Set.range f₁) g r w) (h₂ : Avail n (Set.range f₂) g r w) (h₃ : Avail n {f | ∃ p ∈ l₃, f = p.1} g r w)
    (h₄ : Avail n (Set.range f₄) g r w) (h₅ : Avail n {f | ∃ p ∈ l₅, f = p.1} g r w) (h₆ : Avail n (Set.range f₆) g r w) :
    Exact n (blocks (oneStep A (fourier n) f₁ f₆ f₂ f₄ l₃ l₅)) 1
      (12 * g + 3 * (2 * n + 2 * Fintype.card ι' + l₃.length + l₅.length)) (r + w) := by
  have h7 : Exact n (blocks fun _ : Bits Γ => onQubits (.inl : Fin n ↪ Fin n ⊕ ι') (fourier n)) 1 0 (r + w) := by
    rw [← onQubits_inl_eq, onQubits_trans]; exact (Exact.fourier _).mono le_rfl (Nat.zero_le _)
  have h8 := (((((exact_refls (b := .inl) (d := .inr) (fun _ _ => Sum.inl_ne_inr) 1 h₁).mul (exact_refls (b := .inr) (d := .inl) (fun _ _ => Sum.inr_ne_inl) 1 h₂)).mul
    (exact_phases .inl h₃)).mul h7).mul (exact_refls (b := .inr) (d := .inl) (fun _ _ => Sum.inr_ne_inl) A h₄)).mul (exact_phases (.refl _) h₅) |>.mul
    (exact_refls (b := .inl) (d := .inr) (fun _ _ => Sum.inl_ne_inr) A h₆)
  simp only [blocks_mul] at h8
  refine h8.mono ?_ le_rfl
  simp only [Fintype.card_fin]; linarith

end Jacobi
