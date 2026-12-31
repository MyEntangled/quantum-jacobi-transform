import Jacobi.Circuits

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

/-! ### Reflections with given real amplitudes -/

/-- A reflection that takes `|0⟩` to `u|0⟩ + w|1⟩` -/
lemma exists_refl (u w : ℝ) (h : u ^ 2 + w ^ 2 = 1) : ∃ A : unitaryGroup (Fin 2) ℂ, cond A 1 0 0 = u ∧ cond A 1 1 0 = w := by
  set z : ℂ := ⟨-w, u⟩
  have hz : ‖z‖ = 1 := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp only [z]; rw [neg_sq, add_comm, h, Real.sqrt_one]
  have hz0 : z ≠ 0 := fun h0 => by rw [h0, norm_zero] at hz; exact zero_ne_one hz
  set φ := Complex.arg z / 2
  have h1 : Real.sin (2 * φ) = u := by
    rw [show 2 * φ = Complex.arg z by simp only [φ]; ring, Complex.sin_arg, hz, div_one]
  have h2 : Real.cos (2 * φ) = -w := by
    rw [show 2 * φ = Complex.arg z by simp only [φ]; ring, Complex.cos_arg hz0, hz, div_one]
  rw [Real.sin_two_mul] at h1
  rw [Real.cos_two_mul'] at h2
  have h3 := Real.sin_sq_add_cos_sq φ
  refine ⟨⟨!![(Real.cos φ : ℂ), Real.sin φ; Real.sin φ, -Real.cos φ], ?_⟩, ?_, ?_⟩
  · rw [mem_unitaryGroup_iff]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Matrix.star_apply, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal] <;>
      norm_cast <;> first | linear_combination h3 | ring
  · simp [cond, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
    norm_cast; linear_combination h1
  · simp [cond, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin, Complex.conj_ofReal]
    norm_cast; linear_combination -h2


/-! ### Several controlled reflections on the same qubit -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma pull_refl_apply {κ : Type*} (b : κ ↪ ι) (f : Bits κ → Fin 2) (A : unitaryGroup (Fin 2) ℂ) (t : ι) (x y : Bits ι) :
    Ctrl.pull b (f, .refl A t) x y = if ∀ q ≠ t, x q = y q then cond A (f (y ∘ b)) (x t) (y t) else 0 := rfl

/-- The product of reflections on the qubit `t` that are controlled by functions of the qubits `b` -/
lemma prod_same {κ : Type*} (b : κ ↪ ι) (t : ι) (hb : ∀ a, b a ≠ t) :
    ∀ (l : List ((Bits κ → Fin 2) × unitaryGroup (Fin 2) ℂ)) (x y : Bits ι),
      (l.map fun p => Ctrl.pull b (p.1, .refl p.2 t)).reverse.prod x y =
        if ∀ q ≠ t, x q = y q then (l.map fun p => (Matrix.of (cond p.2 (p.1 (y ∘ b))) : Matrix (Fin 2) (Fin 2) ℂ)).reverse.prod (x t) (y t) else 0
  | [], x, y => by
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_apply]
    by_cases h : ∀ q ≠ t, x q = y q
    · rw [ite_eq_left h]
      refine if_congr ⟨fun h1 => by rw [h1], fun h1 => funext fun q => ?_⟩ rfl rfl
      by_cases hq : q = t
      · rw [hq, h1]
      · exact h q hq
    · rw [ite_eq_right h, ite_eq_right]; rintro rfl; exact h fun _ _ => rfl
  | p :: l, x, y => by
    have hy (a : Fin 2) : Function.update y t a ∘ b = y ∘ b := funext fun a' => Function.update_of_ne (hb a') _ _
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply]
    have h1 (z : Bits ι) : (l.map fun p => Ctrl.pull b (p.1, .refl p.2 t)).reverse.prod x z * Ctrl.pull b (p.1, .refl p.2 t) z y =
        if ∀ q ≠ t, z q = y q then (l.map fun p => Ctrl.pull b (p.1, .refl p.2 t)).reverse.prod x z * cond p.2 (p.1 (y ∘ b)) (z t) (y t) else 0 := by
      rw [pull_refl_apply]; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun z _ => h1 z, sum_agree]
    simp only [prod_same b t hb l, Function.update_self, hy]
    by_cases h : ∀ q ≠ t, x q = y q
    · have h2 (a : Fin 2) : ∀ q ≠ t, x q = Function.update y t a q := fun q hq => by rw [Function.update_of_ne hq]; exact h q hq
      simp only [ite_eq_left (h2 _), ite_eq_left h, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_apply, of_apply]
    · have h2 (a : Fin 2) : ¬∀ q ≠ t, x q = Function.update y t a q := fun h3 => h fun q hq => by rw [h3 q hq, Function.update_of_ne hq]
      simp only [h2, ite_false, zero_mul, Finset.sum_const_zero, ite_eq_right h]


/-! ### Preparation of one of several states in a one-hot register -/

section OneHot

variable {D : ℕ}

/-- The one-hot state `e_c` -/
abbrev oh (c : Fin D) : Bits (Fin D) := Pi.single c 1

/-- The remaining amplitude after the first `t` components -/
def rest (v : Fin D → ℝ) (t : ℕ) : ℝ := √(1 - ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t), v c ^ 2)

/-- The amplitudes after the first `t` layers: `v c` on `e_c` for `c < t`, and the rest on the state `0` -/
def ampT (v : Fin D → ℝ) (t : ℕ) (z : Bits (Fin D)) : ℂ :=
  ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t), (if z = oh c then (v c : ℂ) else 0) + if z = 0 then (rest v t : ℂ) else 0

lemma prod_one_add (g : ℕ → Fin 2) : ∀ M : ℕ, ∏ i ∈ range M, (1 + g i) = if ∀ i < M, g i = 0 then 1 else 0
  | 0 => by simp
  | M + 1 => by
    rw [prod_range_succ, prod_one_add g M]
    have hb (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide
    by_cases h : ∀ i < M, g i = 0
    · rw [ite_eq_left h]
      rcases hb (g M) with h1 | h1
      · rw [h1, ite_eq_left fun i hi => by rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl; exacts [h i hi, h1]]; rfl
      · rw [h1, ite_eq_right fun h' => absurd (h' M (Nat.lt_succ_self M)) (by rw [h1]; decide)]; rfl
    · rw [ite_eq_right h, ite_eq_right fun h' => h fun i hi => h' i (Nat.lt_succ_of_lt hi)]
      rcases hb (g M) with h1 | h1 <;> rw [h1] <;> rfl

lemma oh_apply (c c' : Fin D) : oh c c' = if c' = c then 1 else 0 := by
  by_cases h : c' = c
  · subst h; simp
  · simp [h]

lemma eq_oh_iff (z : Bits (Fin D)) (c : Fin D) : z = oh c ↔ z c = 1 ∧ ∀ c' ≠ c, z c' = 0 := by
  constructor
  · rintro rfl; exact ⟨by simp, fun c' h => by rw [oh_apply, ite_eq_right h]⟩
  · rintro ⟨h1, h2⟩; funext c'; rw [oh_apply]; split_ifs with h; exacts [h ▸ h1, h2 c' h]

/-- One more layer of the chain -/
lemma ampT_succ (v : Fin D → ℝ) (t : Fin D) (A : unitaryGroup (Fin 2) ℂ) (hu : cond A 1 0 0 * rest v t = rest v (t + 1))
    (hw : cond A 1 1 0 * rest v t = v t) (z : Bits (Fin D)) :
    cond A (if ∀ c : Fin D, (c : ℕ) < t → z c = 0 then 1 else 0) (z t) 0 * ampT v t (Function.update z t 0) = ampT v (t + 1) z := by
  have hf (c : Fin D) : (c : ℕ) < t + 1 ↔ (c : ℕ) < t ∨ c = t := by rw [Fin.ext_iff]; omega
  have hs (g : Fin D → ℂ) : ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t + 1), g c = ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t), g c + g t := by
    rw [show univ.filter (fun c : Fin D => (c : ℕ) < t + 1) = insert t (univ.filter (fun c : Fin D => (c : ℕ) < t)) by ext c; simp [hf, or_comm],
      Finset.sum_insert (by simp), add_comm]
  have hb (a : Fin 2) : a = 0 ∨ a = 1 := by revert a; decide
  by_cases h1 : ∀ c : Fin D, (c : ℕ) < t → z c = 0
  · rw [ite_eq_left h1]
    have h2 (c : Fin D) (hc : (c : ℕ) < t) : Function.update z t 0 ≠ oh c := fun h => by
      have := congrFun h c; rw [Function.update_of_ne (Fin.ne_of_lt hc), h1 c hc] at this; simp at this
    have h3 (c : Fin D) (hc : (c : ℕ) < t) : z ≠ oh c := fun h => by have := h1 c hc; rw [h] at this; simp at this
    simp only [ampT, hs]
    rw [Finset.sum_eq_zero fun c hc => ite_eq_right (h2 c (Finset.mem_filter.1 hc).2), Finset.sum_eq_zero fun c hc => ite_eq_right (h3 c (Finset.mem_filter.1 hc).2),
      zero_add, zero_add]
    rcases hb (z t) with h4 | h4
    · have h5 : Function.update z t 0 = z := by rw [← h4, Function.update_eq_self]
      have h6 : z ≠ oh t := fun h => by rw [h] at h4; simp at h4
      rw [h4, h5, ite_eq_right h6, zero_add]
      split_ifs <;> simp [mul_comm, ← hu]
    · have h5 : Function.update z t 0 = 0 ↔ z = oh t := by
        rw [eq_oh_iff, funext_iff]
        refine ⟨fun h => ⟨h4, fun c hc => by have := h c; rwa [Function.update_of_ne hc] at this⟩, fun h c => ?_⟩
        by_cases hc : c = t
        · rw [hc, Function.update_self]; rfl
        · rw [Function.update_of_ne hc]; exact h.2 c hc
      have h6 : z ≠ 0 := fun h => by rw [h] at h4; simp at h4
      rw [h4, ite_eq_right h6, add_zero]
      by_cases h7 : z = oh t
      · rw [ite_eq_left (h5.2 h7), ite_eq_left h7, ← hw]
      · rw [ite_eq_right (mt h5.1 h7), ite_eq_right h7, mul_zero]
  · rw [ite_eq_right h1]
    push Not at h1
    obtain ⟨c₀, hc₀, hz⟩ := h1
    have hz' : z c₀ = 1 := by rcases hb (z c₀) with h | h; exacts [absurd h hz, h]
    have h2 : z ≠ 0 := fun h => by rw [h] at hz'; simp at hz'
    have h3 : z ≠ oh t := fun h => by rw [h, oh_apply, ite_eq_right (Fin.ne_of_lt hc₀)] at hz'; simp at hz'
    rw [cond_zero]
    rcases hb (z t) with h4 | h4
    · have h5 : Function.update z t 0 = z := by rw [← h4, Function.update_eq_self]
      rw [h4, ite_eq_left rfl, one_mul, h5, ampT, ampT, hs, ite_eq_right h3, ite_eq_right h2, ite_eq_right h2]; simp
    · rw [h4, ite_eq_right (by decide), zero_mul, ampT, hs, ite_eq_right h3, ite_eq_right h2, add_zero, add_zero]
      refine (Finset.sum_eq_zero fun c hc => ite_eq_right fun h => ?_).symm
      rw [h, oh_apply, ite_eq_right (Fin.ne_of_lt (Finset.mem_filter.1 hc).2).symm] at h4; simp at h4

lemma sum_lt_succ {M : Type*} [AddCommMonoid M] (g : Fin D → M) (t : Fin D) :
    ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t + 1), g c = ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t), g c + g t := by
  rw [show univ.filter (fun c : Fin D => (c : ℕ) < t + 1) = insert t (univ.filter (fun c : Fin D => (c : ℕ) < t)) by
      ext c; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega,
    Finset.sum_insert (by simp), add_comm]

/-- The reflection of the layer `t` -/
lemma exists_angles (v : Fin D → ℝ) (hv : ∑ c, v c ^ 2 ≤ 1) (t : Fin D) :
    ∃ A : unitaryGroup (Fin 2) ℂ, cond A 1 0 0 * rest v t = rest v (t + 1) ∧ cond A 1 1 0 * rest v t = v t := by
  set S := ∑ c ∈ univ.filter (fun c : Fin D => (c : ℕ) < t), v c ^ 2
  have h1 : S + v t ^ 2 ≤ 1 := by
    rw [← sum_lt_succ (fun c => v c ^ 2)]
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun c _ _ => sq_nonneg _).trans hv
  have h2 : rest v (t + 1) = √(1 - S - v t ^ 2) := by rw [rest, sum_lt_succ (fun c => v c ^ 2), ← sub_sub]
  have h3 : rest v t = √(1 - S) := rfl
  by_cases h0 : rest v t = 0
  · have h4 : 1 - S ≤ 0 := Real.sqrt_eq_zero'.1 (h3 ▸ h0)
    have h5 : v t = 0 := by nlinarith [sq_nonneg (v t)]
    obtain ⟨A, -, -⟩ := exists_refl 1 0 (by norm_num)
    refine ⟨A, ?_, ?_⟩
    · rw [h0, h2, Real.sqrt_eq_zero'.2 (by nlinarith [sq_nonneg (v t)])]; simp
    · rw [h0, h5]; simp
  · have h4 : 0 < rest v t := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
    have h5 : rest v t ^ 2 = 1 - S := Real.sq_sqrt (by nlinarith [sq_nonneg (v t)])
    have h6 : rest v (t + 1) ^ 2 = 1 - S - v t ^ 2 := by rw [h2]; exact Real.sq_sqrt (by linarith)
    obtain ⟨A, hA1, hA2⟩ := exists_refl (rest v (t + 1) / rest v t) (v t / rest v t) (by
      rw [div_pow, div_pow, ← add_div, h5, h6, div_eq_one_iff_eq (by nlinarith)]; ring)
    refine ⟨A, ?_, ?_⟩
    · rw [hA1, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0]
    · rw [hA2, ← Complex.ofReal_mul, div_mul_cancel₀ _ h0]

lemma ampT_zero (v : Fin D → ℝ) (z : Bits (Fin D)) : ampT v 0 z = if z = 0 then 1 else 0 := by
  simp [ampT, rest]

lemma ampT_eq_zero (v : Fin D → ℝ) (t : Fin D) {z : Bits (Fin D)} (h : z t = 1) : ampT v t z = 0 := by
  have h1 : z ≠ 0 := fun h' => by rw [h'] at h; simp at h
  rw [ampT, ite_eq_right h1, add_zero]
  refine Finset.sum_eq_zero fun c hc => ite_eq_right fun h' => ?_
  rw [h', oh_apply, ite_eq_right (Fin.ne_of_lt (Finset.mem_filter.1 hc).2).symm] at h; simp at h

lemma prod_map_single {M K : Type*} [Monoid M] [DecidableEq K] (g : K → M) (k₀ : K) (hg : ∀ k ≠ k₀, g k = 1) :
    ∀ l : List K, l.Nodup → k₀ ∈ l → (l.map g).prod = g k₀
  | [], _, h => absurd h List.not_mem_nil
  | k :: l, h1, h2 => by
    obtain ⟨h3, h4⟩ := List.nodup_cons.1 h1
    rw [List.map_cons, List.prod_cons]
    by_cases hk : k = k₀
    · subst hk
      rw [List.prod_eq_one fun x hx => ?_, mul_one]
      obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hx
      exact hg k' fun h => h3 (h ▸ hk')
    · rw [hg k hk, one_mul, prod_map_single g k₀ hg l h4 ((List.mem_cons.1 h2).resolve_left (Ne.symm hk))]

variable {δ K : Type*} [Fintype δ] [DecidableEq δ] [Fintype K] [DecidableEq K]

/-- The qubits that control the layer `t` of the chain: the data and the first `t` qubits of the one-hot register -/
def chainEmb (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (t : Fin D) : δ ⊕ Fin t ↪ ι :=
  ⟨Sum.elim d fun t' => o (Fin.castLE t.2.le t'), by
    rintro (a | a) (a' | a') h
    · exact congrArg _ (d.injective h)
    · exact absurd h (hdo _ _)
    · exact absurd h.symm (hdo _ _)
    · exact congrArg _ (Fin.castLE_injective _ (o.injective h))⟩

/-- The control of the reflection for the key `κ` in the layer `t`: the key is `κ`, and the first `t` qubits are `0` -/
def ctl (key : Bits δ → K) (κ : K) (t : ℕ) (x : Bits (δ ⊕ Fin t)) : Fin 2 :=
  (if key (x ∘ Sum.inl) = κ then 1 else 0) * ∏ i ∈ range t, (1 + if h : i < t then x (Sum.inr ⟨i, h⟩) else 0)

/-- The layer `t` of the chain -/
def chainLayer (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ)
    (t : Fin D) : Matrix (Bits ι) (Bits ι) ℂ :=
  ((univ.toList : List K).map fun κ => Ctrl.pull (chainEmb d o hdo t) (ctl key κ t, .refl (A κ t) (o t))).reverse.prod

/-- The first `t` layers of the chain -/
def chainU (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ) :
    ℕ → Matrix (Bits ι) (Bits ι) ℂ
  | 0 => 1
  | t + 1 => (if h : t < D then chainLayer d o hdo key A ⟨t, h⟩ else 1) * chainU d o hdo key A t

lemma chainLayer_apply (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ)
    (t : Fin D) (y z : Bits ι) : chainLayer d o hdo key A t y z = if ∀ q ≠ o t, z q = y q then
      cond (A (key (z ∘ d)) t) (if ∀ c : Fin D, (c : ℕ) < t → z (o c) = 0 then 1 else 0) (y (o t)) (z (o t)) else 0 := by
  have hb : ∀ a, chainEmb d o hdo t a ≠ o t := by
    rintro (a | a)
    · exact hdo a t
    · exact fun h => (Fin.ne_of_lt (show Fin.castLE t.2.le a < t from a.2)) (o.injective h)
  rw [chainLayer, show (univ.toList.map fun κ => Ctrl.pull (chainEmb d o hdo t) (ctl key κ t, .refl (A κ t) (o t))) =
    ((univ.toList.map fun κ => (ctl key κ t, A κ t)).map fun p => Ctrl.pull (chainEmb d o hdo t) (p.1, .refl p.2 (o t))) by rw [List.map_map]; rfl,
    prod_same _ _ hb]
  refine if_congr ⟨fun h q hq => (h q hq).symm, fun h q hq => (h q hq).symm⟩ ?_ rfl
  rw [List.map_map, ← List.map_reverse]
  have h1 (κ : K) : ctl key κ t (z ∘ chainEmb d o hdo t) = (if key (z ∘ d) = κ then 1 else 0) *
      (if ∀ c : Fin D, (c : ℕ) < t → z (o c) = 0 then 1 else 0) := by
    rw [ctl, prod_one_add]
    congr 2
    refine propext ⟨fun h c hc => ?_, fun h i hi => ?_⟩
    · have := h c hc; rwa [dite_eq_left hc] at this
    · rw [dite_eq_left hi]; exact h ⟨i, hi.trans t.2⟩ hi
  rw [prod_map_single _ (key (z ∘ d)) (fun κ hκ => ?_) _ (List.nodup_reverse.2 (Finset.nodup_toList _)) (by simp)]
  · simp only [Function.comp_apply, of_apply, h1, ite_true, one_mul]
  · ext a a'
    simp only [Function.comp_apply, h1, ite_eq_right (Ne.symm hκ), zero_mul, of_apply, cond_zero, Matrix.one_apply]

/-- The state after the first `t` layers -/
lemma chainU_apply (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ)
    (v : K → Fin D → ℝ) (hA : ∀ κ (t : Fin D), cond (A κ t) 1 0 0 * rest (v κ) t = rest (v κ) (t + 1) ∧ cond (A κ t) 1 1 0 * rest (v κ) t = v κ t) :
    ∀ t ≤ D, ∀ x y : Bits ι, x ∘ o = 0 → chainU d o hdo key A t y x =
      if ∀ q, (∀ c, o c ≠ q) → y q = x q then ampT (v (key (x ∘ d))) t (y ∘ o) else 0
  | 0, _, x, y, hx => by
    rw [chainU, Matrix.one_apply, ampT_zero]
    by_cases h : ∀ q, (∀ c, o c ≠ q) → y q = x q
    · rw [ite_eq_left h]
      refine if_congr ⟨fun h1 => by rw [h1, hx], fun h1 => funext fun q => ?_⟩ rfl rfl
      by_cases hq : ∃ c, o c = q
      · obtain ⟨c, rfl⟩ := hq
        exact (congrFun h1 c).trans (congrFun hx c).symm
      · push Not at hq; exact h q hq
    · rw [ite_eq_right h, ite_eq_right]; rintro rfl; exact h fun _ _ => rfl
  | t + 1, ht, x, y, hx => by
    have htD : t < D := ht
    have IH (y' : Bits ι) := chainU_apply d o hdo key A v hA t (by omega) x y' hx
    rw [chainU, dite_eq_left htD, Matrix.mul_apply]
    simp only [chainLayer_apply, ite_mul, zero_mul]
    rw [sum_agree, Fin.sum_univ_two]
    have hupd (a : Fin 2) : Function.update y (o ⟨t, htD⟩) a ∘ o = Function.update (y ∘ o) ⟨t, htD⟩ a :=
      Function.update_comp_eq_of_injective _ o.injective _ _
    have hd (a : Fin 2) : Function.update y (o ⟨t, htD⟩) a ∘ d = y ∘ d := funext fun a' => Function.update_of_ne (hdo a' _) _ _
    have hag (a : Fin 2) : (∀ q, (∀ c, o c ≠ q) → Function.update y (o ⟨t, htD⟩) a q = x q) ↔ ∀ q, (∀ c, o c ≠ q) → y q = x q :=
      forall₂_congr fun q hq => by rw [Function.update_of_ne (hq _).symm]
    have hpz (a : Fin 2) : (∀ c : Fin D, (c : ℕ) < t → Function.update y (o ⟨t, htD⟩) a (o c) = 0) ↔ ∀ c : Fin D, (c : ℕ) < t → (y ∘ o) c = 0 :=
      forall₂_congr fun c hc => by
        rw [Function.update_of_ne fun h => (Fin.ne_of_lt (show c < ⟨t, htD⟩ from hc)) (o.injective h)]; rfl
    simp only [IH, hupd, hd, hag, hpz, Function.update_self]
    rw [ampT_eq_zero _ ⟨t, htD⟩ (Function.update_self _ _ _)]
    by_cases h : ∀ q, (∀ c, o c ≠ q) → y q = x q
    · have hyx : y ∘ d = x ∘ d := funext fun a => h (d a) fun c => (hdo a c).symm
      simp only [ite_eq_left h, mul_zero, add_zero, ← hyx]
      exact ampT_succ (v (key (y ∘ d))) ⟨t, htD⟩ _ (hA _ _).1 (hA _ _).2 (y ∘ o)
    · simp only [ite_eq_right h, mul_zero, add_zero]

lemma comp_ctl (key : Bits δ → K) {k₀ : ℕ} (hkey : Comp (wires δ) k₀ (Set.range fun κ x => if key x = κ then 1 else 0)) (t : ℕ) :
    Comp (wires (δ ⊕ Fin t)) (k₀ + (t + 1) * 2 + Fintype.card K * 1) (Set.range fun κ => ctl key κ t) := by
  have hc := wires_const (δ ⊕ Fin t)
  have h1 : Comp (wires (δ ⊕ Fin t)) k₀ ((· ∘ fun x : Bits (δ ⊕ Fin t) => x ∘ Sum.inl) '' Set.range fun κ x => if key x = κ then 1 else 0) := by
    refine (hkey.comp _).mono ?_ le_rfl subset_rfl
    rintro _ ⟨f, (⟨q, rfl⟩ | rfl | rfl), rfl⟩
    exacts [wire (Sum.inl q), hc.1, hc.2]
  have h2 : Comp (wires (δ ⊕ Fin t)) ((t + 1) * (1 + 1)) {fun x => ∏ i ∈ range t, (1 + if h : i < t then x (Sum.inr ⟨i, h⟩) else 0)} := by
    refine comp_prod hc (fun i => ?_) t
    by_cases hi : i < t
    · simp only [hi, dite_eq_left]
      exact ((Comp.var hc.2).add hc (.var (wire (Sum.inr ⟨i, hi⟩)))).mono subset_rfl (by omega) subset_rfl
    · simp only [hi, dite_eq_right, not_false_eq_true, add_zero]
      exact (Comp.var hc.2).mono subset_rfl (by omega) subset_rfl
  have h3 := (h1.union h2).trans (Comp.range (k := 1) (f := fun κ => ctl key κ t) fun κ => by
    have h4 : HasConst (wires (δ ⊕ Fin t) ∪ (((· ∘ fun x : Bits (δ ⊕ Fin t) => x ∘ Sum.inl) '' Set.range fun κ x => if key x = κ then 1 else 0) ∪
        {fun x => ∏ i ∈ range t, (1 + if h : i < t then x (Sum.inr ⟨i, h⟩) else 0)})) := hc.mono Set.subset_union_left
    have h5 : (fun x : Bits (δ ⊕ Fin t) => if key (x ∘ Sum.inl) = κ then (1 : Fin 2) else 0) ∈ wires (δ ⊕ Fin t) ∪
        (((· ∘ fun x : Bits (δ ⊕ Fin t) => x ∘ Sum.inl) '' Set.range fun κ x => if key x = κ then 1 else 0) ∪
        {fun x => ∏ i ∈ range t, (1 + if h : i < t then x (Sum.inr ⟨i, h⟩) else 0)}) :=
      Set.mem_union_right _ (Set.mem_union_left _ ⟨_, ⟨κ, rfl⟩, rfl⟩)
    have h6 : (fun x : Bits (δ ⊕ Fin t) => ∏ i ∈ range t, (1 + if h : i < t then x (Sum.inr ⟨i, h⟩) else 0)) ∈ wires (δ ⊕ Fin t) ∪
        (((· ∘ fun x : Bits (δ ⊕ Fin t) => x ∘ Sum.inl) '' Set.range fun κ x => if key x = κ then 1 else 0) ∪
        {fun x => ∏ i ∈ range t, (1 + if h : i < t then x (Sum.inr ⟨i, h⟩) else 0)}) :=
      Set.mem_union_right _ (Set.mem_union_right _ rfl)
    exact ((Comp.var h5).mul h4 (.var h6)).mono subset_rfl (by omega) (by rintro _ rfl; rfl))
  exact h3.mono subset_rfl (by omega) Set.subset_union_right

lemma exact_chainLayer (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ)
    {k₀ : ℕ} (hkey : Comp (wires δ) k₀ (Set.range fun κ x => if key x = κ then 1 else 0)) (t : Fin D) :
    Exact m (chainLayer d o hdo key A t) 0 (2 * (1 + 6 * (k₀ + (D + 1) * 2 + Fintype.card K)) + 3 * Fintype.card K)
      (2 + (k₀ + (D + 1) * 2 + Fintype.card K)) := by
  have ht : (t : ℕ) ≤ D := t.2.le
  have ht' : ((t : ℕ) : ℝ) ≤ D := by exact_mod_cast ht
  have h0 := (Avail.of_comp (m := m) (comp_ctl key hkey t)).mono subset_rfl (g' := 1 + 6 * (k₀ + (D + 1) * 2 + Fintype.card K))
    (r' := 2 + (k₀ + (D + 1) * 2 + Fintype.card K)) (by push_cast; nlinarith) (by omega) le_rfl
  have h1 := h0.layer (chainEmb d o hdo t) ((univ.toList : List K).map fun κ => (ctl key κ t, .refl (A κ t) (o t))) (by
      simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      refine fun κ => ⟨⟨κ, rfl⟩, ?_⟩
      rintro (a | a)
      · exact hdo a t
      · exact fun h => (Fin.ne_of_lt (show Fin.castLE t.2.le a < t from a.2)) (o.injective h))
  rw [List.map_map, List.length_map, Finset.length_toList, add_zero] at h1
  exact h1

lemma exact_chainU (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) (A : K → Fin D → unitaryGroup (Fin 2) ℂ)
    {k₀ : ℕ} (hkey : Comp (wires δ) k₀ (Set.range fun κ x => if key x = κ then 1 else 0)) :
    ∀ t : ℕ, Exact m (chainU d o hdo key A t) 0 (t * (2 * (1 + 6 * (k₀ + (D + 1) * 2 + Fintype.card K)) + 3 * Fintype.card K))
      (2 + (k₀ + (D + 1) * 2 + Fintype.card K))
  | 0 => by simpa [chainU] using (Exact.one (m := m) (ι := ι)).mono le_rfl (Nat.zero_le _)
  | t + 1 => by
    have h1 := exact_chainU (m := m) d o hdo key A hkey t
    have h2 : Exact m (if h : t < D then chainLayer d o hdo key A ⟨t, h⟩ else 1) 0
        (2 * (1 + 6 * (k₀ + (D + 1) * 2 + Fintype.card K)) + 3 * Fintype.card K) (2 + (k₀ + (D + 1) * 2 + Fintype.card K)) := by
      split_ifs with h
      · exact exact_chainLayer d o hdo key A hkey _
      · exact (Exact.one (m := m) (ι := ι)).mono (by positivity) (Nat.zero_le _)
    exact (h1.mul h2).mono (by push_cast; ring_nf; rfl) le_rfl

lemma ampT_full (v : Fin D → ℝ) (z : Bits (Fin D)) :
    ampT v D z = ∑ c, (if z = oh c then (v c : ℂ) else 0) + if z = 0 then (√(1 - ∑ c, v c ^ 2) : ℂ) else 0 := by
  simp [ampT, rest]

/-- **Preparation of one of several states in a one-hot register.** For each value `κ` of the key, the amplitudes `v κ c` of the
one-hot states `e_c` are real and have a squared norm of at most `1`; the rest of the norm stays on the state `0`. -/
theorem exact_oneHot (d : δ ↪ ι) (o : Fin D ↪ ι) (hdo : ∀ a t, d a ≠ o t) (key : Bits δ → K) {k₀ : ℕ}
    (hkey : Comp (wires δ) k₀ (Set.range fun κ x => if key x = κ then 1 else 0)) (v : K → Fin D → ℝ) (hv : ∀ κ, ∑ c, v κ c ^ 2 ≤ 1) :
    ∃ U : Matrix (Bits ι) (Bits ι) ℂ, Exact m U 0 (D * (2 * (1 + 6 * (k₀ + (D + 1) * 2 + Fintype.card K)) + 3 * Fintype.card K))
      (2 + (k₀ + (D + 1) * 2 + Fintype.card K)) ∧
      ∀ x y : Bits ι, x ∘ o = 0 → U y x = if ∀ q, (∀ c, o c ≠ q) → y q = x q then
        ∑ c, (if y ∘ o = oh c then (v (key (x ∘ d)) c : ℂ) else 0) + (if y ∘ o = 0 then (√(1 - ∑ c, v (key (x ∘ d)) c ^ 2) : ℂ) else 0)
      else 0 := by
  choose A hA using fun κ t => exists_angles (v κ) (hv κ) t
  refine ⟨chainU d o hdo key A D, exact_chainU d o hdo key A hkey D, fun x y hx => ?_⟩
  rw [chainU_apply d o hdo key A v hA D le_rfl x y hx, ampT_full]

end OneHot

end Jacobi
