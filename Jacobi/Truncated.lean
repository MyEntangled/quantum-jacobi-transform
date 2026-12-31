import Jacobi.Circuits

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### Circuits of gates -/

section

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

lemma run_nil : run ([] : List (Gate ι)) = 1 := rfl

lemma run_append (l l' : List (Gate ι)) : run (l ++ l') = run l' * run l := by simp [run]

lemma run_cons (g : Gate ι) (l : List (Gate ι)) : run (g :: l) = run l * g.matrix := by simp [run]

lemma run_eq_runExact {m : ℕ} (l : List (Gate ι)) : run l = runExact (m := m) (l.map .gate) := by
  simp [run, runExact, Function.comp_def, Op.exact]

lemma run_unitary (l : List (Gate ι)) : (run l)ᴴ * run l = 1 := by
  rw [run_eq_runExact (m := 0)]; exact runExact_unitary _

lemma run_map (e : ι ↪ ι') : ∀ l : List (Gate ι), run (l.map (Gate.map e)) = onQubits e (run l)
  | [] => (onQubits_one e).symm
  | g :: l => by rw [List.map_cons, run_cons, run_cons, run_map e l, Gate.map_matrix, onQubits_mul]

lemma run_inv : ∀ l : List (Gate ι), run (l.map Gate.inv).reverse = (run l)ᴴ
  | [] => by simp [run]
  | g :: l => by rw [List.map_cons, List.reverse_cons, run_append, run_inv l, run_cons, run_cons, run_nil, Matrix.one_mul,
      conjTranspose_mul, Gate.inv_matrix]

/-- The matrix that takes the basis state `y` to the basis state `f y` -/
def perm (f : Bits ι → Bits ι) : Matrix (Bits ι) (Bits ι) ℂ := of fun x y => if x = f y then 1 else 0

lemma perm_mul (f g : Bits ι → Bits ι) : perm f * perm g = perm (f ∘ g) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (g y) fun z hz => by simp [perm, hz]]
  simp [perm]

lemma perm_mul_diagonal_mul_perm {f : Bits ι → Bits ι} (hf : Function.Involutive f) (d : Bits ι → ℂ) :
    perm f * diagonal d * perm f = diagonal (d ∘ f) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (f y) fun z hz => by simp [perm, hz], mul_diagonal]
  simp only [perm, of_apply, hf y, diagonal_apply, Function.comp_apply, ite_true, mul_one]
  by_cases h : x = y <;> simp [h]

lemma diagonal_mul_diagonal' (d d' : Bits ι → ℂ) : diagonal d * diagonal d' = diagonal fun x => d x * d' x := diagonal_mul_diagonal d d'

/-- The phase gate -/
def phaseGate (φ : ℝ) : unitaryGroup (Fin 2) ℂ := ⟨diagonal ![1, Complex.exp (φ * Complex.I)], by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; ext a; fin_cases a
  · simp
  · simp [← Complex.exp_conj, ← Complex.exp_add, Complex.conj_ofReal]⟩

lemma phaseGate_matrix (φ : ℝ) (t : ι) :
    (Gate.single (phaseGate φ) t).matrix = diagonal fun x => Complex.exp ((φ * (x t).val : ℝ) * Complex.I) := by
  ext x y
  simp only [Gate.matrix, of_apply, diagonal_apply]
  by_cases h : x = y
  · subst h; simp only [ne_eq, implies_true, ite_true]
    generalize x t = a; fin_cases a <;> simp [phaseGate]
  · rw [ite_eq_right h]
    split_ifs with h1
    · have h2 : x t ≠ y t := fun h2 => h (funext fun q => by by_cases hq : q = t; exacts [hq ▸ h2, h1 q hq])
      simp [phaseGate, h2]
    · rfl

lemma cnot_matrix (a b : ι) (h : a ≠ b) : (Gate.cnot a b h).matrix = perm fun y => Function.update y b (y b + y a) := rfl

omit [Fintype ι] in
lemma involutive_cnot {a b : ι} (h : a ≠ b) : Function.Involutive fun y : Bits ι => Function.update y b (y b + y a) := fun y => by
  funext q
  by_cases hq : q = b
  · subst hq; simp [Function.update_of_ne h, add_add_self]
  · simp [Function.update_of_ne hq]

/-- A controlled phase from five gates -/
def cphase (φ : ℝ) (a b : ι) (h : a ≠ b) : List (Gate ι) :=
  [.single (phaseGate (φ / 2)) a, .single (phaseGate (φ / 2)) b, .cnot a b h, .single (phaseGate (-(φ / 2))) b, .cnot a b h]

lemma run_cphase (φ : ℝ) {a b : ι} (h : a ≠ b) :
    run (cphase φ a b h) = diagonal fun x => Complex.exp ((φ * ((x a).val * (x b).val) : ℝ) * Complex.I) := by
  simp only [cphase, run, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, phaseGate_matrix, cnot_matrix]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, perm_mul_diagonal_mul_perm (involutive_cnot h), diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1; ext x
  simp only [Function.comp_apply, Function.update_self, ← Complex.exp_add]
  congr 1
  generalize x a = u; generalize x b = v
  fin_cases u <;> fin_cases v <;> norm_num
  ring

/-- The Hadamard gate -/
def hadamard : unitaryGroup (Fin 2) ℂ := ⟨of fun a b => ((1 / √2 : ℝ) : ℂ) * (-1) ^ (a.val * b.val), by
  have h : ((1 / √2 : ℝ) : ℂ) * ((1 / √2 : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, one_mul, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  rw [mem_unitaryGroup_iff]
  ext a b
  have h' : (√2 : ℂ)⁻¹ * (√2 : ℂ)⁻¹ = 1 / 2 := by simpa using h
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two, star_eq_conjTranspose, conjTranspose_apply,
    Complex.conj_ofReal] <;> linear_combination 2 * h'⟩

lemma hadamard_matrix (t : ι) (x y : Bits ι) : (Gate.single hadamard t).matrix x y =
    if ∀ q ≠ t, x q = y q then ((1 / √2 : ℝ) : ℂ) * (-1) ^ ((x t).val * (y t).val) else 0 := rfl

/-- A layer of controlled phases -/
lemma run_phases {τ : Type*} (θ : τ → ℝ) (a : ι) (b : τ → ι) (h : ∀ t, a ≠ b t) : ∀ L : List τ,
    run (L.flatMap fun t => cphase (θ t) a (b t) (h t)) =
      diagonal fun x => Complex.exp (((L.map fun t => θ t * ((x a).val * (x (b t)).val)).sum : ℝ) * Complex.I)
  | [] => by simp [run]
  | t :: L => by
    rw [List.flatMap_cons, run_append, run_phases θ a b h L, run_cphase, diagonal_mul_diagonal]
    congr 1; ext x
    rw [← Complex.exp_add, List.map_cons, List.sum_cons]
    congr 1; push_cast; ring

end

/-! ### The Fourier transform with the bits of the output in reverse order -/

/-- The phases between the last qubit and the qubit `t`, if `m + 1 - t ≤ r` -/
def kept (r m : ℕ) : Finset (Fin m) := univ.filter fun t => m + 1 ≤ t.val + r

/-- The angle of the phase between the last qubit and the qubit `t` -/
def angle' (m : ℕ) (t : Fin m) : ℝ := 2 * Real.pi * 2 ^ (t : ℕ) / 2 ^ (m + 1)

/-- The truncated Fourier transform on `m` qubits, without the reversal of the bits. We omit the phases with angles below `2π / 2^r`. -/
def qft (r : ℕ) : (m : ℕ) → List (Gate (Fin m))
  | 0 => []
  | m + 1 => (.single hadamard (Fin.last m) :: (kept r m).toList.flatMap fun t => cphase (angle' m t) (Fin.last m) t.castSucc
      (Fin.castSucc_lt_last t).ne') ++ (qft r m).map (Gate.map Fin.castSuccEmb)

lemma run_qft (r m : ℕ) : run (qft r (m + 1)) = onQubits Fin.castSuccEmb (run (qft r m)) * (diagonal (fun x : Bits (Fin (m + 1)) =>
    Complex.exp ((∑ t ∈ kept r m, angle' m t * ((x (Fin.last m)).val * (x t.castSucc).val) : ℝ) * Complex.I)) *
      (Gate.single hadamard (Fin.last m)).matrix) := by
  rw [qft, run_append, run_map, run_cons, run_phases]
  simp only [Finset.sum_map_toList]

lemma qft_apply (r m : ℕ) (w y : Bits (Fin (m + 1))) : run (qft r (m + 1)) w y =
    run (qft r m) (w ∘ Fin.castSucc) (y ∘ Fin.castSucc) * (Complex.exp ((∑ t ∈ kept r m, angle' m t * ((w (Fin.last m)).val * (y t.castSucc).val) : ℝ) *
      Complex.I) * (((1 / √2 : ℝ) : ℂ) * (-1) ^ ((w (Fin.last m)).val * (y (Fin.last m)).val))) := by
  set z := Function.update y (Fin.last m) (w (Fin.last m))
  have hq (q : Fin (m + 1)) (hq : ∀ a, Fin.castSuccEmb a ≠ q) : q = Fin.last m := by
    by_contra h; exact hq (q.castPred h) (Fin.castSucc_castPred q h)
  have hz1 : z ∘ Fin.castSucc = y ∘ Fin.castSucc := funext fun t => Function.update_of_ne (Fin.castSucc_lt_last t).ne _ _
  have hz2 : z (Fin.last m) = w (Fin.last m) := Function.update_self _ _ _
  have hz3 : ∀ q ≠ Fin.last m, z q = y q := fun q hq => Function.update_of_ne hq _ _
  rw [run_qft, Matrix.mul_apply, Fintype.sum_eq_single z]
  · have hz4 (t : Fin m) : z t.castSucc = y t.castSucc := hz3 _ (Fin.castSucc_lt_last t).ne
    rw [onQubits, of_apply, ite_eq_left fun q hq' => by rw [hq q hq', hz2], diagonal_mul, hadamard_matrix, ite_eq_left hz3]
    simp only [Fin.coe_castSuccEmb, hz1, hz2, hz4]
  · intro z' hz'
    rw [diagonal_mul, hadamard_matrix, onQubits, of_apply]
    by_cases h1 : ∀ q, (∀ a, Fin.castSuccEmb a ≠ q) → w q = z' q
    · have h2 : ¬∀ q ≠ Fin.last m, z' q = y q := fun h2 => hz' (funext fun q => by
        by_cases h3 : q = Fin.last m
        · subst h3; rw [hz2, ← h1 _ fun a => (Fin.castSucc_lt_last a).ne]
        · rw [h2 q h3, hz3 q h3])
      rw [ite_eq_right h2, mul_zero, mul_zero]
    · rw [ite_eq_right h1, zero_mul]

lemma label_succ {m : ℕ} (x : Bits (Fin (m + 1))) : (label x : ℝ) = (x 0).val + 2 * label (fun t : Fin m => x t.succ) := by
  rw [label_eq, label_eq, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
  congr 1; exact Finset.sum_congr rfl fun t _ => by ring

lemma label_castSucc {m : ℕ} (y : Bits (Fin (m + 1))) : (label y : ℝ) = label (y ∘ Fin.castSucc) + 2 ^ m * (y (Fin.last m)).val := by
  rw [label_eq, label_eq, Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, Function.comp_apply]; ring

lemma exp_add_two_pi (A : ℝ) (n : ℕ) : Complex.exp ((A + 2 * Real.pi * n : ℝ) * Complex.I) = Complex.exp (A * Complex.I) := by
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  convert mul_one _
  convert Complex.exp_nat_mul_two_pi_mul_I n using 2; push_cast; ring

/-- Without truncation, the circuit gives the Fourier transform with the bits of the output in reverse order. -/
lemma qft_exact {R : ℕ} : ∀ {m : ℕ}, m ≤ R → ∀ w y : Bits (Fin m), run (qft R m) w y = fourier m (w ∘ Fin.rev) y
  | 0, _, w, y => by
    rw [Subsingleton.elim w y]
    simp [qft, run, fourier, label]
  | m + 1, hm, w, y => by
    rw [qft_apply, qft_exact (by omega)]
    have hk : kept R m = univ := Finset.filter_true_of_mem fun t _ => by omega
    have h1 : (label (w ∘ Fin.rev) : ℝ) = (w (Fin.last m)).val + 2 * label ((w ∘ Fin.castSucc) ∘ Fin.rev) := by
      rw [label_succ]; simp only [Function.comp_apply, Fin.rev_zero, Fin.rev_succ]; rfl
    have h2 := label_castSucc y
    set a := (w (Fin.last m)).val
    set b := (y (Fin.last m)).val
    set X := label ((w ∘ Fin.castSucc) ∘ Fin.rev)
    set Y := label (y ∘ Fin.castSucc)
    have h3 : ∑ t ∈ kept R m, angle' m t * ((a : ℝ) * (y t.castSucc).val) = 2 * Real.pi * (a * Y) / 2 ^ (m + 1) := by
      rw [hk, show (Y : ℝ) = _ from label_eq _, Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun t _ => by simp only [angle', Function.comp_apply]; ring
    have h4 : (-1 : ℂ) ^ (a * b) = Complex.exp ((Real.pi * (a * b : ℕ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_pi_mul_I, ← Complex.exp_natCast_mul]; push_cast; ring_nf
    have h5 : √((2 : ℝ) ^ (m + 1)) = √(2 ^ m) * √2 := by rw [pow_succ, Real.sqrt_mul (by positivity)]
    have h6 : (2 * Real.pi * (label (w ∘ Fin.rev) * label y) / 2 ^ (m + 1) : ℝ) =
        2 * Real.pi * (X * Y) / 2 ^ m + 2 * Real.pi * (a * Y) / 2 ^ (m + 1) + Real.pi * (a * b : ℕ) + 2 * Real.pi * (X * b : ℕ) := by
      rw [h1, h2]; push_cast; field_simp; ring
    simp only [fourier, of_apply]
    rw [h3, h4, h6, exp_add_two_pi, h5]
    rw [show ((2 * Real.pi * (X * Y) / 2 ^ m + 2 * Real.pi * (a * Y) / 2 ^ (m + 1) + Real.pi * (a * b : ℕ) : ℝ) : ℂ) * Complex.I =
      ((2 * Real.pi * (X * Y) / 2 ^ m : ℝ) : ℂ) * Complex.I + ((2 * Real.pi * (a * Y) / 2 ^ (m + 1) : ℝ) : ℂ) * Complex.I +
        ((Real.pi * (a * b : ℕ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_add]
    push_cast
    ring

lemma onQubits_sub {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] (e : κ ↪ ι) (U U' : Matrix (Bits κ) (Bits κ) ℂ) :
    onQubits e (U - U') = onQubits e U - onQubits e U' := by
  ext x y; simp only [onQubits, of_apply, Matrix.sub_apply]; split_ifs <;> simp

lemma norm_gate_le {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Gate ι) : ‖g.matrix‖ ≤ 1 :=
  norm_le_one_of_unitary (by simpa [run] using run_unitary [g])

lemma norm_exp_sub_exp_le (A B : ℝ) : ‖Complex.exp (A * Complex.I) - Complex.exp (B * Complex.I)‖ ≤ |A - B| := by
  rw [show Complex.exp (A * Complex.I) - Complex.exp (B * Complex.I) = Complex.exp (B * Complex.I) * (Complex.exp (Complex.I * (A - B : ℝ)) - 1) by
    rw [mul_sub, mul_one, ← Complex.exp_add]; push_cast; ring_nf, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- **The error of the truncation.** -/
lemma qft_error {r R : ℕ} (hr : r ≤ R) : ∀ m : ℕ, ‖run (qft r m) - run (qft R m)‖ ≤ m ^ 2 * (2 * Real.pi / 2 ^ r)
  | 0 => by simp [qft]
  | m + 1 => by
    set c := 2 * Real.pi / 2 ^ r
    have hc : 0 ≤ c := by positivity
    let d : ℕ → Bits (Fin (m + 1)) → ℂ := fun r x => Complex.exp ((∑ t ∈ kept r m, angle' m t * ((x (Fin.last m)).val * (x t.castSucc).val) : ℝ) * Complex.I)
    have h1 (r : ℕ) : ‖diagonal (d r)‖ ≤ 1 := by
      rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]; intro x; exact (Complex.norm_exp_ofReal_mul_I _).le
    have h2 : ‖diagonal (d r) - diagonal (d R)‖ ≤ m * c := by
      rw [diagonal_sub, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg (by positivity)]
      intro x
      refine (norm_exp_sub_exp_le _ _).trans ?_
      rw [kept, kept, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ t : Fin m, c := Finset.sum_le_sum fun t _ => ?_
        _ = m * c := by simp
      by_cases h3 : m + 1 ≤ t.val + r
      · rw [ite_eq_left h3, ite_eq_left (by omega : m + 1 ≤ t.val + R), sub_self, abs_zero]; exact hc
      · have h4 : (0 : ℝ) ≤ (x (Fin.last m)).val * (x t.castSucc).val := by positivity
        have h5 : ((x (Fin.last m)).val : ℝ) * (x t.castSucc).val ≤ 1 := by
          have ha : ((x (Fin.last m)).val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (x _).2
          have hb : ((x t.castSucc).val : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ (x _).2
          nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (x t.castSucc).val)]
        have h6 : angle' m t ≤ c := by
          have h9 : (2 : ℝ) ^ (t : ℕ) * 2 ^ r ≤ 2 ^ (m + 1) := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
          rw [angle', div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [Real.pi_pos]
        have h7 : 0 ≤ angle' m t := by unfold angle'; positivity
        rw [ite_eq_right h3]
        split_ifs
        · rw [zero_sub, abs_neg, abs_of_nonneg (mul_nonneg h7 h4)]; nlinarith
        · simpa using hc
    have h8 := qft_error hr m
    rw [run_qft, run_qft]
    set H := (Gate.single hadamard (Fin.last m)).matrix
    have key (A A' B B' : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ) : ‖A * B - A' * B'‖ ≤ ‖A - A'‖ * ‖B‖ + ‖A'‖ * ‖B - B'‖ := by
      rw [show A * B - A' * B' = (A - A') * B + A' * (B - B') by noncomm_ring]
      exact (norm_add_le _ _).trans (add_le_add (l2_opNorm_mul _ _) (l2_opNorm_mul _ _))
    refine (key _ _ (diagonal (d r) * H) (diagonal (d R) * H)).trans ?_
    rw [← onQubits_sub, ← Matrix.sub_mul]
    have h9 := (norm_onQubits_le Fin.castSuccEmb _).trans h8
    have h10 : ‖diagonal (d r) * H‖ ≤ 1 := norm_mul_le_one (h1 r) (norm_gate_le _)
    have h11 : ‖onQubits Fin.castSuccEmb (run (qft R m))‖ ≤ 1 := (norm_onQubits_le _ _).trans (norm_le_one_of_unitary (run_unitary _))
    have h12 : ‖(diagonal (d r) - diagonal (d R)) * H‖ ≤ m * c :=
      (l2_opNorm_mul _ _).trans ((mul_le_mul h2 (norm_gate_le _) (norm_nonneg _) (by positivity)).trans (by rw [mul_one]))
    have h13 : 0 ≤ ‖run (qft r m) - run (qft R m)‖ := norm_nonneg _
    calc _ ≤ (m ^ 2 * c) * 1 + 1 * (m * c) := add_le_add (mul_le_mul (h9) h10 (norm_nonneg _) (by positivity)) (mul_le_mul h11 h12 (norm_nonneg _) zero_le_one)
      _ ≤ _ := by push_cast; nlinarith

/-! ### The reversal of the bits -/

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A swap of two qubits from three CNOT gates -/
def swapGates (a b : ι) (h : a ≠ b) : List (Gate ι) := [.cnot a b h, .cnot b a h.symm, .cnot a b h]

lemma run_swapGates {a b : ι} (h : a ≠ b) : run (swapGates a b h) = perm fun y => y ∘ Equiv.swap a b := by
  simp only [swapGates, run, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, cnot_matrix, perm_mul]
  congr 1; funext y q
  simp only [Function.comp_apply, Equiv.swap_apply_def]
  by_cases ha : q = a
  · subst ha; simp [Function.update_of_ne h, Function.update_of_ne h.symm, add_comm (y q), add_add_self]
  · by_cases hb : q = b
    · subst hb; simp [Function.update_of_ne h, ha]
      generalize y a = u; generalize y q = v; revert u v; decide
    · simp [ha, hb]

omit [DecidableEq ι] in
lemma perm_id : perm (id : Bits ι → Bits ι) = 1 := by ext x y; simp [perm, Matrix.one_apply]

end

lemma ne_rev {m : ℕ} {t : Fin m} (h : 2 * t.val + 1 < m) : t ≠ t.rev := fun h' => by
  have := congrArg Fin.val h'; rw [Fin.val_rev] at this; omega

/-- The swap of the qubits `t` and `m - 1 - t`, if `t` is in the first half -/
def swapRev {m : ℕ} (t : Fin m) : List (Gate (Fin m)) := if h : 2 * t.val + 1 < m then swapGates t t.rev (ne_rev h) else []

/-- The permutation of the qubits that `swapRev t` applies -/
def permRev {m : ℕ} (t : Fin m) : Equiv.Perm (Fin m) := if 2 * t.val + 1 < m then Equiv.swap t t.rev else 1

lemma run_swapRev {m : ℕ} : ∀ L : List (Fin m), run (L.flatMap swapRev) = perm fun y => y ∘ ⇑(L.map permRev).prod
  | [] => by simp [run]; rfl
  | t :: L => by
    rw [List.flatMap_cons, run_append, run_swapRev L, List.map_cons, List.prod_cons]
    unfold swapRev permRev
    split_ifs with h
    · rw [run_swapGates, perm_mul]; rfl
    · rw [run_nil, Matrix.mul_one]; rfl

lemma prod_permRev {m : ℕ} : ∀ L : List (Fin m), L.Nodup → ∀ q, (L.map permRev).prod q =
    if (q ∈ L ∧ 2 * q.val + 1 < m) ∨ (q.rev ∈ L ∧ 2 * q.rev.val + 1 < m) then q.rev else q
  | [], _, q => by simp
  | t :: L, h, q => by
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, prod_permRev L h.2 q]
    simp only [List.mem_cons]
    unfold permRev
    by_cases ht : 2 * t.val + 1 < m
    · have ht' : ¬2 * t.rev.val + 1 < m := by rw [Fin.val_rev]; omega
      rw [ite_eq_left ht]
      by_cases hq : (q ∈ L ∧ 2 * q.val + 1 < m) ∨ (q.rev ∈ L ∧ 2 * q.rev.val + 1 < m)
      · have h1 : q ≠ t := by rintro rfl; rcases hq with ⟨h2, -⟩ | ⟨-, h3⟩; exacts [h.1 h2, ht' h3]
        have h2 : q.rev ≠ t := by
          intro h2
          have h4 : q = t.rev := by rw [← h2, Fin.rev_rev]
          rcases hq with ⟨-, h3⟩ | ⟨h3, -⟩
          · exact ht' (h4 ▸ h3)
          · exact h.1 (h2 ▸ h3)
        rw [ite_eq_left hq, ite_eq_left (by tauto), Equiv.swap_apply_of_ne_of_ne h2 fun h3 => h1 (Fin.rev_injective h3)]
      · rw [ite_eq_right hq]
        by_cases h1 : q = t
        · subst h1; rw [Equiv.swap_apply_left, ite_eq_left (Or.inl ⟨Or.inl rfl, ht⟩)]
        · by_cases h2 : q = t.rev
          · subst h2; rw [Equiv.swap_apply_right, ite_eq_left (Or.inr ⟨Or.inl (Fin.rev_rev t), by rw [Fin.rev_rev]; exact ht⟩), Fin.rev_rev]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, ite_eq_right]
            rintro (⟨h3 | h3, h4⟩ | ⟨h3 | h3, h4⟩)
            · exact h1 h3
            · exact hq (.inl ⟨h3, h4⟩)
            · exact h2 (by rw [← h3, Fin.rev_rev])
            · exact hq (.inr ⟨h3, h4⟩)
    · rw [ite_eq_right ht, Equiv.Perm.one_apply]
      by_cases hq : (q ∈ L ∧ 2 * q.val + 1 < m) ∨ (q.rev ∈ L ∧ 2 * q.rev.val + 1 < m)
      · rw [ite_eq_left hq, ite_eq_left (by tauto)]
      · rw [ite_eq_right hq, ite_eq_right]
        rintro (⟨h3 | h3, h4⟩ | ⟨h3 | h3, h4⟩)
        · exact ht (h3 ▸ h4)
        · exact hq (.inl ⟨h3, h4⟩)
        · exact ht (h3 ▸ h4)
        · exact hq (.inr ⟨h3, h4⟩)

/-- The reversal of the bits with `3 ⌊m / 2⌋` CNOT gates -/
def revGates (m : ℕ) : List (Gate (Fin m)) := (List.finRange m).flatMap swapRev

lemma run_revGates (m : ℕ) : run (revGates m) = perm fun y => y ∘ Fin.rev := by
  rw [revGates, run_swapRev]
  congr 1; funext y; congr 1; funext q
  rw [prod_permRev _ (List.nodup_finRange m)]
  split_ifs with h
  · rfl
  · simp only [List.mem_finRange, true_and, not_or, not_lt] at h
    have h1 := Fin.val_rev q
    exact Fin.ext (by omega)

/-! ### The truncated Fourier transform -/

/-- **The truncated Fourier transform** on `m` qubits, without the phases with angles below `2π / 2^r` -/
def truncFourier (r m : ℕ) : List (Gate (Fin m)) := qft r m ++ revGates m

lemma comp_rev_rev {α : Type*} {m : ℕ} (x : Fin m → α) : x ∘ Fin.rev ∘ Fin.rev = x := by
  rw [Fin.rev_involutive.comp_self, Function.comp_id]

lemma truncFourier_apply (r m : ℕ) (x y : Bits (Fin m)) : run (truncFourier r m) x y = run (qft r m) (x ∘ Fin.rev) y := by
  rw [truncFourier, run_append, run_revGates, Matrix.mul_apply, Fintype.sum_eq_single (x ∘ Fin.rev)]
  · rw [perm, of_apply, Function.comp_assoc, comp_rev_rev, ite_eq_left rfl, one_mul]
  · intro w hw
    rw [perm, of_apply, ite_eq_right, zero_mul]
    rintro rfl; exact hw (by rw [Function.comp_assoc, comp_rev_rev])

lemma truncFourier_exact {r m : ℕ} (h : m ≤ r) : run (truncFourier r m) = fourier m := by
  ext x y; rw [truncFourier_apply, qft_exact h, Function.comp_assoc, comp_rev_rev]

lemma norm_truncFourier_sub_le (r m : ℕ) : ‖run (truncFourier r m) - fourier m‖ ≤ m ^ 2 * (2 * Real.pi / 2 ^ r) := by
  rw [← truncFourier_exact (le_max_right r m), truncFourier, truncFourier, run_append, run_append, ← Matrix.mul_sub]
  exact (l2_opNorm_mul _ _).trans ((mul_le_mul (norm_le_one_of_unitary (run_unitary _)) (qft_error (le_max_left r m) m)
    (norm_nonneg _) zero_le_one).trans (by rw [one_mul]))

lemma card_kept_le (r m : ℕ) : (kept r m).card ≤ r := by
  have h := Finset.card_le_card_of_injOn (fun t : Fin m => t.val) (s := kept r m) (t := Finset.Ico (m + 1 - r) m)
    (fun t ht => by rw [Finset.mem_coe, kept, Finset.mem_filter] at ht; rw [Finset.mem_coe, Finset.mem_Ico]; dsimp only; omega)
    (fun t _ t' _ h => Fin.ext h)
  rw [Nat.card_Ico] at h; omega

lemma length_qft (r : ℕ) : ∀ m, (qft r m).length ≤ m * (1 + 5 * r)
  | 0 => by simp [qft]
  | m + 1 => by
    have h1 := length_qft r m
    have h2 : ((kept r m).toList.flatMap fun t => cphase (angle' m t) (Fin.last m) t.castSucc (Fin.castSucc_lt_last t).ne').length = 5 * (kept r m).card := by
      rw [List.length_flatMap]; simp [cphase, mul_comm]
    have h3 := card_kept_le r m
    simp only [qft, List.length_append, List.length_cons, List.length_map, h2]
    nlinarith

lemma length_truncFourier (r m : ℕ) : (truncFourier r m).length ≤ m * (4 + 5 * r) := by
  have h1 := length_qft r m
  have h2 : (revGates m).length ≤ 3 * m := by
    rw [revGates, List.length_flatMap]
    refine (List.sum_le_length_nsmul _ 3 fun k hk => ?_).trans (by simp [mul_comm])
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hk
    unfold swapRev; split_ifs <;> simp [swapGates]
  rw [truncFourier, List.length_append]; nlinarith

/-- The truncated Fourier transform is an approximate Fourier transform. -/
lemma isFourier_truncFourier (κ : Type*) [Fintype κ] [DecidableEq κ] (r m : ℕ) :
    IsFourier (onQubits (.inl : Fin m ↪ Fin m ⊕ κ) (run (truncFourier r m))) (m ^ 2 * (2 * Real.pi / 2 ^ r)) := by
  refine ⟨onQubits_unitary _ (run_unitary _), fun φ => ?_⟩
  have h1 : (pad (Fin m) κ)ᴴ * pad (Fin m) κ = 1 := by
    ext x y; rw [padH_mul, pad, of_apply, Matrix.one_apply]
    by_cases h : x = y
    · simp [h]
    · simp only [h, ite_false]; rw [ite_eq_right]; intro h2; exact h (by simpa using congrArg (· ∘ Sum.inl) h2)
  rw [← pad_mulVec, ← pad_mulVec, mulVec_mulVec, mulVec_mulVec, Exact.onQubits_inl_mul_pad, ← sub_mulVec, ← Matrix.mul_sub]
  refine (l2_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact (l2_opNorm_mul _ _).trans ((mul_le_mul (norm_le_one_of_unitary h1) (norm_truncFourier_sub_le r m) (norm_nonneg _) zero_le_one).trans
    (by rw [one_mul]))

lemma IsFourier.mono {m : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ] {G : Matrix (Bits (Fin m ⊕ κ)) (Bits (Fin m ⊕ κ)) ℂ}
    {δ ε : ℝ} (h : IsFourier G δ) (hδ : δ ≤ ε) : IsFourier G ε :=
  ⟨h.1, fun φ => (h.2 φ).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _))⟩

/-! ### Circuits of gates from circuits with Fourier transforms -/

section

variable {m : ℕ} {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The gates of an element of a circuit, if the gates `L` implement the Fourier transform -/
def Op.gates (L : List (Gate (Fin m ⊕ κ))) : Op m ι → List (Gate (ι ⊕ κ))
  | gate g => [g.map .inl]
  | fourier e => L.map (Gate.map (e.sumMap (.refl κ)))
  | fourierInv e => (L.map Gate.inv).reverse.map (Gate.map (e.sumMap (.refl κ)))

lemma run_gates (L : List (Gate (Fin m ⊕ κ))) : ∀ o : Op m ι, run (o.gates L) = o.matrix (run L)
  | .gate g => by simp [Op.gates, run, Op.matrix, Gate.map_matrix]
  | .fourier e => run_map _ L
  | .fourierInv e => by rw [Op.gates, run_map, run_inv]; rfl

lemma runWith_run (L : List (Gate (Fin m ⊕ κ))) : ∀ c : List (Op m ι), runWith (run L) c = run (c.flatMap (Op.gates L))
  | [] => rfl
  | o :: c => by rw [runWith_cons, List.flatMap_cons, run_append, runWith_run L c, run_gates]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
lemma length_gates (L : List (Gate (Fin m ⊕ κ))) :
    ∀ c : List (Op m ι), (c.flatMap (Op.gates L)).length = furtherGates c + fourierCount c * L.length
  | [] => by simp [furtherGates, fourierCount]
  | o :: c => by
    rw [List.flatMap_cons, List.length_append, length_gates L c]
    cases o <;> simp [Op.gates, furtherGates, fourierCount, List.countP_cons, Op.isFourier] <;> ring

end

/-! ### Corollary 2 (a) -/

variable {α β : ℝ}

/-- A circuit of gates with the truncated Fourier transform -/
lemma exists_gates (hα : -1 < α) (hβ : -1 < β) : ∃ (M : ℕ) (C : ℝ), 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∀ r : ℕ, (n + 1) ^ 2 * (2 * Real.pi / 2 ^ r) ≤ ε / C → ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι)
      (l : List (Gate ι)), l.length ≤ C * (n + Real.logb 2 (1 / ε) ^ 3) + M * ((n + 1) * (4 + 5 * r)) ∧
        Implements i i (run l) (V α β (2 ^ n)) ε := by
  obtain ⟨M, C, hC, h⟩ := jacobi_transform hα hβ
  refine ⟨M, C, hC, fun n hn ε hε hε' r hr => ?_⟩
  obtain ⟨a, c, hM, hc, -, h⟩ := h n hn ε hε hε'
  let L := (truncFourier r (n + 1)).map (Gate.map (.inl : Fin (n + 1) ↪ Fin (n + 1) ⊕ Empty))
  have hG : IsFourier (run L) (ε / C) := by
    rw [run_map]; exact (isFourier_truncFourier Empty r (n + 1)).mono (by exact_mod_cast hr)
  refine ⟨_, inferInstance, inferInstance, dataReg (Fin n) (Fin a) Empty, c.flatMap (Op.gates L), ?_, ?_⟩
  · rw [length_gates, hM, List.length_map]
    have := length_truncFourier r (n + 1)
    push_cast
    gcongr
    exact_mod_cast this
  · rw [← runWith_run]; exact h Empty (run L) hG

/-- **Corollary 2 (a): gate counts with the truncated Fourier transform.** Under the assumptions of Theorem 1, the
circuit has `O(n log(n/ε) + log³(1/ε))` gates. -/
theorem gate_count (hα : -1 < α) (hβ : -1 < β) : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 4 →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι) (l : List (Gate ι)),
      l.length ≤ C * (n * Real.logb 2 (n / ε) + Real.logb 2 (1 / ε) ^ 3) ∧ Implements i i (run l) (V α β (2 ^ n)) ε := by
  obtain ⟨M, C, hC, h⟩ := exists_gates hα hβ
  set c₁ := Real.logb 2 (2 * Real.pi * (C + 1))
  have hc₁ : 0 ≤ c₁ := Real.logb_nonneg one_lt_two (by nlinarith [Real.pi_gt_three])
  refine ⟨C + M * (40 + 10 * c₁), fun n hn ε hε hε' => ?_⟩
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  set ℓ := Real.logb 2 n
  set L := Real.logb 2 (1 / ε)
  have hℓ : 1 ≤ ℓ := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by rw [Real.rpow_one]; exact hn')
  have hL : 2 ≤ L := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by
    rw [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, le_div_iff₀ hε]; linarith)
  have hsplit : Real.logb 2 (n / ε) = ℓ + L := by
    rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)]
  set x := 2 * Real.pi * (C + 1) * ((n + 1) ^ 2 * (1 / ε))
  have hx0 : 0 < x := by positivity
  have hx : Real.logb 2 x = c₁ + 2 * Real.logb 2 (n + 1) + L := by
    rw [Real.logb_mul (x := 2 * Real.pi * (C + 1)) (by positivity) (by positivity),
      Real.logb_mul (x := ((n : ℝ) + 1) ^ 2) (by positivity) (by positivity), Real.logb_pow]; push_cast; ring
  have hn1 : Real.logb 2 (n + 1) ≤ 1 + ℓ := by
    have : Real.logb 2 (2 * n) = 1 + ℓ := by rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one one_lt_two]
    rw [← this]; exact Real.logb_le_logb_of_le one_lt_two (by positivity) (by linarith)
  set r := ⌈Real.logb 2 x⌉₊
  have hr : (r : ℝ) ≤ c₁ + 3 + 2 * ℓ + L := by
    have h1 : (1 : ℝ) ≤ x := by
      have h4 : (1 : ℝ) ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
      have h5 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
      have h6 : (1 : ℝ) ≤ 2 * Real.pi * (C + 1) := by nlinarith [Real.pi_gt_three]
      exact one_le_mul_of_one_le_of_one_le h6 (one_le_mul_of_one_le_of_one_le h5 h4)
    have := Nat.ceil_lt_add_one (Real.logb_nonneg one_lt_two h1)
    linarith
  obtain ⟨ι, _, _, i, l, hl, hi⟩ := h n hn ε hε hε' r (by
    have h2 : x ≤ 2 ^ r := by
      rw [← Real.rpow_natCast]
      calc x = 2 ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
        _ ≤ 2 ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    have h3 : ε * x = 2 * Real.pi * (C + 1) * (n + 1) ^ 2 := by simp only [x]; field_simp
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hC]
    nlinarith [mul_le_mul_of_nonneg_left h2 hε.le, Real.pi_pos, sq_nonneg ((n : ℝ) + 1)])
  refine ⟨ι, _, _, i, l, hl.trans ?_, hi⟩
  rw [hsplit]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have e1 : ((n : ℝ) + 1) * (4 + 5 * r) ≤ (40 + 10 * c₁) * (n * (ℓ + L)) := by
    have : 0 ≤ (n : ℝ) * (20 * ℓ + 30 * L - 38 + 10 * c₁ * (ℓ + L - 1)) := mul_nonneg (by positivity) (by nlinarith)
    nlinarith
  have e2 : (0 : ℝ) ≤ C * (n * (ℓ + L - 1)) := mul_nonneg hC.le (mul_nonneg (by positivity) (by linarith))
  have e3 : (0 : ℝ) ≤ M * (40 + 10 * c₁) * L ^ 3 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left e1 hM]

/-- **Corollary 2 (a) at a fixed error**: `O(n log n)` gates. -/
theorem gate_count_fixed (hα : -1 < α) (hβ : -1 < β) {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 4) : ∃ C : ℝ, ∀ n : ℕ, 2 ≤ n →
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (i : Fin n ↪ ι) (l : List (Gate ι)),
      l.length ≤ C * (n * Real.logb 2 n) ∧ Implements i i (run l) (V α β (2 ^ n)) ε := by
  obtain ⟨C, h⟩ := gate_count hα hβ
  set L := Real.logb 2 (1 / ε)
  have hL : 0 ≤ L := Real.logb_nonneg one_lt_two (by rw [le_div_iff₀ hε]; linarith)
  refine ⟨C * (1 + L + L ^ 3), fun n hn => ?_⟩
  obtain ⟨ι, _, _, i, l, hl, hi⟩ := h n hn ε hε hε'
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ : 1 ≤ Real.logb 2 n := (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).2 (by rw [Real.rpow_one]; exact hn')
  rw [div_eq_mul_one_div, Real.logb_mul (by positivity) (by positivity)] at hl
  refine ⟨ι, _, _, i, l, hl.trans ?_, hi⟩
  have h1 : 0 < (n : ℝ) * (Real.logb 2 n + L) + L ^ 3 := by positivity
  have hC : 0 ≤ C := by
    by_contra hC; rw [not_le] at hC
    linarith [(Nat.cast_nonneg l.length : (0 : ℝ) ≤ l.length), mul_neg_of_neg_of_pos hC h1]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC
  have h2 : (n : ℝ) * L ≤ L * (n * Real.logb 2 n) := by nlinarith [mul_nonneg hL (by positivity : (0 : ℝ) ≤ n)]
  have h3 : L ^ 3 ≤ L ^ 3 * (n * Real.logb 2 n) := le_mul_of_one_le_right (by positivity) (by nlinarith)
  nlinarith

end Jacobi
