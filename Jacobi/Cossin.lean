import Jacobi.Circuits

open Matrix
open scoped ComplexOrder

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

variable {n : ℕ}

/-! ### The cosine and the sine transform from one Fourier transform -/

/-- The top qubit -/
abbrev hi (x : Bits (Fin (n + 1))) : Fin 2 := x (Fin.last n)

/-- The other qubits -/
abbrev lo (x : Bits (Fin (n + 1))) : Bits (Fin n) := fun t => x t.castSucc

lemma label_hi_lo (x : Bits (Fin (n + 1))) : (label x : ℝ) = label (lo x) + 2 ^ n * (hi x).val := by
  rw [label_eq, label_eq, Fin.sum_univ_castSucc]; simp [mul_comm]

/-- The angle `πκ(j + 1/2)/N` -/
def ang (n κ j : ℕ) : ℝ := Real.pi * κ * (j + 1 / 2) / 2 ^ n

/-- The entries of the cosine transform (`s = 0`) and of the sine transform (`s = 1`) -/
def cs (n : ℕ) (s : Fin 2) (k j : ℕ) : ℝ :=
  if k = 0 then (if s = 0 then 1 else (-1) ^ j) / √(2 ^ n) else √2 / √(2 ^ n) * (if s = 0 then Real.cos else Real.sin) (ang n k j)

/-- The cosine transform if the top qubit is `0`, and the sine transform if it is `1` -/
def cosSin (n : ℕ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ :=
  .of fun x y => if hi x = hi y then (cs n (hi y) (label (lo x)) (label (lo y)) : ℂ) else 0

/-- Before the Fourier transform: the Hadamard gate on the top qubit, and CNOT gates from the top qubit to the others -/
def preM (n : ℕ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ :=
  .of fun x z => (1 / √2 : ℝ) * ((if x = fold 0 (lo z) then 1 else 0) + sg (hi z) * (if x = fold 1 (lo z) then 1 else 0))

/-- The phases `e^(iπκ/2N)` -/
def phM (n : ℕ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ :=
  diagonal fun x => Complex.exp ((Real.pi * label x / 2 ^ (n + 1) : ℝ) * Complex.I)

lemma label_fold_zero (j : Bits (Fin n)) : (label (fold 0 j) : ℝ) = label j := by
  rw [label_fold]; simp [sg]

lemma label_fold_one (j : Bits (Fin n)) : (label (fold 1 j) : ℝ) = 2 ^ (n + 1) - 1 - label j := by
  rw [label_fold]; simp [sg]; ring

lemma phM_fourier_preM (κ z : Bits (Fin (n + 1))) : (phM n * fourier (n + 1) * preM n) κ z =
    (1 / √(2 ^ n) : ℝ) * (if hi z = 0 then (Real.cos (ang n (label κ) (label (lo z))) : ℂ)
      else Complex.I * Real.sin (ang n (label κ) (label (lo z)))) := by
  set θ := ang n (label κ) (label (lo z))
  have e0 : Complex.exp ((Real.pi * label κ / 2 ^ (n + 1) : ℝ) * Complex.I) *
      Complex.exp ((2 * Real.pi * (label κ * label (fold 0 (lo z))) / 2 ^ (n + 1) : ℝ) * Complex.I) = Complex.exp (θ * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; rw [label_fold_zero]; simp only [θ, ang]; push_cast; field_simp; ring
  have e1 : Complex.exp ((Real.pi * label κ / 2 ^ (n + 1) : ℝ) * Complex.I) *
      Complex.exp ((2 * Real.pi * (label κ * label (fold 1 (lo z))) / 2 ^ (n + 1) : ℝ) * Complex.I) = Complex.exp (-θ * Complex.I) := by
    rw [← Complex.exp_add, ← mul_one (Complex.exp (-θ * Complex.I)), ← Complex.exp_nat_mul_two_pi_mul_I (label κ), ← Complex.exp_add]
    congr 1; rw [label_fold_one]; simp only [θ, ang]; push_cast; field_simp; ring
  have h2 : (1 / √(2 ^ (n + 1)) : ℝ) = 1 / √2 * (1 / √(2 ^ n)) := by
    rw [pow_succ, Real.sqrt_mul (by positivity)]; field_simp
  rw [Matrix.mul_apply]
  simp only [diagonal_mul, phM, fourier, preM, of_apply, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : Complex.exp (θ * Complex.I) + Complex.exp (-θ * Complex.I) = 2 * Complex.cos θ := by rw [Complex.two_cos]
  have h4 : Complex.exp (θ * Complex.I) - Complex.exp (-θ * Complex.I) = 2 * (Complex.I * Complex.sin θ) := by
    rw [← mul_assoc, mul_comm 2, mul_assoc, Complex.two_sin]; ring_nf; rw [Complex.I_sq]; ring
  rw [h2]
  calc _ = ((1 / √2 : ℝ) * (1 / √2 * (1 / √(2 ^ n)) : ℝ) : ℂ) * (Complex.exp ((Real.pi * label κ / 2 ^ (n + 1) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * (label κ * label (fold 0 (lo z))) / 2 ^ (n + 1) : ℝ) * Complex.I) +
        sg (hi z) * (Complex.exp ((Real.pi * label κ / 2 ^ (n + 1) : ℝ) * Complex.I) *
        Complex.exp ((2 * Real.pi * (label κ * label (fold 1 (lo z))) / 2 ^ (n + 1) : ℝ) * Complex.I))) := by push_cast; ring
    _ = _ := by
      rw [e0, e1]
      have h5 : ((1 / √2 : ℝ) * (1 / √2 * (1 / √(2 ^ n))) : ℝ) = (1 / √(2 ^ n)) / 2 := by
        have : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
        field_simp; rw [this]
      rw [← Complex.ofReal_mul, h5]
      split_ifs with h
      · rw [h, show sg 0 = 1 by simp [sg]]; push_cast; rw [one_mul, h3]; ring
      · rw [show hi z = 1 by omega, show sg 1 = -1 by simp [sg]]; push_cast
        rw [neg_one_mul, ← sub_eq_add_neg, h4]; ring

/-! ### After the Fourier transform -/

/-- Is one of the qubits below `t` in the state `1`? -/
def por (r : Bits (Fin n)) (t : ℕ) : Fin 2 := if ∃ t' : Fin n, (t' : ℕ) < t ∧ r t' = 1 then 1 else 0

/-- The digits of `-r mod 2^n` -/
def negB (r : Bits (Fin n)) : Bits (Fin n) := fun t => r t + por r t

lemma label_eq_zero_iff (r : Bits (Fin n)) : label r = 0 ↔ r = 0 := by
  rw [label, finFunctionFinEquiv_apply, Finset.sum_eq_zero_iff]
  simp only [Finset.mem_univ, true_imp_iff, mul_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero, false_and, or_false, funext_iff,
    Pi.zero_apply, Fin.val_eq_zero_iff]

lemma label_tail (r : Bits (Fin (n + 1))) : (label r : ℝ) = (r 0).val + 2 * label (Fin.tail r) := by
  rw [label_eq, label_eq, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ, Fin.tail]
  congr 1; exact Finset.sum_congr rfl fun t _ => by ring

lemma label_compl (r : Bits (Fin n)) : (label (fun t => r t + 1) : ℝ) = 2 ^ n - 1 - label r := by
  rw [label_eq, label_eq, ← sum_two_pow n, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  generalize r t = b; fin_cases b <;> norm_num

lemma por_succ (r : Bits (Fin (n + 1))) (t : ℕ) : por r (t + 1) = if r 0 = 1 then 1 else por (Fin.tail r) t := by
  have h : (∃ t' : Fin (n + 1), (t' : ℕ) < t + 1 ∧ r t' = 1) ↔ r 0 = 1 ∨ ∃ t' : Fin n, (t' : ℕ) < t ∧ Fin.tail r t' = 1 := by
    simp only [Fin.exists_fin_succ, Fin.val_zero, Nat.zero_lt_succ, true_and, Fin.val_succ, Nat.add_lt_add_iff_right, Fin.tail]
  unfold por
  by_cases h0 : r 0 = 1
  · simp only [h, h0, true_or, ite_true]
  · simp only [h, h0, false_or, ite_false]

/-- The value of the qubit `t`, and `0` if there is no such qubit -/
def bitN (r : Bits (Fin n)) (t : ℕ) : Fin 2 := if h : t < n then r ⟨t, h⟩ else 0

lemma por_zero (r : Bits (Fin n)) : por r 0 = 0 := by simp [por]

lemma por_step (r : Bits (Fin n)) (t : ℕ) : por r (t + 1) = por r t + bitN r t + por r t * bitN r t := by
  have h : (∃ t' : Fin n, (t' : ℕ) < t + 1 ∧ r t' = 1) ↔ (∃ t' : Fin n, (t' : ℕ) < t ∧ r t' = 1) ∨ bitN r t = 1 := by
    constructor
    · rintro ⟨t', h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h3 | h3
      · exact .inl ⟨t', h3, h2⟩
      · right; subst h3; simp [bitN, h2]
    · rintro (⟨t', h1, h2⟩ | h1)
      · exact ⟨t', by omega, h2⟩
      · unfold bitN at h1; split_ifs at h1 with h2
        · exact ⟨⟨t, h2⟩, by simp, h1⟩
        · exact absurd h1 (by decide)
  unfold por; rw [if_congr h rfl rfl]
  generalize bitN r t = c
  by_cases h1 : ∃ t' : Fin n, (t' : ℕ) < t ∧ r t' = 1
  · simp only [h1, true_or, ite_true]; fin_cases c <;> decide
  · simp only [h1, false_or, ite_false]; fin_cases c <;> decide

lemma label_negB : ∀ {n : ℕ} (r : Bits (Fin n)), r ≠ 0 → (label (negB r) : ℝ) = 2 ^ n - label r
  | 0, r, h => absurd (funext fun t => t.elim0) h
  | n + 1, r, h => by
    have h0 : negB r 0 = r 0 := by simp [negB, por]
    have h1 : Fin.tail (negB r) = if r 0 = 1 then (fun t => Fin.tail r t + 1) else negB (Fin.tail r) := by
      funext t; simp only [Fin.tail, negB, Fin.val_succ, por_succ]; split_ifs <;> rfl
    rw [label_tail, label_tail r, h0, h1]
    split_ifs with h2
    · rw [label_compl, h2]; simp only [Fin.val_one, Nat.cast_one]; ring
    · have h3 : Fin.tail r ≠ 0 := fun h3 => h (funext fun t => by
        refine Fin.cases ?_ (fun t => ?_) t
        · generalize hb : r 0 = b at h2; fin_cases b; exacts [rfl, absurd rfl h2]
        · exact congrFun h3 t)
      rw [label_negB _ h3, show r 0 = 0 by generalize r 0 = b at h2; fin_cases b; exacts [rfl, absurd rfl h2]]
      simp only [Fin.val_zero, Nat.cast_zero]; ring

lemma bitN_negB (r : Bits (Fin n)) {t : ℕ} (ht : t < n) : bitN (negB r) t = bitN r t + por r t := by
  simp only [bitN, ht, dite_true, negB]

lemma por_negB (r : Bits (Fin n)) : ∀ t, por (negB r) t = por r t
  | 0 => by rw [por_zero, por_zero]
  | t + 1 => by
    rw [por_step, por_step r, por_negB r t]
    by_cases ht : t < n
    · rw [bitN_negB r ht]
      generalize por r t = a; generalize bitN r t = c
      fin_cases a <;> fin_cases c <;> decide
    · simp [bitN, ht]

lemma negB_negB (r : Bits (Fin n)) : negB (negB r) = r := funext fun t => by
  rw [negB, por_negB, negB, add_assoc]
  generalize por r t = a; generalize r t = b
  fin_cases a <;> fin_cases b <;> rfl

lemma negB_zero : negB (0 : Bits (Fin n)) = 0 := funext fun t => by simp [negB, por]

/-- The basis state with the top qubit `b` and the other qubits `k` -/
abbrev mk (b : Fin 2) (k : Bits (Fin n)) : Bits (Fin (n + 1)) := Fin.snoc (α := fun _ => Fin 2) k b

lemma hi_mk (b : Fin 2) (k : Bits (Fin n)) : hi (mk b k) = b := Fin.snoc_last (α := fun _ => Fin 2) _ _

lemma lo_mk (b : Fin 2) (k : Bits (Fin n)) : lo (mk b k) = k := funext fun _ => Fin.snoc_castSucc (α := fun _ => Fin 2) _ _ _

lemma mk_hi_lo (x : Bits (Fin (n + 1))) : mk (hi x) (lo x) = x := Fin.snoc_init_self (α := fun _ => Fin 2) x

/-- The negation of the other qubits if the top qubit is `1` -/
def negMap (x : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) := mk (hi x) (if hi x = 1 then negB (lo x) else lo x)

def negM (n : ℕ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ := .of fun x y => if y = negMap x then 1 else 0

lemma negM_mul (M : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ) (x z : Bits (Fin (n + 1))) :
    (negM n * M) x z = M (negMap x) z := by
  simp [Matrix.mul_apply, negM]

/-- The gate `XH` on the top qubit if the other qubits are not all `0` -/
def xhM (n : ℕ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ :=
  .of fun x y => if lo x = lo y then (if lo y = 0 then (if hi x = hi y then 1 else 0)
    else ((if hi x = 0 ∧ hi y = 1 then -1 else 1) / √2 : ℝ)) else 0

lemma xhM_mul (M : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ) (x z : Bits (Fin (n + 1))) :
    (xhM n * M) x z = if lo x = 0 then M x z
      else ∑ b : Fin 2, ((if hi x = 0 ∧ b = 1 then -1 else 1) / √2 : ℝ) * M (mk b (lo x)) z := by
  rw [Matrix.mul_apply, ← (Fin.snocEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply, xhM, of_apply]
  simp only [lo_mk, hi_mk, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs with h
  · rw [Fintype.sum_eq_single (hi x) fun b hb => by simp [Ne.symm hb]]
    simp only [ite_true, one_mul]; exact congrArg (fun y => M y z) (mk_hi_lo x)
  · rfl

/-- The phase `-i` if the top qubit is `1` -/
def sdM (n : ℕ) : Matrix (Bits (Fin (n + 1))) (Bits (Fin (n + 1))) ℂ := diagonal fun x => if hi x = 1 then -Complex.I else 1

lemma label_mk (b : Fin 2) (k : Bits (Fin n)) : (label (mk b k) : ℝ) = label k + 2 ^ n * b.val := by
  rw [label_hi_lo, hi_mk, lo_mk]

lemma ang_compl (k j : ℕ) (hk : k ≤ 2 ^ (n + 1)) :
    ang n (2 ^ (n + 1) - k) j = (2 * j + 1 : ℕ) * Real.pi - ang n k j := by
  simp only [ang]; rw [Nat.cast_sub hk]; push_cast; field_simp; ring

lemma cos_odd_sub (m : ℕ) (θ : ℝ) : Real.cos ((2 * m + 1 : ℕ) * Real.pi - θ) = -Real.cos θ := by
  rw [Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Odd.neg_one_pow ⟨m, rfl⟩]; ring

lemma sin_odd_sub (m : ℕ) (θ : ℝ) : Real.sin ((2 * m + 1 : ℕ) * Real.pi - θ) = Real.sin θ := by
  rw [Real.sin_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Odd.neg_one_pow ⟨m, rfl⟩]; ring

/-- **The cosine and the sine transform.** -/
lemma cosSin_eq : sdM n * xhM n * negM n * (phM n * fourier (n + 1) * preM n) = cosSin n := by
  ext x z
  obtain ⟨b, k, rfl⟩ : ∃ b k, x = mk b k := ⟨hi x, lo x, (mk_hi_lo x).symm⟩
  obtain ⟨s, l, rfl⟩ : ∃ s l, z = mk s l := ⟨hi z, lo z, (mk_hi_lo z).symm⟩
  rw [Matrix.mul_assoc, Matrix.mul_assoc, sdM, diagonal_mul, xhM_mul]
  simp only [negM_mul, phM_fourier_preM, cosSin, of_apply, hi_mk, lo_mk, negMap, Fin.sum_univ_two]
  have h2 : (2 : ℝ) / √2 = √2 := Real.div_sqrt
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  by_cases hk : k = 0
  · rw [ite_eq_left hk]
    subst hk
    simp only [negB_zero, ite_self]
    have h0 : ang n (label (mk 0 (0 : Bits (Fin n)))) (label l) = 0 := by
      rw [ang, label_mk, (label_eq_zero_iff _).2 rfl]; simp
    have h1 : ang n (label (mk 1 (0 : Bits (Fin n)))) (label l) = (label l : ℕ) * Real.pi + Real.pi / 2 := by
      rw [ang, label_mk, (label_eq_zero_iff _).2 rfl]; simp only [Fin.val_one, Nat.cast_one]; field_simp; ring
    have h3 : label (0 : Bits (Fin n)) = 0 := (label_eq_zero_iff _).2 rfl
    fin_cases b <;> fin_cases s <;>
      simp [h0, h1, h3, cs, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    ring_nf; simp
  · rw [ite_eq_right hk]
    have hK : label k ≠ 0 := fun h => hk ((label_eq_zero_iff k).1 h)
    obtain ⟨θ, hθ⟩ : ∃ θ, ang n (label k) (label l) = θ := ⟨_, rfl⟩
    have h0 : ang n (label (mk 0 k)) (label l) = θ := by rw [← hθ, ang, ang, label_mk]; simp
    have h1 : ang n (label (mk 1 (negB k))) (label l) = (2 * label l + 1 : ℕ) * Real.pi - θ := by
      rw [← hθ, ang, ang, label_mk, label_negB k hk]; simp only [Fin.val_one, Nat.cast_one]; push_cast; field_simp; ring
    have c1 : Real.cos (ang n (label (mk 1 (negB k))) (label l)) = -Real.cos θ := by rw [h1, cos_odd_sub]
    have s1 : Real.sin (ang n (label (mk 1 (negB k))) (label l)) = Real.sin θ := by rw [h1, sin_odd_sub]
    have hs : (√2 : ℂ) * √2 = 2 := by exact_mod_cast Real.mul_self_sqrt two_pos.le
    have hinv : ((√2 : ℝ) : ℂ)⁻¹ = √2 / 2 := by
      have : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'
      field_simp; rw [sq, hs]
    fin_cases b <;> fin_cases s <;> simp [h0, c1, s1, cs, hK, hθ, hinv, div_eq_mul_inv] <;> ring_nf
    simp [Complex.I_sq]

lemma negMap_negMap (x : Bits (Fin (n + 1))) : negMap (negMap x) = x := by
  simp only [negMap, hi_mk, lo_mk]
  split_ifs with h
  · rw [negB_negB, mk_hi_lo]
  · exact mk_hi_lo x

/-! ### Gates for each factor -/

section Gates

variable {ι κ X : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- A layer of NOT gates on the qubits `d t`, controlled by functions of the register `b`, permutes the basis states. -/
lemma notLayer_mul_basis {s : ℕ} (b : κ ↪ ι) (d : Fin s ↪ ι) (hbd : ∀ a t, b a ≠ d t) (f : Fin s → Bits κ → Fin 2) :
    ∀ (js : List (Fin s)) (_ : js.Nodup) (g : X → Bits ι),
    ((js.map fun t => (f t, Ctrl.refl 1 (d t))).map (Ctrl.pull b)).reverse.prod * basis g =
      basis fun x => Function.extend d (fun t => g x (d t) + if t ∈ js then f t (g x ∘ b) else 0) (g x)
  | [], _, g => by
    simp only [List.map_nil, List.reverse_nil, List.prod_nil, Matrix.one_mul, List.not_mem_nil, ite_false, add_zero]
    congr 1; funext x q
    by_cases h : ∃ t, d t = q
    · obtain ⟨t, rfl⟩ := h; rw [d.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ h]
  | t :: js, h, g => by
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 h
    rw [List.map_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, Matrix.mul_assoc, Ctrl.pull,
      refl_not_mul_basis, notLayer_mul_basis b d hbd f js h2]
    congr 1; funext x q
    have h3 : Function.update (g x) (d t) (g x (d t) + f t (g x ∘ b)) ∘ b = g x ∘ b :=
      funext fun a => Function.update_of_ne (hbd a t) _ _
    simp only [h3]
    by_cases h : ∃ t', d t' = q
    · obtain ⟨t', rfl⟩ := h
      rw [d.injective.extend_apply, d.injective.extend_apply]
      by_cases ht : t' = t
      · subst ht; simp [h1]
      · rw [Function.update_of_ne (d.injective.ne ht)]; simp [ht]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h, Function.update_of_ne (fun h' => h ⟨t, h'.symm⟩)]

/-- Adds `h t` to the qubit `d t`, for every `t` -/
def xorAt {s : ℕ} (d : Fin s ↪ ι) (h : Fin s → Fin 2) (y : Bits ι) : Bits ι := Function.extend d (fun t => y (d t) + h t) y

/-- A layer of NOT gates as a circuit: the targets `d t` are controlled by functions of the register `b`. -/
lemma exact_notLayer {m s r w : ℕ} {g : ℝ} {F : Set (Bits κ → Fin 2)} (h : Avail m F g r w) (b : κ ↪ ι) (d : Fin s ↪ ι)
    (hbd : ∀ a t, b a ≠ d t) (f : Fin s → Bits κ → Fin 2) (hf : ∀ t, f t ∈ F) :
    ∃ K : Matrix (Bits ι) (Bits ι) ℂ, Exact m K 0 (2 * g + 3 * s) (r + w) ∧
      ∀ G : X → Bits ι, K * basis G = basis fun x => xorAt d (fun t => f t (G x ∘ b)) (G x) := by
  refine ⟨_, (h.layer b ((List.finRange s).map fun t => (f t, Ctrl.refl 1 (d t)))
    (by simpa [Ctrl.Avoids] using fun t => ⟨hf t, fun a => hbd a t⟩)).mono (by simp) le_rfl, fun G => ?_⟩
  rw [notLayer_mul_basis b d hbd f _ (List.nodup_finRange s)]
  simp only [List.mem_finRange, ite_true, xorAt]

/-- Phases that are controlled by functions of the register `b` -/
lemma prod_phases (b : κ ↪ ι) : ∀ l : List ((Bits κ → Fin 2) × ℝ),
    ((l.map fun p => (p.1, Ctrl.phase p.2)).map (Ctrl.pull b)).reverse.prod =
      diagonal fun x : Bits ι => Complex.exp (((l.map fun p => ((p.1 (x ∘ b)).val : ℝ) * p.2).sum : ℝ) * Complex.I)
  | [] => by simp
  | p :: l => by
    rw [List.map_cons, List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, prod_phases b l, Ctrl.pull,
      Ctrl.matrix, diagonal_mul_diagonal]
    congr 1; funext x
    rw [List.map_cons, List.sum_cons]
    generalize p.1 (x ∘ b) = a
    obtain rfl | rfl : a = 0 ∨ a = 1 := by revert a; decide
    · simp
    · rw [ite_eq_left rfl, show ((1 : Fin 2).val : ℝ) = 1 from Nat.cast_one, one_mul, ← Complex.exp_add]
      congr 1; push_cast; ring

lemma basis_mul_apply {f : Bits ι → Bits ι} (hf : ∀ x, f (f x) = x) (M : Matrix (Bits ι) X ℂ) (x : Bits ι) (z : X) :
    (basis f * M) x z = M (f x) z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (f x)]
  · rw [basis, of_apply, ite_eq_left (hf x).symm, one_mul]
  · intro y _ hy; rw [basis, of_apply, ite_eq_right fun h => hy (by rw [h, hf]), zero_mul]
  · simp

lemma basis_id : basis (id : Bits ι → Bits ι) = 1 := by
  ext x y; simp [basis, Matrix.one_apply]

lemma hasConst_wires : HasConst (wires κ) := ⟨.inr (by simp), .inr (by simp)⟩

/-- The digits below each position contain a `1`: a chain of OR gates -/
lemma comp_por (e : Fin n → κ) : Comp (wires κ) (n * 3) {f | ∃ j < n, f = fun y => por (fun t => y (e t)) (j + 1)} :=
  Comp.loop (f := fun j (y : Bits κ) => por (fun t => y (e t)) (j + 1)) n fun j hj G hG hG' => by
    have hC : HasConst G := hasConst_wires.mono hG
    have hP : (fun y : Bits κ => por (fun t => y (e t)) j) ∈ G := by
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simpa [por_zero] using hC.1
      · have := hG' (j - 1) (by omega); rwa [Nat.sub_add_cancel hj0] at this
    have hR : (fun y : Bits κ => y (e ⟨j, hj⟩)) ∈ G := hG (.inl ⟨_, rfl⟩)
    have h1 : (fun y : Bits κ => por (fun t => y (e t)) (j + 1)) =
        fun y => (por (fun t => y (e t)) j + y (e ⟨j, hj⟩)) + por (fun t => y (e t)) j * y (e ⟨j, hj⟩) := by
      funext y; rw [por_step]; simp [bitN, hj]
    simp only [h1]
    exact (Comp.add hC (Comp.add hC (.var hP) (.var hR)) (Comp.mul hC (.var hP) (.var hR))).mono subset_rfl (by norm_num) subset_rfl

/-- The digits of `-r` if the qubit `c` is `1`, and of `r` otherwise -/
def negc (e : Fin n → κ) (c : κ) (t : Fin n) (y : Bits κ) : Fin 2 := y (e t) + y c * por (fun t' => y (e t')) t

lemma comp_negc (e : Fin n → κ) (c : κ) : Comp (wires κ) (n * 3 + n * 1) {f | ∃ t, f = negc e c t} := by
  refine ((comp_por e).trans (Comp.family (f := fun t (y : Bits κ) => if h : t < n then negc e c ⟨t, h⟩ y else 0) n fun t ht => ?_)).mono
    subset_rfl le_rfl ?_
  · have hw : (fun y : Bits κ => por (fun t' => y (e t')) t) ∈ wires κ ∪ {f | ∃ j < n, f = fun y => por (fun t => y (e t)) (j + 1)} := by
      rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact .inl (by simpa [por_zero] using hasConst_wires.1)
      · exact .inr ⟨t - 1, by omega, by rw [Nat.sub_add_cancel ht0]⟩
    have h1 : (fun y => if h : t < n then negc e c ⟨t, h⟩ y else 0) = fun y : Bits κ => y (e ⟨t, ht⟩) + y c * por (fun t' => y (e t')) t := by
      funext y; rw [dite_eq_left ht]; rfl
    rw [h1]
    exact Comp.step (.inl (.inl ⟨_, rfl⟩)) (.inl (.inl ⟨_, rfl⟩)) hw
  · rintro _ ⟨t, rfl⟩
    exact .inr ⟨t, t.2, by funext y; rw [dite_eq_left t.2]⟩

lemma comp_nz (e : Fin n → κ) : Comp (wires κ) (n * 3) {fun y => por (fun t => y (e t)) n} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Comp.of_subset (Set.singleton_subset_iff.2 (by simpa [por_zero] using hasConst_wires.1))
  · exact (comp_por e).mono subset_rfl le_rfl (Set.singleton_subset_iff.2 ⟨n - 1, by omega, by rw [Nat.sub_add_cancel hn]⟩)

end Gates

/-! ### The circuits of the factors -/

lemma exact_sdM : Exact (n + 1) (sdM n) 0 1 0 := by
  have h : Complex.exp ((-(Real.pi / 2) : ℝ) * Complex.I) = -Complex.I := by
    push_cast; rw [← neg_div]; exact Complex.exp_neg_pi_div_two_mul_I
  convert exact_phase (m := n + 1) (-(Real.pi / 2)) (Fin.last n) using 1
  ext x y
  simp only [sdM, Ctrl.matrix, diagonal_apply, h]

/-- The phases of `phM`, one for each qubit -/
def phL (n : ℕ) : List ((Bits (Fin (n + 1)) → Fin 2) × Ctrl (Fin (n + 1))) :=
  ((List.finRange (n + 1)).map fun t => ((fun y : Bits (Fin (n + 1)) => y t), Real.pi * 2 ^ (t : ℕ) / 2 ^ (n + 1))).map
    fun p => (p.1, Ctrl.phase p.2)

lemma phM_eq : phM n = ((phL n).map (Ctrl.pull (.refl _))).reverse.prod := by
  rw [phL, prod_phases]
  ext x y
  simp only [phM, diagonal_apply, List.map_map]
  congr 2
  rw [label_eq, ← Fin.sum_univ_def, Finset.mul_sum, Finset.sum_div]
  push_cast
  congr 1
  exact Finset.sum_congr rfl fun t _ => by simp only [Function.comp_apply, id]; push_cast; ring

lemma exact_phM : Exact (n + 1) (phM n) 0 (3 * (n + 1)) 0 := by
  have h := (Avail.wires (m := n + 1) (κ := Fin (n + 1))).layer (.refl _) (phL n) (by
    simp only [phL, List.map_map, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    exact fun t => ⟨⟨t, rfl⟩, trivial⟩)
  rw [phM_eq]
  refine h.mono ?_ le_rfl
  simp [phL]

section Rows

variable {X : Type*}

lemma refl_mul_apply (A : unitaryGroup (Fin 2) ℂ) (t : Fin (n + 1)) (f : Bits (Fin (n + 1)) → Fin 2)
    (M : Matrix (Bits (Fin (n + 1))) X ℂ) (x : Bits (Fin (n + 1))) (y : X) :
    ((Ctrl.refl A t).matrix f * M) x y = ∑ b, cond A (f (Function.update x t b)) (x t) b * M (Function.update x t b) y := by
  rw [Matrix.mul_apply, ← Fintype.sum_of_injective (fun b => Function.update x t b) (Function.update_injective x t)]
  · intro z hz
    rw [Ctrl.matrix, of_apply, ite_eq_right, zero_mul]
    exact fun h => hz ⟨z t, (agree_iff.1 fun q hq => (h q hq).symm).symm⟩
  · intro b
    rw [Ctrl.matrix, of_apply, ite_eq_left fun q hq => (Function.update_of_ne hq _ _).symm, Function.update_self]; rfl

end Rows

lemma agree_last_iff (x y : Bits (Fin (n + 1))) : (∀ q ≠ Fin.last n, x q = y q) ↔ lo x = lo y :=
  ⟨fun h => funext fun t => h _ (Fin.castSucc_lt_last t).ne, fun h q hq => by
    obtain ⟨t, rfl⟩ := Fin.exists_castSucc_eq.2 hq; exact congrFun h t⟩

lemma update_last (x : Bits (Fin (n + 1))) (b : Fin 2) : Function.update x (Fin.last n) b = mk b (lo x) := by
  rw [← mk_hi_lo x]; simp only [lo_mk, mk]; exact Fin.update_snoc_last (α := fun _ => Fin 2) _ _ _

lemma mk_inj {b b' : Fin 2} {k k' : Bits (Fin n)} : mk b k = mk b' k' ↔ b = b' ∧ k = k' :=
  ⟨fun h => ⟨by rw [← hi_mk b k, h, hi_mk], by rw [← lo_mk b k, h, lo_mk]⟩, fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩

lemma extend_castSucc (g : Bits (Fin n)) (x : Bits (Fin (n + 1))) : Function.extend Fin.castSucc g x = mk (hi x) g := by
  funext q
  refine Fin.lastCases ?_ (fun t => ?_) q
  · rw [Function.extend_apply' _ _ _ (fun ⟨t, h⟩ => (Fin.castSucc_lt_last t).ne h), hi, mk, Fin.snoc_last]
  · rw [(Fin.castSucc_injective n).extend_apply, mk, Fin.snoc_castSucc]

/-- The CNOT gates from the top qubit to the others -/
def cnF (x : Bits (Fin (n + 1))) : Bits (Fin (n + 1)) := fold (hi x) (lo x)

lemma cnF_cnF (x : Bits (Fin (n + 1))) : cnF (cnF x) = x := by
  have h (k : Bits (Fin n)) (b : Fin 2) : cnF (mk b k) = mk b (fun t => k t + b) := by
    simp only [cnF, hi_mk, lo_mk]; rfl
  rw [← mk_hi_lo x, h, h]
  congr 1; funext t; generalize lo x t = a; generalize hi x = c; fin_cases a <;> fin_cases c <;> rfl

lemma add_one_eq_iff (k l : Bits (Fin n)) : (fun t => k t + 1) = l ↔ k = fun t => l t + 1 := by
  simp only [funext_iff]
  exact forall_congr' fun t => by generalize k t = a; generalize l t = c; fin_cases a <;> fin_cases c <;> decide

/-- The Hadamard gate on the top qubit -/
def preL₁ (A : unitaryGroup (Fin 2) ℂ) : List ((Bits (Fin n) → Fin 2) × Ctrl (Fin (n + 1))) := [(fun _ => 1, Ctrl.refl A (Fin.last n))]

/-- The top qubit as a register -/
def topE : Unit ↪ Fin (n + 1) := ⟨fun _ => Fin.last n, fun a b _ => Subsingleton.elim a b⟩

/-- The CNOT gates from the top qubit to the others -/
def preL₂ (n : ℕ) : List ((Bits Unit → Fin 2) × Ctrl (Fin (n + 1))) :=
  (List.finRange n).map fun t => ((fun y : Bits Unit => y ()), Ctrl.refl 1 (Fin.castSuccEmb t))

lemma preL₂_eq : ((preL₂ n).map (Ctrl.pull topE)).reverse.prod = basis cnF := by
  rw [← Matrix.mul_one (List.prod _), ← basis_id, preL₂, notLayer_mul_basis _ _ (fun a t => (Fin.castSucc_lt_last t).ne') _ _
    (List.nodup_finRange n)]
  congr 1; funext x
  simp only [List.mem_finRange, ite_true, id, Fin.coe_castSuccEmb]
  rw [extend_castSucc]; rfl

lemma preM_eq {A : unitaryGroup (Fin 2) ℂ} (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)) :
    preM n = ((preL₂ n).map (Ctrl.pull topE)).reverse.prod * ((preL₁ A).map (Ctrl.pull Fin.castSuccEmb)).reverse.prod := by
  rw [preL₂_eq]
  ext x z
  rw [basis_mul_apply cnF_cnF]
  obtain ⟨b, k, rfl⟩ : ∃ b k, x = mk b k := ⟨hi x, lo x, (mk_hi_lo x).symm⟩
  obtain ⟨s, l, rfl⟩ : ∃ s l, z = mk s l := ⟨hi z, lo z, (mk_hi_lo z).symm⟩
  have h5 : cnF (mk b k) = mk b (fun t => k t + b) := by simp only [cnF, hi_mk, lo_mk]; rfl
  have hf (s' : Fin 2) (j : Bits (Fin n)) : fold s' j = mk s' (fun t => j t + s') := rfl
  have hm (b' : Fin 2) (k' : Bits (Fin n)) : mk b' k' (Fin.last n) = b' := hi_mk b' k'
  simp only [preL₁, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_singleton,
    Ctrl.pull, Ctrl.matrix, of_apply, h5, agree_last_iff, lo_mk, hm, preM, hf, mk_inj]
  rw [show ∑ c, A.1 b (c + 1) * star (A.1 s c) = cond A 1 b s from rfl, hA]
  fin_cases b <;> fin_cases s <;> simp [sg, add_one_eq_iff]

lemma exact_preM : Exact (n + 1) (preM n) 0 (5 + 3 * n) 2 := by
  obtain ⟨A, hA⟩ := exists_hadamard
  have h1 := (Avail.base (m := n + 1) (κ := Fin n)).layer Fin.castSuccEmb (preL₁ A)
    (by simp only [preL₁, List.mem_singleton, forall_eq]; exact ⟨.inr (by simp), fun a => (Fin.castSucc_lt_last a).ne⟩)
  have h2 := (Avail.wires (m := n + 1) (κ := Unit)).layer topE (preL₂ n) (by
      simp only [preL₂, List.mem_map, List.mem_finRange, true_and, forall_exists_index, forall_apply_eq_imp_iff]
      exact fun t => ⟨⟨(), rfl⟩, fun _ => (Fin.castSucc_lt_last t).ne'⟩)
  rw [preM_eq hA]
  refine (h1.mul (h2.mono le_rfl (by norm_num : 0 + 0 ≤ 2 + 0))).mono ?_ le_rfl
  simp only [preL₁, preL₂, List.length_map, List.length_finRange, List.length_singleton]; push_cast; linarith

lemma por_full (r : Bits (Fin n)) : por r n = if r = 0 then 0 else 1 := by
  unfold por
  by_cases h : r = 0
  · rw [ite_eq_left h, ite_eq_right]; rintro ⟨t, -, ht⟩; simp [h] at ht
  · rw [ite_eq_right h, ite_eq_left]
    obtain ⟨t, ht⟩ : ∃ t, r t ≠ 0 := by by_contra h'; push Not at h'; exact h (funext h')
    exact ⟨t, t.2, by generalize r t = b at ht; fin_cases b; exacts [absurd rfl ht, rfl]⟩

lemma two (b : Fin 2) : b = 0 ∨ b = 1 := by fin_cases b <;> simp

lemma refl_last_apply (A : unitaryGroup (Fin 2) ℂ) (f : Bits (Fin (n + 1)) → Fin 2) (x y : Bits (Fin (n + 1))) :
    (Ctrl.refl A (Fin.last n)).matrix f x y = if lo x = lo y then cond A (f y) (hi x) (hi y) else 0 := by
  rw [Ctrl.matrix, of_apply]; simp only [agree_last_iff]; rfl

lemma comp_lo (k : Bits (Fin n)) (b : Fin 2) : (fun t : Fin n => mk b k (Fin.castSuccEmb t)) = k := lo_mk b k

/-- The gates `H` and `X` on the top qubit if the other qubits are not all `0` -/
def xhL (A : unitaryGroup (Fin 2) ℂ) : List ((Bits (Fin n) → Fin 2) × Ctrl (Fin (n + 1))) :=
  [(fun y => por (fun t => y t) n, Ctrl.refl A (Fin.last n)), (fun y => por (fun t => y t) n, Ctrl.refl 1 (Fin.last n))]

lemma xhM_eq {A : unitaryGroup (Fin 2) ℂ} (hA : ∀ a a', cond A 1 a a' = if a = 1 ∧ a' = 1 then -(1 / √2 : ℝ) else (1 / √2 : ℝ)) :
    xhM n = ((xhL A).map (Ctrl.pull Fin.castSuccEmb)).reverse.prod := by
  ext x y
  have e (z : Bits (Fin (n + 1))) : (fun t => z (Fin.castSuccEmb t)) = lo z := rfl
  simp only [xhL, List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.prod_cons, List.prod_nil, Matrix.mul_one, Ctrl.pull]
  rw [refl_mul_apply]
  simp only [refl_last_apply, update_last, Function.comp_def, e, lo_mk, hi_mk, por_full, xhM, of_apply]
  by_cases hxy : lo x = lo y
  · by_cases h0 : lo y = 0
    · simp only [hxy, h0, ite_true, cond_zero, Fin.sum_univ_two, hi]
      rcases two (x (Fin.last n)) with ha | ha <;> rcases two (y (Fin.last n)) with hc | hc <;> simp [ha, hc]
    · simp only [hxy, h0, ite_true, ite_false, cond_one, hA, Fin.sum_univ_two, hi]
      rcases two (x (Fin.last n)) with ha | ha <;> rcases two (y (Fin.last n)) with hc | hc <;> simp [ha, hc, neg_div]
  · simp [hxy]

lemma exact_xhM : Exact (n + 1) (xhM n) 0 (8 + 36 * n) (2 + n * 3) := by
  obtain ⟨A, hA⟩ := exists_hadamard
  have h := (Avail.of_comp (m := n + 1) (comp_nz (κ := Fin n) fun t => t)).layer Fin.castSuccEmb (xhL A)
    (by simp [xhL, Ctrl.Avoids, (Fin.castSucc_lt_last _).ne])
  rw [xhM_eq hA]
  refine h.mono ?_ le_rfl
  simp [xhL]; ring_nf; rfl

/-! ### The negation of the low bits, with copies on further qubits -/

lemma two_add (a : Fin 2) : a + a = 0 := by fin_cases a <;> rfl

section Neg

variable {α β : Type*}

lemma xorAt_inr (h : Fin n → Fin 2) (x : Bits α) (c : Bits (Fin n)) :
    xorAt (Function.Embedding.inr : Fin n ↪ α ⊕ Fin n) h (Sum.elim x c) = Sum.elim x fun t => c t + h t := by
  funext q
  rcases q with a | t
  · exact Function.extend_apply' _ _ _ (by simp)
  · exact (Function.Embedding.injective _).extend_apply _ _ t

/-- The low bits of the main register -/
def loE : Fin n ↪ Fin (n + 1) ⊕ β := Fin.castSuccEmb.trans .inl

lemma xorAt_loE (h : Fin n → Fin 2) (x : Bits (Fin (n + 1))) (c : Bits β) :
    xorAt loE h (Sum.elim x c) = Sum.elim (mk (hi x) fun t => lo x t + h t) c := by
  funext q
  rcases q with q | t
  · induction q using Fin.lastCases with
    | last =>
      refine (Function.extend_apply' _ _ _ ?_).trans ?_
      · simp [loE, Fin.castSucc_ne_last]
      · simp [mk]
    | cast t =>
      refine ((Function.Embedding.injective _).extend_apply _ _ t).trans ?_
      simp [loE, mk, Fin.snoc_castSucc]
  · exact Function.extend_apply' _ _ _ (by simp [loE])

/-- The copy register and the top bit -/
def cpE : Fin n ⊕ Unit ↪ Fin (n + 1) ⊕ Fin n :=
  ⟨Sum.elim .inr fun _ => .inl (Fin.last n), by rintro (a | a) (b | b) h <;> simp_all⟩

lemma negc_negMap (x : Bits (Fin (n + 1))) : (fun t => negc Fin.castSucc (Fin.last n) t x) = lo (negMap x) := by
  funext t
  simp only [negc, negMap]
  split_ifs with h
  · rw [lo_mk, show x (Fin.last n) = 1 from h, one_mul]; rfl
  · rw [lo_mk, show x (Fin.last n) = 0 by rcases two (x (Fin.last n)) with h' | h'; exacts [h', absurd h' h], zero_mul,
      add_zero]

lemma negc_cpE (k : Bits (Fin n)) (b : Fin 2) (t : Fin n) :
    negc Sum.inl (Sum.inr ()) t (Sum.elim k fun _ => b) = negc Fin.castSucc (Fin.last n) t (mk b k) := by
  simp [negc, mk, Fin.snoc_castSucc]

lemma elim_comp_inr (x : Bits α) (c : Bits β) : Sum.elim x c ∘ ⇑(Function.Embedding.inr : β ↪ α ⊕ β) = c := rfl

lemma elim_comp_inl (x : Bits α) (c : Bits β) : Sum.elim x c ∘ ⇑(Function.Embedding.inl : α ↪ α ⊕ β) = x := rfl

lemma elim_comp_loE (x : Bits (Fin (n + 1))) (c : Bits β) : Sum.elim x c ∘ ⇑(loE : Fin n ↪ _) = lo x := rfl

lemma elim_comp_cpE (x : Bits (Fin (n + 1))) (c : Bits (Fin n)) : Sum.elim x c ∘ ⇑cpE = Sum.elim c fun _ => hi x := by
  funext q; rcases q with t | u <;> rfl

lemma mk_negMap (x : Bits (Fin (n + 1))) : mk (hi x) (lo (negMap x)) = negMap x := by
  simp only [negMap, lo_mk]

lemma negM_eq_basis : negM n = basis negMap := by
  ext x y
  simp only [negM, basis, of_apply]
  congr 1
  exact propext ⟨fun h => h ▸ (negMap_negMap x).symm, fun h => h ▸ (negMap_negMap y).symm⟩

lemma basis_mul_basis {γ δ X : Type*} [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ] (g : X → Bits γ)
    (f : Bits γ → Bits δ) : basis f * basis g = basis (f ∘ g) := by
  ext v x; rw [mul_basis]; rfl

end Neg

lemma exact_negM : Exact (n + 1) (negM n) 0 (4 + 108 * n) (n + (2 + 4 * n)) := by
  obtain ⟨Ka, ha, hKa⟩ := exact_notLayer (X := Bits (Fin (n + 1)))
    (Avail.of_comp (m := n + 1) (comp_negc (κ := Fin (n + 1)) Fin.castSucc (Fin.last n))) .inl .inr (by simp)
    (negc Fin.castSucc (Fin.last n)) fun t => ⟨t, rfl⟩
  obtain ⟨Kb, hb, hKb⟩ := exact_notLayer (X := Bits (Fin (n + 1)))
    (Avail.of_comp (m := n + 1) (comp_negc (κ := Fin n ⊕ Unit) Sum.inl (Sum.inr ()))) cpE loE
    (by rintro (a | a) t h; exacts [Sum.inr_ne_inl h, Fin.castSucc_ne_last t (Sum.inl_injective h).symm])
    (negc Sum.inl (Sum.inr ())) fun t => ⟨t, rfl⟩
  obtain ⟨Kc, hc, hKc⟩ := exact_notLayer (X := Bits (Fin (n + 1))) (Avail.wires (m := n + 1)) .inr loE (by simp [loE])
    (fun t y => y t) fun t => ⟨t, rfl⟩
  obtain ⟨Kd, hd, hKd⟩ := exact_notLayer (X := Bits (Fin (n + 1))) (Avail.wires (m := n + 1)) loE .inr (by simp [loE])
    (fun t y => y t) fun t => ⟨t, rfl⟩
  have h := ((ha.mul hb).mul (hc.mono le_rfl (Nat.zero_le _))).mul (hd.mono le_rfl (Nat.zero_le _))
  refine (Exact.flatten (r := n) (by simp) h ?_).mono (by push_cast; linarith) (by omega)
  rw [pad_eq_basis, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, hKa, hKb, hKc, hKd, negM_eq_basis, basis_mul_basis]
  congr 1
  funext x
  simp only [elim_comp_inl, Pi.zero_apply, zero_add, negc_negMap, xorAt_inr, elim_comp_cpE, negc_cpE, mk_negMap,
    negMap_negMap, xorAt_loE, two_add, elim_comp_inr, elim_comp_loE, hi_mk, lo_mk]
  rfl

/-- **Lemma 17.** The cosine and sine transforms on `n + 1` qubits with one Fourier transform on `n + 1` qubits -/
lemma exact_cosSin : Exact (n + 1) (cosSin n) 1 (21 + 150 * n) (2 + 5 * n) := by
  have hF : Exact (n + 1) (fourier (n + 1)) 1 0 0 := Exact.onQubits_refl (fourier (n + 1)) ▸ Exact.fourier (.refl _)
  have h := (((((exact_preM.mono le_rfl (by omega : 2 ≤ 2 + 5 * n)).mul (hF.mono le_rfl (Nat.zero_le _))).mul
    (exact_phM.mono le_rfl (Nat.zero_le _))).mul (exact_negM.mono le_rfl (by omega))).mul
    (exact_xhM.mono le_rfl (by omega))).mul (exact_sdM.mono le_rfl (Nat.zero_le _))
  rw [← cosSin_eq]
  convert h using 1
  · simp only [Matrix.mul_assoc]
  · ring

end Jacobi
