import Jacobi.Ends

open Finset Matrix
open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

namespace Jacobi

/-! ### Coins that select a digit -/

/-- We go through the coins `B` from above. The first coin `j` that shows `0` selects the digit `D j`. -/
def pick (D B : ℕ → Fin 2) : ℕ → Fin 2
  | 0 => 0
  | j + 1 => D j + B j * (D j + pick D B j)

/-- The mean value of the sign of the selected digit -/
def code (D : ℕ → Fin 2) : ℕ → ℝ
  | 0 => 1
  | j + 1 => (sg (D j) + code D j) / 2

lemma pick_congr (D : ℕ → Fin 2) {B B' : ℕ → Fin 2} : ∀ {w : ℕ}, (∀ j < w, B j = B' j) → pick D B w = pick D B' w
  | 0, _ => rfl
  | w + 1, h => by rw [pick, pick, pick_congr D fun j hj => h j (by omega), h w (by omega)]

lemma mean_pick (D : ℕ → Fin 2) : ∀ w : ℕ, ∑ B : Bits (Fin w), weight (fun _ => 1 / 2) B * sg (pick D (ext B) w) = code D w
  | 0 => by simp [weight, pick, code, sg]
  | w + 1 => by
    have h1 (a : Fin 2) (B : Bits (Fin w)) : weight (fun _ => 1 / 2) (Fin.snoc (α := fun _ => Fin 2) B a) = 1 / 2 * weight (fun _ => 1 / 2) B := by
      rw [weight, Fin.prod_univ_castSucc, weight, mul_comm]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      congr 1; split_ifs <;> norm_num
    have h2 (a : Fin 2) (B : Bits (Fin w)) : pick D (ext (Fin.snoc (α := fun _ => Fin 2) B a : Bits (Fin (w + 1)))) (w + 1) = D w + a * (D w + pick D (ext B) w) := by
      rw [pick, show ext (Fin.snoc (α := fun _ => Fin 2) B a : Bits (Fin (w + 1))) w = a by rw [ext, dite_eq_left (Nat.lt_succ_self w)]; exact Fin.snoc_last _ _,
        pick_congr D fun j hj => show ext (Fin.snoc (α := fun _ => Fin 2) B a : Bits (Fin (w + 1))) j = ext B j by
          rw [ext, ext, dite_eq_left hj, dite_eq_left (by omega)]; exact Fin.snoc_castSucc (α := fun _ => Fin 2) a B ⟨j, hj⟩]
    rw [← (Fin.snocEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, code, ← mean_pick D w]
    have h3 (a b : Fin 2) : a + (a + b) = b := by revert a b; decide
    simp only [Fin.snocEquiv_apply, h1, h2, zero_mul, one_mul, add_zero, h3]
    simp only [mul_assoc, ← mul_sum]
    rw [← sum_mul, sum_weight]; ring

/-- The remainder of `z` modulo a power of two determines the mean value for the lower digits. -/
lemma code_digits (z : ℤ) {D : ℕ → Fin 2} : ∀ {W : ℕ}, (∀ j < W, D j = 1 + digit z j) → code D W = 2 * ((z % 2 ^ W : ℤ) + 1) / 2 ^ W - 1
  | 0, _ => by simp [code]; norm_num
  | W + 1, h => by
    have h1 : z % 2 ^ (W + 1) = 2 ^ W * (digit z W).val + z % 2 ^ W := by
      have h2 := eq_two_mul_add (z / 2 ^ W)
      rw [digit_shift, add_zero] at h2
      have h3 := Int.mul_ediv_add_emod z (2 ^ W)
      have h4 := Int.emod_nonneg z (show (2 : ℤ) ^ W ≠ 0 by positivity)
      have h5 := Int.emod_lt_of_pos z (show (0 : ℤ) < 2 ^ W by positivity)
      have h6 := (digit z W).2
      refine ((Int.ediv_emod_unique (q := z / 2 ^ W / 2) (by positivity)).2 ⟨?_, by positivity, ?_⟩).2
      · rw [pow_succ]; linear_combination h3 - 2 ^ W * h2
      · rw [pow_succ]; nlinarith
    rw [code, code_digits z fun j hj => h j (by omega), h W (by omega), h1, sg_add, sg_eq (digit z W), show sg 1 = -1 by simp [sg]]
    push_cast
    rw [pow_succ]; field_simp; ring

/-- The digits that give the number `(z + 1) / 2^W` if `v = 1` and the number `0` if `v = 0` -/
def dgt (W : ℕ) (z : ℤ) (v : Fin 2) (j : ℕ) : Fin 2 := v * (1 + digit z j) + if j = W then 1 else 0

lemma code_zero {D : ℕ → Fin 2} : ∀ {W : ℕ}, (∀ j < W, D j = 0) → code D W = 1
  | 0, _ => rfl
  | W + 1, h => by rw [code, code_zero fun j hj => h j (by omega), h W (by omega)]; norm_num [sg]

lemma code_dgt {W : ℕ} {z : ℤ} (h1 : -2 ^ W ≤ z) (h2 : z < 2 ^ W) (v : Fin 2) : code (dgt W z v) (W + 1) = v.val * ((z + 1) / 2 ^ W) := by
  have h3 : digit z W = if z < 0 then 1 else 0 := digit_sign (z := fun _ : Unit => z) (fun _ => ⟨h1, h2⟩) ()
  have h4 : z % 2 ^ W = z + 2 ^ W * (if z < 0 then 1 else 0 : Fin 2).val := by
    split_ifs with h
    · rw [← Int.add_mul_emod_self_left z (2 ^ W) 1, Int.emod_eq_of_lt (by omega) (by omega)]; simp
    · rw [Int.emod_eq_of_lt (by omega) h2]; simp
  obtain rfl | rfl : v = 0 ∨ v = 1 := by revert v; decide
  · rw [code, code_zero fun j hj => by rw [dgt, ite_eq_right hj.ne]; simp]; simp [dgt, sg]
  · rw [code, code_digits z fun j hj => by rw [dgt, ite_eq_right hj.ne]; simp, h4, ← h3, dgt, ite_eq_left rfl,
      show 1 * (1 + digit z W) + 1 = digit z W by generalize digit z W = b; revert b; decide, sg_eq, show (1 : Fin 2).val = 1 from rfl]
    push_cast; field_simp; ring

/-- **The mean value over the coins that select a digit** -/
lemma mean_dgt {W : ℕ} {z : ℤ} (h1 : -2 ^ W ≤ z) (h2 : z < 2 ^ W) (v : Fin 2) :
    ∑ B : Bits (Fin (W + 1)), weight (fun _ => 1 / 2) B * sg (pick (dgt W z v) (ext B) (W + 1)) = v.val * ((z + 1) / 2 ^ W) := by
  rw [mean_pick, code_dgt h1 h2]

/-! ### Sums over the labels of a given size -/

lemma digit_label {n : ℕ} (x : Bits (Fin n)) (b : Fin n) : (x b).val = label x / 2 ^ (b : ℕ) % 2 := by
  have h := congrFun (finFunctionFinEquiv.symm_apply_apply x) b
  rw [← h, finFunctionFinEquiv_symm_apply_val]; rfl

lemma eq_zero_of_size_le {n : ℕ} {x : Bits (Fin n)} {b : Fin n} (h : (label x).size ≤ b) : x b = 0 :=
  Fin.ext (by rw [digit_label, Nat.div_eq_of_lt (Nat.size_le.1 h)]; rfl)

/-- The amplitude of the label `k` in the uniform superposition of the labels with at most as many digits -/
lemma prod_size {n : ℕ} (k : Bits (Fin n)) (r : ℂ) : ∏ b : Fin n, (if (b : ℕ) < (label k).size then r else if k b = 0 then 1 else 0) = r ^ (label k).size := by
  have h1 : (label k).size ≤ n := Nat.size_le.2 (label_lt k)
  rw [prod_congr rfl fun (b : Fin n) _ => show (if (b : ℕ) < (label k).size then r else if k b = 0 then 1 else 0) = if (b : ℕ) < (label k).size then r else 1 by
      split_ifs with h2 h3
      exacts [rfl, rfl, absurd (eq_zero_of_size_le (not_lt.1 h2)) h3],
    Fin.prod_univ_eq_prod_range (fun b => if b < (label k).size then r else 1), prod_ite, prod_const, prod_const_one, mul_one]
  congr 1
  rw [show (range n).filter (· < (label k).size) = range (label k).size by ext; simp; omega, card_range]

lemma sum_size_le (n : ℕ) {g : ℕ → ℝ} (hg : ∀ t, 0 ≤ g t) : ∑ i : Bits (Fin n), (1 / 2) ^ (label i).size * g (label i).size ≤ ∑ t ∈ range (n + 1), g t := by
  rw [← sum_fiberwise_of_maps_to (t := range (n + 1)) (g := fun i : Bits (Fin n) => (label i).size) fun i _ => mem_range.2 (Nat.lt_succ_of_le (Nat.size_le.2 (label_lt i)))]
  refine sum_le_sum fun t _ => ?_
  rw [sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2], sum_const, nsmul_eq_mul, ← mul_assoc]
  have h1 : ((univ.filter fun i : Bits (Fin n) => (label i).size = t).card : ℝ) ≤ 2 ^ t := by
    have := card_le_card_of_injOn (s := univ.filter fun i : Bits (Fin n) => (label i).size = t) (t := range (2 ^ t)) label
      (fun i hi => by simpa [← Nat.size_le] using (mem_filter.1 hi).2.le) label_injective.injOn
    rw [card_range] at this; exact_mod_cast this
  refine mul_le_of_le_one_left (hg t) ?_
  calc _ ≤ (2 : ℝ) ^ t * (1 / 2) ^ t := by gcongr
    _ = 1 := by rw [← mul_pow]; norm_num

lemma summable_natAbs {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Summable fun q : ℤ => r ^ q.natAbs :=
  .of_nat_of_neg (by simpa using summable_geometric_of_lt_one h0 h1) (by simpa using summable_geometric_of_lt_one h0 h1)

lemma sum_natAbs_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (a : ℤ) (n : ℕ) : ∑ t ∈ range n, r ^ (a + t).natAbs ≤ ∑' q : ℤ, r ^ q.natAbs := by
  have h2 : Function.Injective fun t : ℕ => a + (t : ℤ) := fun s t h => by simpa using h
  rw [← sum_image (f := fun q : ℤ => r ^ q.natAbs) h2.injOn]
  exact (summable_natAbs h0 h1).sum_le_tsum _ fun _ _ => by positivity

variable {m : ℕ}

/-- The digits of the distance from the nearer end -/
def unf (j : Bits (Fin (m + 1))) : Bits (Fin m) := fun t => j t.castSucc + j (Fin.last m)

lemma fold_unf (j : Bits (Fin (m + 1))) : fold (j (Fin.last m)) (unf j) = j := funext fun t => by
  refine Fin.lastCases ?_ (fun t => ?_) t
  · simp [fold]
  · simp [fold, unf, add_add_self]

lemma sum_unf (g : Bits (Fin m) → ℝ) : ∑ j, g (unf j) = 2 * ∑ i, g i := by
  let e : Bits (Fin (m + 1)) ≃ Fin 2 × Bits (Fin m) :=
    ⟨fun j => (j (Fin.last m), unf j), fun q => fold q.1 q.2, fold_unf, fun q => by
      refine Prod.ext (by simp [fold]) (funext fun t => by simp [fold, unf, add_add_self])⟩
  rw [Fintype.sum_equiv e (fun j => g (unf j)) (fun q => g q.2) fun j => rfl, Fintype.sum_prod_type, Fin.sum_univ_two, two_mul]

/-- **The Schur test for matrices whose entries fall with the sizes of the labels** -/
lemma norm_sizes_le {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) {c : ℝ} (hc : 0 ≤ c) (A : Matrix (Bits (Fin (m + 1))) (Bits (Fin (m + 1))) ℂ)
    (hA : ∀ k j, ‖A k j‖ ≤ c * ((1 / √2) ^ (label k).size * (1 / √2) ^ (label (unf j)).size * r ^ ((label k).size + (label (unf j)).size - (m + 1) : ℤ).natAbs)) :
    ‖A‖ ≤ 2 * c * ∑' q : ℤ, r ^ q.natAbs := by
  have hK : 0 ≤ ∑' q : ℤ, r ^ q.natAbs := tsum_nonneg fun q => by positivity
  have h2 : (1 / √2) ^ 2 = 1 / 2 := by rw [div_pow, Real.sq_sqrt two_pos.le, one_pow]
  refine norm_le_of_profile (by positivity)
    (fun k j => c * ((1 / 2) ^ (label (unf j)).size * r ^ ((label k).size + (label (unf j)).size - (m + 1) : ℤ).natAbs))
    (fun k j => c * ((1 / 2) ^ (label k).size * r ^ ((label k).size + (label (unf j)).size - (m + 1) : ℤ).natAbs))
    (fun _ _ => by positivity) (fun _ _ => by positivity) (fun k j => ?_) (fun k => ?_) fun j => ?_
  · refine (pow_le_pow_left₀ (norm_nonneg _) (hA k j) 2).trans_eq ?_
    rw [← h2]; ring
  · rw [← mul_sum, sum_unf fun i => (1 / 2) ^ (label i).size * r ^ ((label k).size + (label i).size - (m + 1) : ℤ).natAbs]
    have h3 := (sum_size_le m (g := fun t => r ^ (((label k).size - (m + 1) : ℤ) + t).natAbs) fun _ => by positivity).trans (sum_natAbs_le h0 h1 _ _)
    simp only [sub_add_eq_add_sub] at h3
    nlinarith
  · rw [← mul_sum]
    have h3 := (sum_size_le (m + 1) (g := fun t => r ^ (((label (unf j)).size - (m + 1) : ℤ) + t).natAbs) fun _ => by positivity).trans (sum_natAbs_le h0 h1 _ _)
    simp only [sub_add_eq_add_sub, add_comm ((label (unf j)).size : ℤ)] at h3
    nlinarith [mul_nonneg hc hK]

end Jacobi
