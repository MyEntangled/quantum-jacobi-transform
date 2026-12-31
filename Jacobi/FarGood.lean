import Jacobi.Far
import Jacobi.GoodC
import Jacobi.Tame

open Metric Finset

noncomputable section

namespace Jacobi

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)} {α β : ℝ}

/-! ### The series for large `ν_k sin θ` with fixed-point arithmetic -/

/-- the product `∏ (i + 1/2) Y` over `i < m` -/
def hp (Y : ℂ) (m : ℕ) : ℂ := ∏ i ∈ range m, ((i + 1 / 2) * Y)

lemma hp_succ (Y : ℂ) (m : ℕ) : hp Y (m + 1) = hp Y m * ((m + 1 / 2) * Y) := prod_range_succ _ _

/-- the terms of the series, without the factors `1 - (i + 1) / ν` -/
def tm (α β : ℝ) (z Y : ℂ) (a : Fin 4) (m : ℕ) : ℂ :=
  ![(co α β z m).1 * hp Y m, (co α β z m).2.1 * hp Y (m - 1), (co α β z m).2.2.1 * hp Y m, (co α β z m).2.2.2 * hp Y (m - 1)] a

/-- the factors of the recurrence for these terms -/
def tr (α β : ℝ) (z Y : ℂ) (m : ℕ) : Fin 4 → Fin 4 → ℂ :=
  let D := 1 - z ^ 2
  let c := β - α - (α + β) * z
  let y := (m + 1 / 2) * Y
  let y' := (m - 1 / 2) * Y
  let e : Fin 4 → ℂ := ![-((2 * m + 1) / (2 * m + 2) + 2 * m / (2 * m + 2) * D) * y, -((2 * m - 1) / (2 * m + 2)) * D * y * y',
    1 / (2 * m + 2) * c * y, 1 / (2 * m + 2) * (β - α) * D * y * y']
  ![e, ![1, 0, 0, 0], ![1 / (2 * m + 3) * c * e 0 + 1 / (2 * m + 3) * (β - α) * D * y, 1 / (2 * m + 3) * c * e 1,
    1 / (2 * m + 3) * c * e 2 - (2 * m + 1) / (2 * m + 3) * D * y, 1 / (2 * m + 3) * c * e 3], ![0, 0, 1, 0]]

lemma tm_succ (z Y : ℂ) (a : Fin 4) (m : ℕ) : tm α β z Y a (m + 1) = ∑ b, tr α β z Y m a b * tm α β z Y b m := by
  have h4 : m = 0 → (co α β z m).2.1 = 0 ∧ (co α β z m).2.2.2 = 0 := by rintro rfl; exact ⟨rfl, rfl⟩
  have h5 : m ≠ 0 → hp Y m = hp Y (m - 1) * ((m - 1 / 2) * Y) := fun h => by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
    rw [Nat.succ_eq_add_one, hp_succ, Nat.add_sub_cancel]; push_cast; ring
  simp only [Fin.sum_univ_four, tm, co, Nat.add_sub_cancel, hp_succ, tr]
  generalize co α β z m = q at h4 ⊢
  obtain ⟨e, e', s, s'⟩ := q
  have h6 : e' * hp Y m = e' * (hp Y (m - 1) * ((m - 1 / 2) * Y)) ∧ s' * hp Y m = s' * (hp Y (m - 1) * ((m - 1 / 2) * Y)) := by
    rcases eq_or_ne m 0 with h | h
    · obtain ⟨h7, h8⟩ := h4 h
      dsimp only at h7 h8; rw [h7, h8]; simp
    · rw [h5 h]; exact ⟨rfl, rfl⟩
  clear h4 h5
  obtain ⟨h6, h7⟩ := h6
  generalize hp Y m = π at h6 h7 ⊢
  generalize hp Y (m - 1) = π' at h6 h7 ⊢
  generalize (m : ℂ) = m at *
  fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add]
  · linear_combination (-(2 * m - 1) / (2 * m + 2) * (1 - z ^ 2) * ((m + 1 / 2) * Y)) * h6 +
      ((β - α) / (2 * m + 2) * (1 - z ^ 2) * ((m + 1 / 2) * Y)) * h7
  · linear_combination (β - α - (α + β) * z) / (2 * m + 3) * ((-(2 * m - 1) / (2 * m + 2) * (1 - z ^ 2) * ((m + 1 / 2) * Y)) * h6 +
      ((β - α) / (2 * m + 2) * (1 - z ^ 2) * ((m + 1 / 2) * Y)) * h7)

/-- the partial sums, multiplied by the factors `1 - (i + 1) / ν` -/
def hor (α β : ℝ) (z Y K : ℂ) : ℕ → ℂ
  | 0 => 1
  | m + 1 => tm α β z Y 0 (m + 1) + (1 - (m + 1) * K) * hor α β z Y K m

lemma Fs_eq {ν : ℝ} {z : ℂ} (hν : 0 < ν) (hz : 1 - z ^ 2 ≠ 0) {M : ℕ} (hM : (M : ℝ) < ν) :
    Fs α β M ν z = hor α β z (1 / (ν * (1 - z ^ 2))) (1 / ν) M / ∏ i ∈ range M, (1 - (i + 1) * (1 / ν)) := by
  have hν' : (ν : ℂ) ≠ 0 := by exact_mod_cast hν.ne'
  have h1 (i : ℕ) (hi : i < M) : (1 - (i + 1) * (1 / ν) : ℂ) ≠ 0 := by
    have h2 : (i : ℝ) + 1 ≤ M := by exact_mod_cast hi
    have h3 : (1 - (i + 1) * (1 / ν) : ℝ) ≠ 0 := (sub_pos.2 (by rw [mul_one_div, div_lt_one hν]; linarith)).ne'
    exact_mod_cast h3
  have h2 (m : ℕ) (hm : m ≤ M) : (mom ν m : ℂ) / (1 - z ^ 2) ^ m = hp (1 / (ν * (1 - z ^ 2))) m / ∏ i ∈ range m, (1 - (i + 1) * (1 / ν) : ℂ) := by
    induction m with
    | zero => simp [mom, hp]
    | succ m ih =>
      have h3 := h1 m hm
      have h4 : (ν - 1 - m : ℂ) = ν * (1 - (m + 1) * (1 / ν)) := by field_simp; ring
      rw [mom_succ, hp_succ, prod_range_succ, pow_succ]
      push_cast
      rw [h4, show (mom ν m : ℂ) * ((m + 1 / 2) / (ν * (1 - (m + 1) * (1 / ν)))) / ((1 - z ^ 2) ^ m * (1 - z ^ 2)) =
        mom ν m / (1 - z ^ 2) ^ m * ((m + 1 / 2) * (1 / (ν * (1 - z ^ 2)))) / (1 - (m + 1) * (1 / ν)) by
        field_simp, ih (by omega)]
      rw [div_mul_eq_mul_div, div_div]
  have h3 (m : ℕ) (hm : m ≤ M) : Fs α β m ν z = hor α β z (1 / (ν * (1 - z ^ 2))) (1 / ν) m / ∏ i ∈ range m, (1 - (i + 1) * (1 / ν) : ℂ) := by
    induction m with
    | zero => simp [Fs, hor, ev, co, mom]
    | succ m ih =>
      have h4 : (∏ i ∈ range m, (1 - (i + 1) * (1 / ν) : ℂ)) ≠ 0 := prod_ne_zero_iff.2 fun i hi => h1 i (by have := mem_range.1 hi; omega)
      have h5 := h1 m hm
      rw [Fs, sum_range_succ, ← Fs, ih (by omega), h2 _ hm, hor, prod_range_succ]
      simp only [tm, Matrix.cons_val_zero, ev]
      generalize (∏ i ∈ range m, (1 - (i + 1) * (1 / ν) : ℂ)) = π at h4
      generalize (1 - (m + 1) * (1 / ν) : ℂ) = κ at h5
      field_simp
      ring
  rw [h3 M le_rfl]; push_cast; rfl

namespace GoodB

variable {z Y : ∀ i, X i → ℂ}

lemma tr (hz : GoodB S D fun i x _ => z i x) (hY : GoodB S D fun i x _ => S.p i * Y i x) (a b : Fin 4) :
    GoodB S D fun i x m => tr α β (z i x) (Y i x) m a b := by
  have hq (c : ℕ → ℝ) (hc : ∀ m, |c m| ≤ 1) : GoodB S D fun _ _ m => (c m : ℂ) := seq _ fun _ => ⟨1, fun _ m _ => hc m⟩
  have hD : GoodB S D fun i x _ => 1 - z i x ^ 2 := ((const 1).sub (hz.mul hz)).congr fun _ _ _ _ => by ring
  have hc : GoodB S D fun i x _ => β - α - (α + β) * z i x := (const _).sub ((const _).mul hz)
  have hp (i) : (S.p i : ℂ) ≠ 0 := by have := S.one_le i; exact_mod_cast (by omega : S.p i ≠ 0)
  have hy : GoodB S D fun i x m => (m + 1 / 2) * Y i x := ((idx.add (inv_p.mul (const (1 / 2)))).mul hY).congr fun i x _ m => by
    have := hp i; push_cast; field_simp
  have hy' : GoodB S D fun i x m => (m - 1 / 2) * Y i x := ((idx.sub (inv_p.mul (const (1 / 2)))).mul hY).congr fun i x _ m => by
    have := hp i; push_cast; field_simp
  have h1 : GoodB S D fun _ _ m => (2 * m + 1) / (2 * m + 2) := (hq (fun m => (2 * m + 1) / (2 * m + 2)) fun m => by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith).congr fun _ _ _ _ => by push_cast; rfl
  have h2 : GoodB S D fun _ _ m => 2 * m / (2 * m + 2) := (hq (fun m => 2 * m / (2 * m + 2)) fun m => by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith).congr fun _ _ _ _ => by push_cast; rfl
  have h3 : GoodB S D fun _ _ m => (2 * m - 1) / (2 * m + 2) := (hq (fun m => (2 * m - 1) / (2 * m + 2)) fun m => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 * m + 2 by positivity), div_le_one (by positivity), abs_le]; constructor <;> linarith).congr
      fun _ _ _ _ => by push_cast; rfl
  have h4 : GoodB S D fun _ _ m => 1 / (2 * m + 2) := (hq (fun m => 1 / (2 * m + 2)) fun m => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith).congr fun _ _ _ _ => by push_cast; rfl
  have h5 : GoodB S D fun _ _ m => 1 / (2 * m + 3) := (hq (fun m => 1 / (2 * m + 3)) fun m => by
    have : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith).congr fun _ _ _ _ => by push_cast; rfl
  have h6 : GoodB S D fun _ _ m => (2 * m + 1) / (2 * m + 3) := (hq (fun m => (2 * m + 1) / (2 * m + 3)) fun m => by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith).congr fun _ _ _ _ => by push_cast; rfl
  have e0 := ((h1.add (h2.mul hD)).neg.mul hy)
  have e1 := ((h3.neg.mul hD).mul hy).mul hy'
  have e2 := (h4.mul hc).mul hy
  have e3 := (((h4.mul (const (β - α : ℂ))).mul hD).mul hy).mul hy'
  fin_cases a <;> fin_cases b
  exacts [e0, e1, e2, e3, const 1, const 0, const 0, const 0, ((h5.mul hc).mul e0).add (((h5.mul (const (β - α : ℂ))).mul hD).mul hy),
    (h5.mul hc).mul e1, ((h5.mul hc).mul e2).sub ((h6.mul hD).mul hy), (h5.mul hc).mul e3, const 0, const 0, const 1, const 0]

lemma tm (hz : GoodB S D fun i x _ => z i x) (hY : GoodB S D fun i x _ => S.p i * Y i x) (a : Fin 4) :
    GoodC S D fun i x m => tm α β (z i x) (Y i x) a m := by
  refine GoodC.system (s := fun a i x m => Jacobi.tm α β (z i x) (Y i x) a m) (u := fun _ _ _ _ => 0) (fun a => ?_) (fun _ => .const 0) (fun a b => tr (α := α) (β := β) hz hY a b)
    (fun i x _ a m => by rw [zero_add]; exact tm_succ _ _ _ _) a
  have hc : GoodB S D fun i x _ => β - α - (α + β) * z i x := (const _).sub ((const _).mul hz)
  fin_cases a
  exacts [(GoodC.const 1).congr fun _ _ _ _ => by simp [Jacobi.tm, co, hp], (GoodC.const 0).congr fun _ _ _ _ => by simp [Jacobi.tm, co, hp],
    hc.good.congr fun _ _ _ _ => by simp [Jacobi.tm, co, hp], (GoodC.const 0).congr fun _ _ _ _ => by simp [Jacobi.tm, co, hp]]

end GoodB

/-- **The series for large `ν_k sin θ` can be computed.** -/
lemma good_Fs {z : ∀ i, X i → ℂ} {ν : ∀ i, X i → ℝ} {B : ℝ} {B' : ℕ} {M : I → ℕ} (hz : GoodC S D fun i x _ => z i x) (hz1 : ∀ i, ∀ x ∈ D i, ‖z i x‖ ≤ 1)
    (hz2 : ∀ i, ∀ x ∈ D i, 1 - z i x ^ 2 ≠ 0) (hY : GoodC S D fun i x _ => S.p i * (1 / (ν i x * (1 - z i x ^ 2))))
    (hY1 : ∀ i, ∀ x ∈ D i, ‖(S.p i * (1 / (ν i x * (1 - z i x ^ 2))) : ℂ)‖ ≤ B) (hK : Good S D fun i x _ => S.p i * (1 / ν i x))
    (hB : 1 ≤ B') (hM : ∀ i, M i ≤ B' * S.p i) (hν : ∀ i, ∀ x ∈ D i, 2 * (B' * S.p i) ≤ ν i x) :
    GoodC S D fun i x _ => Fs α β (M i) (ν i x) (z i x) := by
  have hp (i) : (1 : ℝ) ≤ S.p i := by exact_mod_cast S.one_le i
  have hB2 : (1 : ℝ) ≤ B' := by exact_mod_cast hB
  have hν0 (i) (x) (hx : x ∈ D i) : 0 < ν i x := by nlinarith [hν i x hx, hp i]
  have h1 : GoodB S D fun i x _ => z i x := ⟨hz, fun _ => ⟨1, fun i x hx _ _ => hz1 i x hx⟩⟩
  have h2 : GoodB S D fun i x _ => S.p i * (1 / (ν i x * (1 - z i x ^ 2))) := ⟨hY, fun _ => ⟨B, fun i x hx _ _ => hY1 i x hx⟩⟩
  have h3 : GoodB S D fun i x _ => ((S.p i * (1 / ν i x) : ℝ) : ℂ) := .of_real hK (B := 1) fun i x hx _ => by
    have := hν0 i x hx
    rw [mul_one_div, abs_of_nonneg (by positivity), div_le_one this]; nlinarith [hν i x hx, hp i]
  have h4 : GoodC S D fun i x m => hor α β (z i x) (1 / (ν i x * (1 - z i x ^ 2))) (1 / ν i x) m := by
    refine GoodC.system (J := Unit) (s := fun _ i x m => hor α β (z i x) (1 / (ν i x * (1 - z i x ^ 2))) (1 / ν i x) m)
      (u := fun _ i x m => tm α β (z i x) (1 / (ν i x * (1 - z i x ^ 2))) 0 (m + 1)) (v := fun _ _ i x m => 1 - (m + 1) * (1 / ν i x))
      (fun _ => (GoodC.const 1).congr fun _ _ _ _ => rfl) (fun _ => (h1.tm h2 0).succ) (fun _ _ => ?_) (fun i x _ _ m => by simp [hor]) ()
    refine ((GoodB.const 1).sub ((GoodB.idx.add GoodB.inv_p).mul h3)).congr fun i x _ m => ?_
    have : (S.p i : ℂ) ≠ 0 := by have := S.one_le i; exact_mod_cast (by omega : S.p i ≠ 0)
    push_cast; field_simp
  have h5 : Good S D fun i x _ => 1 / ∏ l ∈ range (M i), (1 - (l + 1) * (1 / ν i x)) := by
    have h6 (i) (l) (hl : l ∈ range (M i)) : ((l : ℝ) + 1) / (B' * S.p i) ≤ 1 := by
      have := hp i
      rw [div_le_one (by positivity)]
      exact_mod_cast (mem_range.1 hl).trans_le (hM i)
    have h7 (i) (l) (hl : l ∈ range (M i)) (w : ℂ) (hw : ‖w‖ ≤ 3 / 4) : 1 / 4 ≤ ‖1 - ((((l : ℝ) + 1) / (B' * S.p i) : ℝ) : ℂ) * w‖ := by
      have h8 := norm_sub_norm_le (1 : ℂ) (((((l : ℝ) + 1) / (B' * S.p i) : ℝ) : ℂ) * w)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_one] at h8
      nlinarith [h6 i l hl, norm_nonneg w]
    have h8 (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) (w : ℂ) (hw : w ∈ ball (t : ℂ) (1 / 4)) : ‖w‖ ≤ 3 / 4 := by
      have h9 := norm_le_norm_add_norm_sub' w t
      rw [mem_ball_iff_norm] at hw
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] at h9
      linarith [ht.2]
    refine (Good.comp (cl := fun _ _ => 0) (C₀ := 1) (B := 2 * B') (r := 1 / 4) (a := 0) (b := 1 / 2)
      (φ := fun i _ w => 1 / ∏ l ∈ range (M i), (1 - ((((l : ℝ) + 1) / (B' * S.p i) : ℝ) : ℂ) * w))
      (u := fun i x => B' * (S.p i * (1 / ν i x))) (by simpa using (Good.real 0).ind (S := S) (D := D) (u := fun _ _ => 0))
      (fun i _ _ => by have := S.one_le i; omega) (by norm_num) (fun i _ _ t ht => ⟨fun w hw => ?_, fun w hw => ?_⟩) (hK.const_mul _) fun i x hx => ?_).congr fun i x hx _ => ?_
    · have h9 : ∏ l ∈ range (M i), (1 - ((((l : ℝ) + 1) / (B' * S.p i) : ℝ) : ℂ) * w) ≠ 0 :=
        prod_ne_zero_iff.2 fun l hl h => by have := h7 i l hl w (h8 t ht w hw); rw [h, norm_zero] at this; linarith
      exact ((differentiableAt_const _).fun_div (DifferentiableAt.fun_finsetProd fun l _ => by fun_prop) h9).differentiableWithinAt
    · rw [norm_div, norm_one, norm_prod, div_le_iff₀ (prod_pos fun l hl => lt_of_lt_of_le (by norm_num) (h7 i l hl w (h8 t ht w hw)))]
      calc (1 : ℝ) ≤ 2 ^ (2 * B' * S.p i) * (1 / 4) ^ M i := by
            rw [one_div_pow, mul_one_div, le_div_iff₀ (by positivity), one_mul, mul_assoc, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
            exact pow_le_pow_right₀ (by norm_num) (hM i)
        _ ≤ _ := mul_le_mul_of_nonneg_left (by
            rw [← card_range (M i), ← prod_const, card_range]
            exact prod_le_prod₀ (fun _ _ => by norm_num) fun l hl => h7 i l hl w (h8 t ht w hw)) (by positivity)
    · have := hν0 i x hx
      rw [mul_one_div, ← mul_div_assoc]
      exact ⟨by positivity, by rw [div_le_iff₀ this]; linarith [hν i x hx]⟩
    · have := hp i
      rw [show (1 / ∏ l ∈ range (M i), (1 - ((((l : ℝ) + 1) / (B' * S.p i) : ℝ) : ℂ) * ((B' * (S.p i * (1 / ν i x)) : ℝ) : ℂ))) =
        ((1 / ∏ l ∈ range (M i), (1 - ((l : ℝ) + 1) * (1 / ν i x)) : ℝ) : ℂ) by
        push_cast
        congr 1
        refine prod_congr rfl fun l _ => ?_
        have h9 : (B' : ℂ) ≠ 0 := by exact_mod_cast (by omega : B' ≠ 0)
        have h10 : (S.p i : ℂ) ≠ 0 := by have := S.one_le i; exact_mod_cast (by omega : S.p i ≠ 0)
        field_simp, Complex.ofReal_re]
  refine ((h4.reindex (fun i _ => M i) B' fun i m => (hM i).trans (Nat.mul_le_mul_left _ (by omega))).mul (.ofReal h5)).congr fun i x hx _ => ?_
  have h6 : (M i : ℝ) ≤ B' * S.p i := by exact_mod_cast hM i
  have := hp i
  rw [Fs_eq (hν0 i x hx) (hz2 i x hx) (by nlinarith [hν i x hx])]
  push_cast; ring

end Jacobi
