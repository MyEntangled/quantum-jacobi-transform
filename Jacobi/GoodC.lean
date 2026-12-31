import Jacobi.Analytic

open Finset

noncomputable section

namespace Jacobi

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)}

/-! ### Complex numbers with fixed-point arithmetic -/

/-- We can compute the real part and the imaginary part. -/
def GoodC (S : Setting X) (D : ∀ i, Set (X i)) (f : ∀ i, X i → ℕ → ℂ) : Prop :=
  Good S D (fun i x m => (f i x m).re) ∧ Good S D fun i x m => (f i x m).im

/-- The numbers with an index `m < A p` are bounded. -/
def Bdd (S : Setting X) (D : ∀ i, Set (X i)) (f : ∀ i, X i → ℕ → ℂ) : Prop :=
  ∀ A : ℕ, ∃ B : ℝ, ∀ i, ∀ x ∈ D i, ∀ m < A * S.p i, ‖f i x m‖ ≤ B

/-- We can compute the numbers, and they are bounded. -/
structure GoodB (S : Setting X) (D : ∀ i, Set (X i)) (f : ∀ i, X i → ℕ → ℂ) : Prop where
  good : GoodC S D f
  bdd : Bdd S D f

namespace GoodC

variable {f g : ∀ i, X i → ℕ → ℂ}

lemma congr (h : GoodC S D f) (h' : ∀ i, ∀ x ∈ D i, ∀ m, f i x m = g i x m) : GoodC S D g :=
  ⟨h.1.congr fun i x hx m => by rw [h' i x hx], h.2.congr fun i x hx m => by rw [h' i x hx]⟩

lemma add (hf : GoodC S D f) (hg : GoodC S D g) : GoodC S D fun i x m => f i x m + g i x m := ⟨hf.1.add hg.1, hf.2.add hg.2⟩

lemma mul (hf : GoodC S D f) (hg : GoodC S D g) : GoodC S D fun i x m => f i x m * g i x m :=
  ⟨(hf.1.mul hg.1).sub (hf.2.mul hg.2), (hf.1.mul hg.2).add (hf.2.mul hg.1)⟩

lemma ofReal {f : ∀ i, X i → ℕ → ℝ} (h : Good S D f) : GoodC S D fun i x m => (f i x m : ℂ) :=
  ⟨by simpa using h, by simpa using Good.real 0⟩

lemma const (c : ℂ) : GoodC S D fun _ _ _ => c := ⟨.real _, .real _⟩

lemma reindex (hf : GoodC S D f) (φ : I → ℕ → ℕ) (B : ℕ) (hφ : ∀ i m, φ i m ≤ B * (m + S.p i)) : GoodC S D fun i x m => f i x (φ i m) :=
  ⟨hf.1.reindex φ B hφ, hf.2.reindex φ B hφ⟩

lemma pred (hf : GoodC S D f) : GoodC S D fun i x m => f i x (m - 1) := hf.reindex (fun _ m => m - 1) 1 fun _ m => by omega

lemma succ (hf : GoodC S D f) : GoodC S D fun i x m => f i x (m + 1) :=
  hf.reindex (fun _ m => m + 1) 1 fun i m => by have := S.one_le i; omega

lemma exp {u : ∀ i, X i → ℝ} (hu : Good S D fun i x _ => u i x) : GoodC S D fun i x _ => Complex.exp (u i x * Complex.I) := by
  have h (w : ℂ) : Good S D fun i x _ => (w * Complex.exp (u i x * Complex.I)).re :=
    ((hu.const_mul (1 / (2 * Real.pi))).cos_sin w).congr fun i x _ _ => by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      congr 3; push_cast; field_simp
  exact ⟨by simpa using h 1, by simpa using h (-Complex.I)⟩

/-- The part of `v s` that comes from one of the two parts of `s` -/
def part (c d : Bool) (v : ℂ) : ℝ := bif c then (bif d then v.re else -v.im) else bif d then v.im else v.re

lemma abs_part_le (c d : Bool) (v : ℂ) : |part c d v| ≤ ‖v‖ := by
  cases c <;> cases d <;> simp only [part, Bool.cond_true, Bool.cond_false, abs_neg]
  exacts [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v, Complex.abs_im_le_norm v, Complex.abs_re_le_norm v]

/-- **Linear recurrences** for several complex sequences, with bounded factors -/
lemma system {J : Type*} [Fintype J] {u s : J → ∀ i, X i → ℕ → ℂ} {v : J → J → ∀ i, X i → ℕ → ℂ} (h0 : ∀ a, GoodC S D fun i x _ => s a i x 0)
    (hu : ∀ a, GoodC S D (u a)) (hv : ∀ a b, GoodB S D (v a b))
    (hs : ∀ i, ∀ x ∈ D i, ∀ a m, s a i x (m + 1) = u a i x m + ∑ b, v a b i x m * s b i x m) (a₀ : J) : GoodC S D (s a₀) := by
  have hind (P : ℕ → Prop) [DecidablePred P] : Good S D fun _ _ m => if P m then 1 else 0 :=
    .const _ fun _ => ⟨0, fun _ m _ => by split_ifs <;> simp⟩
  have key (c : Bool) : Good S D fun i x m => part c true (s a₀ i x m) := by
    refine Good.system (J := J × Bool) (s := fun q i x m => part q.2 true (s q.1 i x m))
      (u := fun q i x m => (if m = 0 then 1 else 0) * part q.2 true (s q.1 i x 0) + (if m ≠ 0 then 1 else 0) * part q.2 true (u q.1 i x (m - 1)))
      (v := fun q q' i x m => part q.2 q'.2 (v q.1 q'.1 i x (m - 1))) (fun q => ?_) (fun q q' => ?_) (fun i x _ q => by simp)
      (fun i x hx q m => ?_) (fun A => ?_) (a₀, c)
    · obtain ⟨a, c⟩ := q
      refine ((hind (· = 0)).mul ?_).add ((hind (· ≠ 0)).mul ?_)
      · cases c <;> simp only [part, Bool.cond_true, Bool.cond_false]; exacts [(h0 a).2, (h0 a).1]
      · cases c <;> simp only [part, Bool.cond_true, Bool.cond_false]; exacts [(hu a).pred.2, (hu a).pred.1]
    · obtain ⟨a, c⟩ := q; obtain ⟨b, d⟩ := q'
      have h := (hv a b).good.pred
      cases c <;> cases d <;> simp only [part, Bool.cond_true, Bool.cond_false]
      exacts [h.1, h.2, h.2.neg, h.1]
    · obtain ⟨a, c⟩ := q
      dsimp only
      rw [hs i x hx a m, Fintype.sum_prod_type]
      simp only [Nat.succ_ne_zero, ite_false, zero_mul, zero_add, ne_eq, not_false_eq_true, ite_true, one_mul, Nat.add_sub_cancel, Fintype.sum_bool]
      cases c <;> simp only [part, Bool.cond_true, Bool.cond_false, Complex.add_re, Complex.add_im, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im]
      · congr 1; exact sum_congr rfl fun b _ => by ring
      · congr 1; exact sum_congr rfl fun b _ => by ring
    · choose B hB using fun a b => (hv a b).bdd A
      set B' := ∑ a, ∑ b, 2 * |B a b|
      have hB' (a : J) : ∑ b, 2 * |B a b| ≤ B' := single_le_sum (f := fun a => ∑ b, 2 * |B a b|) (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ a)
      have hB0 : 0 ≤ B' := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity
      obtain ⟨K, hK⟩ : ∃ K : ℕ, B' + 1 ≤ 2 ^ K := ⟨⌈B' + 1⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
      refine ⟨A * K, fun i x hx => ⟨fun m => (B' + 1) ^ (m + 1), fun m hm => ⟨one_le_pow₀ (by linarith), ?_, fun q => ?_⟩⟩⟩
      · refine (pow_le_pow_left₀ (by positivity) hK _).trans ?_
        rw [← pow_mul]
        exact pow_le_pow_right₀ one_le_two (by nlinarith [Nat.mul_le_mul_left K hm])
      · obtain ⟨a, c⟩ := q
        have h1 : (1 : ℝ) ≤ (B' + 1) ^ (m + 1) := one_le_pow₀ (by linarith)
        rw [← sum_mul]
        show _ * (B' + 1) ^ (m + 1) + 1 ≤ (B' + 1) ^ (m + 1 + 1)
        rw [pow_succ _ (m + 1)]
        have h2 : ∑ q : J × Bool, |part c q.2 (v a q.1 i x (m + 1 - 1))| ≤ B' := by
          refine le_trans ?_ (hB' a)
          rw [Fintype.sum_prod_type]
          refine sum_le_sum fun b _ => ?_
          rw [Fintype.sum_bool, two_mul]
          exact add_le_add ((abs_part_le _ _ _).trans ((hB a b i x hx m hm).trans (le_abs_self _))) ((abs_part_le _ _ _).trans ((hB a b i x hx m hm).trans (le_abs_self _)))
        nlinarith
  exact ⟨key true, key false⟩

end GoodC

namespace GoodB

variable {f g : ∀ i, X i → ℕ → ℂ}

lemma congr (h : GoodB S D f) (h' : ∀ i, ∀ x ∈ D i, ∀ m, f i x m = g i x m) : GoodB S D g :=
  ⟨h.good.congr h', fun A => (h.bdd A).imp fun _ hB i x hx m hm => by rw [← h' i x hx]; exact hB i x hx m hm⟩

lemma add (hf : GoodB S D f) (hg : GoodB S D g) : GoodB S D fun i x m => f i x m + g i x m :=
  ⟨hf.good.add hg.good, fun A => let ⟨B, hB⟩ := hf.bdd A; let ⟨C, hC⟩ := hg.bdd A
    ⟨B + C, fun i x hx m hm => (norm_add_le _ _).trans (add_le_add (hB i x hx m hm) (hC i x hx m hm))⟩⟩

lemma mul (hf : GoodB S D f) (hg : GoodB S D g) : GoodB S D fun i x m => f i x m * g i x m :=
  ⟨hf.good.mul hg.good, fun A => let ⟨B, hB⟩ := hf.bdd A; let ⟨C, hC⟩ := hg.bdd A
    ⟨B * C, fun i x hx m hm => (norm_mul_le _ _).trans (mul_le_mul (hB i x hx m hm) (hC i x hx m hm) (norm_nonneg _) ((norm_nonneg _).trans (hB i x hx m hm)))⟩⟩

lemma const (c : ℂ) : GoodB S D fun _ _ _ => c := ⟨.const c, fun _ => ⟨‖c‖, fun _ _ _ _ _ => le_rfl⟩⟩

lemma neg (hf : GoodB S D f) : GoodB S D fun i x m => -f i x m := ((const (-1)).mul hf).congr fun _ _ _ _ => by ring

lemma sub (hf : GoodB S D f) (hg : GoodB S D g) : GoodB S D fun i x m => f i x m - g i x m := (hf.add hg.neg).congr fun _ _ _ _ => by ring

/-- Bounded sequences of real numbers that depend on the size -/
lemma seq (c : I → ℕ → ℝ) (h : ∀ A : ℕ, ∃ B : ℝ, ∀ i, ∀ m < A * S.p i, |c i m| ≤ B) : GoodB S D fun i _ m => (c i m : ℂ) := by
  refine ⟨.ofReal (.const c fun A => ?_), fun A => (h A).imp fun B hB i x _ m hm => by rw [Complex.norm_real]; exact hB i m hm⟩
  obtain ⟨B, hB⟩ := h A
  exact ⟨⌈B⌉₊, fun i m hm => (hB i m hm).trans ((Nat.le_ceil _).trans (Good.le_two_pow_mul _ i))⟩

/-- the index divided by `p` -/
lemma idx : GoodB S D fun i _ m => ((m / S.p i : ℝ) : ℂ) := seq _ fun A => ⟨A, fun i m hm => by
  have := S.one_le i
  rw [abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast this)]; exact_mod_cast hm.le⟩

lemma inv_p : GoodB S D fun i _ _ => ((1 / S.p i : ℝ) : ℂ) := seq _ fun A => ⟨1, fun i m _ => by
  rw [abs_of_nonneg (by positivity), div_le_one (by exact_mod_cast S.one_le i)]; exact_mod_cast S.one_le i⟩

lemma of_real {f : ∀ i, X i → ℕ → ℝ} (h : Good S D f) {B : ℝ} (hB : ∀ i, ∀ x ∈ D i, ∀ m, |f i x m| ≤ B) : GoodB S D fun i x m => (f i x m : ℂ) :=
  ⟨.ofReal h, fun _ => ⟨B, fun i x hx m _ => by rw [Complex.norm_real]; exact hB i x hx m⟩⟩

end GoodB

end Jacobi
