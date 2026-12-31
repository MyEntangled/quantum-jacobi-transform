import Jacobi.Design6

/-!
# The sizes of the classes of labels
-/

open Finset

namespace Jacobi

lemma card_filter_fin {M : ℕ} (P : ℕ → Prop) [DecidablePred P] :
    (univ.filter fun x : Fin M => P x).card = ((range M).filter P).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨hx, hP⟩; exact ⟨⟨x, hx⟩, hP, rfl⟩

lemma card_filter_div {d t M : ℕ} (hd : 0 < d) (hM : t * d + d ≤ M) : ((range M).filter fun x => x / d = t).card = d := by
  have : (range M).filter (fun x => x / d = t) = Ico (t * d) (t * d + d) := by
    ext x
    simp only [mem_filter, mem_range, mem_Ico, Nat.div_eq_iff hd]
    omega
  rw [this, Nat.card_Ico]; omega

lemma card_filter_div_mod {d t b M : ℕ} (hd : 0 < d) (hb : b < 2) (hM : 2 * (t * d + d) ≤ M) :
    ((range M).filter fun x => x / 2 / d = t ∧ x % 2 = b).card = d := by
  have : (range M).filter (fun x => x / 2 / d = t ∧ x % 2 = b) = (Ico (t * d) (t * d + d)).image fun y => 2 * y + b := by
    ext x
    simp only [mem_filter, mem_range, mem_image, mem_Ico]
    constructor
    · rintro ⟨hx, h1, h2⟩
      rw [Nat.div_eq_iff hd] at h1
      exact ⟨x / 2, by omega, by omega⟩
    · rintro ⟨y, ⟨h1, h2⟩, rfl⟩
      have h3 : (2 * y + b) / 2 = y := by omega
      rw [h3, Nat.div_eq_iff hd]
      omega
  rw [this, card_image_of_injective _ fun y y' h => by omega, Nat.card_Ico]; omega

/-- Two numbers with the same leading digits have the same size. -/
lemma size_eq_of_div_eq {a x y : ℕ} (h : x / 2 ^ a = y / 2 ^ a) (hy : a < y.size) : x.size = y.size := by
  set s := y.size
  have h1 : 2 ^ (s - 1) ≤ y := Nat.lt_size.1 (by omega)
  have h2 : y < 2 ^ s := Nat.lt_size_self y
  have e1 : 2 ^ (s - a) * 2 ^ a = 2 ^ s := by rw [← pow_add]; congr 1; omega
  have e2 : 2 ^ (s - 1 - a) * 2 ^ a = 2 ^ (s - 1) := by rw [← pow_add]; congr 1; omega
  have h3 : y / 2 ^ a < 2 ^ (s - a) := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [e1])
  have h4 : 2 ^ (s - 1 - a) ≤ y / 2 ^ a := (Nat.le_div_iff_mul_le (by positivity)).2 (by rwa [e2])
  rw [← h] at h3 h4
  have h5 : x < 2 ^ s := by rw [← e1]; exact (Nat.div_lt_iff_lt_mul (by positivity)).1 h3
  have h6 : 2 ^ (s - 1) ≤ x := by rw [← e2]; exact (Nat.le_div_iff_mul_le (by positivity)).1 h4
  have h7 := Nat.size_le.2 h5
  have h8 := Nat.lt_size.2 h6
  omega

/-- The leading digits fit below the next power of two. -/
lemma div_mul_add_le (C x : ℕ) : x / 2 ^ (x.size - C) * 2 ^ (x.size - C) + 2 ^ (x.size - C) ≤ 2 ^ x.size := by
  set a := x.size - C
  have e1 : 2 ^ (x.size - a) * 2 ^ a = 2 ^ x.size := by rw [← pow_add]; congr 1; omega
  have h1 : x / 2 ^ a < 2 ^ (x.size - a) := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rw [e1]; exact Nat.lt_size_self x)
  calc x / 2 ^ a * 2 ^ a + 2 ^ a = (x / 2 ^ a + 1) * 2 ^ a := by ring
    _ ≤ 2 ^ (x.size - a) * 2 ^ a := Nat.mul_le_mul_right _ h1
    _ = _ := e1

lemma keyP_eq_iff {C : ℕ} (hC : 1 ≤ C) (i x : ℕ) :
    keyP C x = keyP C i ↔ x / 2 ^ (i.size - C) = i / 2 ^ (i.size - C) := by
  simp only [keyP, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩; rwa [h1] at h2
  · intro h
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp only [Nat.size_zero, Nat.zero_sub, pow_zero, Nat.div_one] at h ⊢
      subst h; simp
    · have h1 := size_eq_of_div_eq h (by have := Nat.size_pos.2 hi; omega)
      exact ⟨h1, by rwa [h1]⟩

/-- **The size of a class of positions** -/
lemma num_keyP {C M : ℕ} (hC : 1 ≤ C) (i : Fin M) (hM : 2 ^ (i : ℕ).size ≤ M) :
    num (ιP C M) (keyP C i) = 2 ^ ((i : ℕ).size - C) := by
  unfold num ιP
  rw [card_filter_fin (fun x => keyP C x = keyP C i), filter_congr (fun x _ => keyP_eq_iff hC i x)]
  exact card_filter_div (by positivity) ((div_mul_add_le C i).trans hM)

lemma keyD_eq_iff {C : ℕ} (hC : 1 ≤ C) (k x : ℕ) :
    keyD C x = keyD C k ↔ x / 2 ^ (k.size - C) = k / 2 ^ (k.size - C) ∧ x % 2 = k % 2 := by
  simp only [keyD, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3⟩; rw [h1] at h3; exact ⟨h3, h2⟩
  · rintro ⟨h, h2⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [Nat.size_zero, Nat.zero_sub, pow_zero, Nat.div_one] at h ⊢
      subst h; simp
    · have h1 := size_eq_of_div_eq h (by have := Nat.size_pos.2 hk; omega)
      exact ⟨h1, h2, by rwa [h1]⟩

/-- **The size of a class of degrees** -/
lemma num_keyD {C M : ℕ} (hC : 1 ≤ C) (k : Fin M) (hM : 2 ^ (k : ℕ).size ≤ M) :
    num (κD C M) (keyD C k) = 2 ^ ((k : ℕ).size - C - 1) := by
  unfold num κD
  rw [card_filter_fin (fun x => keyD C x = keyD C k), filter_congr (fun x _ => keyD_eq_iff hC k x)]
  set a := (k : ℕ).size - C
  have h0 : (k : ℕ) / 2 ^ a * 2 ^ a + 2 ^ a ≤ M := (div_mul_add_le C k).trans hM
  rcases Nat.eq_zero_or_pos a with ha | ha
  · rw [show (k : ℕ).size - C - 1 = 0 by omega]
    simp only [ha, pow_zero, Nat.div_one] at h0 ⊢
    rw [card_eq_one]
    refine ⟨k, ?_⟩
    ext x
    simp only [mem_filter, mem_range, mem_singleton]
    constructor
    · exact fun h => h.2.1
    · rintro rfl; exact ⟨k.2, rfl, rfl⟩
  · have e : 2 ^ a = 2 * 2 ^ (a - 1) := by rw [← pow_succ']; congr 1; omega
    have h1 : ∀ x : ℕ, x / 2 ^ a = x / 2 / 2 ^ (a - 1) := fun x => by rw [e, Nat.div_div_eq_div_mul]
    rw [filter_congr (fun x _ => by rw [h1 x, h1 k])]
    refine card_filter_div_mod (by positivity) (Nat.mod_lt _ two_pos) ?_
    rw [h1 k, e] at h0
    have h3 : (k : ℕ) / 2 / 2 ^ (a - 1) * (2 * 2 ^ (a - 1)) = 2 * ((k : ℕ) / 2 / 2 ^ (a - 1) * 2 ^ (a - 1)) := by ring
    omega

end Jacobi
