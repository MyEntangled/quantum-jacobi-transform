import Jacobi.Target

open Finset

noncomputable section

namespace Jacobi

/-! ### What a computation cannot tell apart

The digital computations of `Good` use only the functions of a fixed list. Two inputs on which all these functions agree
give the same result. So a function that we can compute varies little on such inputs. For the remainder, this replaces a
bound on derivatives. -/

variable {X : Type*}

/-- No function of `F` tells `x` and `x'` apart. -/
def Agree (F : Set (X → Fin 2)) (x x' : X) : Prop := ∀ f ∈ F, f x = f x'

lemma Chain.agree : ∀ {l : List (X → Fin 2)} {F : Set (X → Fin 2)} {x x' : X}, Chain F l → Agree F x x' → ∀ f ∈ l, f x = f x'
  | [], _, _, _, _, _, _, hf => absurd hf List.not_mem_nil
  | _ :: _, _, x, x', ⟨⟨u, hu, v, hv, w, hw, rfl⟩, h⟩, hF, f, hf => by
    have hg : u x + v x * w x = u x' + v x' * w x' := by rw [hF u hu, hF v hv, hF w hw]
    rcases List.mem_cons.1 hf with rfl | hf
    · exact hg
    · exact Chain.agree h (by rintro f (rfl | hf); exacts [hg, hF f hf]) f hf

lemma Comp.agree {F G : Set (X → Fin 2)} {k : ℕ} (h : Comp F k G) {x x' : X} (hF : Agree F x x') : Agree G x x' := by
  obtain ⟨l, h1, -, h3⟩ := h
  intro f hf
  rcases h3 hf with hf | hf
  exacts [hF f hf, h1.agree hF f hf]

lemma Reach.agree {w g r : ℕ} {F G : Set (X → Fin 2)} (h : Reach w F g r G) {x x' : X} (hF : Agree F x x') : Agree G x x' := by
  induction h with
  | refl => exact hF
  | stage l _ hc _ hl ih =>
    rintro f (hf | hf)
    · exact ih f hf
    · rcases hl f hf with hf | hf
      exacts [ih f hf, hc.agree ih f hf]

lemma eq_of_digit_eq {z z' : ℤ} (h : ∀ i, digit z i = digit z' i) : z = z' := by
  have h1 (i : ℕ) : (2 : ℤ) ^ i ∣ z - z' := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h2 : z' % 2 ^ i = z % 2 ^ i := Int.modEq_iff_dvd.2 ih
      have h3 : (z / 2 ^ i) % 2 = (z' / 2 ^ i) % 2 := (ZMod.intCast_eq_intCast_iff' _ _ 2).1 (h i)
      have h4 : z - z' = 2 ^ i * (z / 2 ^ i - z' / 2 ^ i) := by
        linear_combination -Int.mul_ediv_add_emod z (2 ^ i) + Int.mul_ediv_add_emod z' (2 ^ i) - h2
      rw [h4, pow_succ]
      exact mul_dvd_mul_left _ (Int.ModEq.dvd h3.symm)
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (|z - z'| : ℝ) one_lt_two
  have h5 := h1 s
  by_contra h6
  have h7 := Int.le_of_dvd (abs_pos.2 (sub_ne_zero.2 h6)) ((dvd_abs _ _).2 h5)
  have h8 : ((2 ^ s : ℤ) : ℝ) ≤ ((|z - z'| : ℤ) : ℝ) := by exact_mod_cast h7
  push_cast at h8
  linarith

lemma Has.agree {G : Set (X → Fin 2)} {z : X → ℤ} (h : Has G z) {x x' : X} (hG : Agree G x x') : z x = z x' :=
  eq_of_digit_eq fun i => hG _ (h i)

variable {I : Type*} {Y : I → Type*} {S : Setting Y} {D : ∀ i, Set (Y i)}

/-- A function that we can compute varies by at most `2 / 2^(A p)` between inputs that the available functions do not
tell apart. -/
lemma Good.agree {f : ∀ i, Y i → ℕ → ℝ} (h : Good S D f) {A : ℕ} (hA : 1 ≤ A) : ∃ C : ℕ, ∀ i, ∀ x ∈ D i, ∀ x' ∈ D i,
    Agree (S.F C i) x x' → |f i x 0 - f i x' 0| ≤ 2 / 2 ^ (A * S.p i) := by
  obtain ⟨C, hC⟩ := h A
  refine ⟨C, fun i x hx x' hx' hxx => ?_⟩
  obtain ⟨z, G, h1, h2⟩ := hC i
  have h3 : 0 < A * S.p i := Nat.mul_pos hA (S.one_le i)
  obtain ⟨h4, -, h5⟩ := h2 0 h3
  have h6 := h4.agree (h1.agree hxx)
  have h7 := h5 x hx
  have h8 := h5 x' hx'
  rw [h6] at h7
  calc |f i x 0 - f i x' 0| ≤ |f i x 0 - z 0 x' / 2 ^ ((A + 1) * S.p i)| + |f i x' 0 - z 0 x' / 2 ^ ((A + 1) * S.p i)| := by
        rw [abs_sub_comm (f i x' 0)]; exact abs_sub_le _ _ _
    _ ≤ 1 / 2 ^ (A * S.p i) + 1 / 2 ^ (A * S.p i) := add_le_add h7 h8
    _ = 2 / 2 ^ (A * S.p i) := by ring

/-! ### The remainder varies little on classes of labels -/

/-- The class of a degree: its number of digits, its parity, and its leading digits -/
def keyD (C k : ℕ) : ℕ × ℕ × ℕ := (k.size, k % 2, k / 2 ^ (k.size - C))

/-- The class of a position: its number of digits and its leading digits -/
def keyP (C i : ℕ) : ℕ × ℕ := (i.size, i / 2 ^ (i.size - C))

section

variable {X : Type*} (l : X → ℕ) {x x' : X} {C : ℕ}

lemma div_two_pow_eq (hs : (l x).size = (l x').size) (hd : l x / 2 ^ ((l x).size - C) = l x' / 2 ^ ((l x').size - C)) {b : ℕ}
    (hb : (l x).size - C ≤ b) : l x / 2 ^ b = l x' / 2 ^ b := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd, hs]

lemma dig_one_eq (hs : (l x).size = (l x').size) (hd : l x / 2 ^ ((l x).size - C) = l x' / 2 ^ ((l x').size - C)) {j : ℕ}
    (hj : j < C + 1) : dig 1 l j x = dig 1 l j x' := by
  unfold dig bit
  rw [hs]
  split_ifs with h
  · rw [div_two_pow_eq l hs hd (by rw [hs]; omega)]
  · rfl

end

lemma smooth_entry {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) (C₀ : ℕ) {A : ℕ} (hA : 1 ≤ A) : ∃ C : ℕ, ∀ n : ℕ, 1 ≤ n →
    ∀ k k' i i' : ℕ, k < 2 ^ n → k' < 2 ^ n → i < 2 ^ (n - 1) → i' < 2 ^ (n - 1) → keyD C k = keyD C k' → keyP C i = keyP C i' →
    n ≤ k.size + i.size + C₀ → k.size + i.size ≤ n + C₀ → ∀ e : Fin 2,
      |√(2 ^ n) * (if e = 1 then (-1) ^ k * Rn β α (2 ^ n) k i else Rn α β (2 ^ n) k i) -
        √(2 ^ n) * (if e = 1 then (-1) ^ k' * Rn β α (2 ^ n) k' i' else Rn α β (2 ^ n) k' i')| ≤ 2 / 2 ^ A := by
  obtain ⟨C, hC⟩ := (Idx.good_entry (C₀ := C₀) hα hβ).agree hA
  refine ⟨C, fun n hn k k' i i' hk hk' hi hi' hkk hii hn1 hn2 e => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hi hi'
  let ι : Idx := ⟨m, 1, le_rfl, Fin 2 × Fin 2, fun x => if x.1 = 0 then k else k', fun x => if x.1 = 0 then i else i',
    fun _ => e, fun x => by split_ifs <;> assumption, fun x => by split_ifs <;> assumption⟩
  simp only [keyD, keyP, Prod.mk.injEq] at hkk hii
  obtain ⟨hs, hpar, hd⟩ := hkk
  obtain ⟨hs', hd'⟩ := hii
  have hnear (x : ι.X) : ι.near C₀ x := by
    simp only [Idx.near, ι, Nat.div_one]
    split_ifs <;> omega
  have hag : Agree ((Idx.setting C₀).F C ι) (0, 0) (1, 0) := by
    intro f hf
    simp only [Idx.setting, Set.mem_ofPred_eq, Idx.list, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.mem_flatMap, List.mem_range] at hf
    have hk0 : ι.k (0, 0) = k := rfl
    have hk1 : ι.k (1, 0) = k' := rfl
    have hi0 : ι.i (0, 0) = i := rfl
    have hi1 : ι.i (1, 0) = i' := rfl
    have hsk : (ι.k (0, 0)).size = (ι.k (1, 0)).size := hs
    have hsi : (ι.i (0, 0)).size = (ι.i (1, 0)).size := hs'
    rcases hf with (rfl | rfl | rfl | rfl | rfl) | ⟨j, hj, rfl | rfl | rfl | rfl | rfl | rfl | rfl⟩
    · rfl
    · rfl
    · rfl
    · simp only [bit, pow_zero, Nat.div_one, hk0, hk1]; exact Fin.ext (by simpa using hpar)
    · simp only [cls, hsk, hsi]
    · have hj' : j < (C + 1) * 1 := hj
      exact dig_one_eq ι.k hsk hd (by omega)
    · have hj' : j < (C + 1) * 1 := hj
      exact dig_one_eq ι.i hsi hd' (by omega)
    · simp only [rem, hsk]
    · simp only [rem, hsi]
    · simp only [ge, hsk]
    · simp only [ge, hsi]
    · simp only [cls, hsk, hsi]
  have h := hC ι (0, 0) (hnear _) (1, 0) (hnear _) hag
  simp only [Idx.setting] at h
  simpa [Idx.entry, ι] using h

end Jacobi
