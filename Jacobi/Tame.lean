import Jacobi.Analytic

open Metric Finset

noncomputable section

namespace Jacobi

variable {I : Type*} {X : I → Type*} {S : Setting X} {D : ∀ i, Set (X i)}

/-! ### Smooth functions of a label -/

namespace Good

variable {f g : ∀ i, X i → ℕ → ℝ} {u : ∀ i, X i → ℝ}

lemma nat_mul (B : ℕ) : Good S D fun i _ _ => (B * S.p i : ℝ) :=
  const _ fun _ => ⟨B, fun i _ _ => by
    rw [abs_of_nonneg (by positivity)]; exact_mod_cast Nat.lt_two_pow_self.le⟩

/-- A function that is analytic near an interval -/
lemma holo {φ : ℂ → ℂ} {a b : ℝ} (hφ : ∀ t ∈ Set.Icc a b, AnalyticAt ℂ φ (t : ℝ)) (hu : Good S D fun i x _ => u i x)
    (hu' : ∀ i, ∀ x ∈ D i, u i x ∈ Set.Icc a b) : Good S D fun i x _ => (φ (u i x)).re := by
  have hK : IsCompact ((fun t : ℝ => (t : ℂ)) '' Set.Icc a b) := isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨δ, hδ, h1⟩ := hK.exists_cthickening_subset_open (isOpen_analyticAt ℂ φ) (by rintro _ ⟨t, ht, rfl⟩; exact hφ t ht)
  obtain ⟨B, hB⟩ := hK.cthickening.exists_bound_of_continuousOn (f := φ) fun z hz => (h1 hz).continuousAt.continuousWithinAt
  have h2 (t : ℝ) (ht : t ∈ Set.Icc a b) : ball (t : ℂ) δ ⊆ cthickening δ ((fun t : ℝ => (t : ℂ)) '' Set.Icc a b) :=
    (ball_subset_thickening (Set.mem_image_of_mem _ ht) δ).trans (thickening_subset_cthickening _ _)
  exact comp (cl := fun _ _ => 0) (C₀ := 1) (φ := fun _ _ => φ) (by simpa using (real 0).ind (S := S) (D := D) (u := fun _ _ => 0))
    (fun i _ _ => by have := S.one_le i; omega) hδ
    (fun i j _ t ht => ⟨fun z hz => (h1 (h2 t ht hz)).differentiableAt.differentiableWithinAt, fun z hz => (hB z (h2 t ht hz)).trans ((Nat.le_ceil _).trans (le_two_pow_mul _ i))⟩) hu hu'

/-- Tables for integers -/
lemma int_table {q : ∀ i, X i → ℤ} (hq : Good S D fun i x _ => q i x) {B : ℕ} (hB : ∀ i, ∀ x ∈ D i, |q i x| ≤ B * S.p i)
    (c : I → ℤ → ℕ → ℝ) (hc : ∀ A : ℕ, ∃ K : ℕ, ∀ i, ∀ j : ℤ, |j| ≤ B * S.p i → ∀ m < A * S.p i, |c i j m| ≤ 2 ^ (K * S.p i)) :
    Good S D fun i x m => c i (q i x) m := by
  have h1 : Good S D fun i x _ => ((q i x + B * S.p i : ℤ) : ℝ) := (hq.add (nat_mul B)).congr fun _ _ _ _ => by push_cast; ring
  have h2 (i) (x) (hx : x ∈ D i) : (((q i x + B * S.p i).toNat : ℕ) : ℤ) = q i x + B * S.p i :=
    Int.toNat_of_nonneg (by linarith [(abs_le.1 (hB i x hx)).1])
  refine (table (cl := fun i x => (q i x + B * S.p i).toNat) (C₀ := 2 * B + 1) (h1.ind.congr fun i x hx m => ?_) (fun i x hx => ?_)
    (fun i j m => if (j : ℤ) ≤ 2 * B * S.p i then c i (j - B * S.p i) m else 0) fun A => ?_).congr fun i x hx m => ?_
  · have h3 : (m : ℤ) = q i x + B * S.p i ↔ m = (q i x + B * S.p i).toNat := by rw [← Nat.cast_inj (R := ℤ), h2 i x hx]
    simp only [h3]
  · have h3 := h2 i x hx; have h4 := (abs_le.1 (hB i x hx)).2; have h5 := S.one_le i
    have h6 : (((2 * B + 1) * S.p i : ℕ) : ℤ) = B * S.p i + B * S.p i + S.p i := by push_cast; ring
    omega
  · obtain ⟨K, hK⟩ := hc A
    refine ⟨K, fun i j _ m hm => ?_⟩
    split_ifs with h
    · exact hK i _ (abs_le.2 ⟨by linarith [(j.cast_nonneg : (0 : ℤ) ≤ j)], by linarith⟩) m hm
    · simp
  · rw [h2 i x hx, ite_eq_left (by linarith [(abs_le.1 (hB i x hx)).2]), add_sub_cancel_right]

/-- Case distinctions -/
lemma ite {e : ∀ i, X i → Prop} [∀ i x, Decidable (e i x)] (he : Good S D fun i x _ => if e i x then 1 else 0)
    (hf : Good S (fun i => {x ∈ D i | e i x}) f) (hg : Good S (fun i => {x ∈ D i | ¬e i x}) g) :
    Good S D fun i x m => if e i x then f i x m else g i x m := by
  refine (glue hf hg he fun i x hx => ?_).congr fun i x hx m => ?_
  · by_cases h : e i x
    · exact .inl ⟨ite_eq_left h, hx, h⟩
    · exact .inr ⟨ite_eq_right h, hx, h⟩
  · by_cases h : e i x <;> simp [h]

end Good

/-- We can compute the leading digits of the label `k`, and its size up to a bound. -/
structure Label (S : Setting X) (D : ∀ i, Set (X i)) (k : ∀ i, X i → ℕ) : Prop where
  man : Good S D fun i x _ => (k i x : ℝ) / 2 ^ (k i x).size
  size (B : ℕ) : Good S D fun i x _ => ((min (k i x).size (B * S.p i) : ℕ) : ℝ)

namespace Label

variable {k : ∀ i, X i → ℕ} (h : Label S D k)

include h

lemma mono {D' : ∀ i, Set (X i)} (hD : ∀ i, D' i ⊆ D i) : Label S D' k := ⟨h.man.mono hD, fun B => (h.size B).mono hD⟩

lemma ind (B : ℕ) : Good S D fun i x m => if m = min (k i x).size (B * S.p i) then 1 else 0 :=
  (Good.ind (u := fun i x => ((min (k i x).size (B * S.p i) : ℕ) : ℤ)) ((h.size B).congr fun _ _ _ _ => by simp)).congr
    fun i x _ m => by simp only [Nat.cast_inj]

lemma table (B : ℕ) (c : I → ℕ → ℕ → ℝ) (hc : ∀ A : ℕ, ∃ K : ℕ, ∀ i, ∀ j ≤ B * S.p i, ∀ m < A * S.p i, |c i j m| ≤ 2 ^ (K * S.p i)) :
    Good S D fun i x m => c i (min (k i x).size (B * S.p i)) m := by
  refine (Good.table (h.ind B) (C₀ := B + 1) (fun i x _ => ?_) (fun i j m => if j ≤ B * S.p i then c i j m else 0) fun A => ?_).congr
    fun i x _ m => ?_
  · have := min_le_right (k i x).size (B * S.p i); have := S.one_le i; rw [add_mul]; omega
  · obtain ⟨K, hK⟩ := hc A
    refine ⟨K, fun i j _ m hm => ?_⟩
    split_ifs with h
    exacts [hK i j h m hm, by simp]
  · exact ite_eq_left (min_le_right _ _)

lemma ite {f g : ∀ i, X i → ℕ → ℝ} {P : I → ℕ → Prop} [∀ i j, Decidable (P i j)] (B : ℕ) (hP : ∀ i j, B * S.p i ≤ j → (P i (B * S.p i) ↔ P i j))
    (hf : Good S (fun i => {x ∈ D i | P i (k i x).size}) f) (hg : Good S (fun i => {x ∈ D i | ¬P i (k i x).size}) g) :
    Good S D fun i x m => if P i (k i x).size then f i x m else g i x m := by
  refine Good.ite (e := fun i x => P i (k i x).size) ((h.table B (fun i j _ => if P i j then 1 else 0) fun A => ⟨0, fun i j _ m _ => by
    split_ifs <;> simp⟩).congr fun i x _ m => ?_) hf hg
  rcases le_total (k i x).size (B * S.p i) with h1 | h1
  · rw [min_eq_left h1]
  · rw [min_eq_right h1]; simp only [hP i _ h1]

lemma two_pow_neg : Good S D fun i x _ => 1 / 2 ^ (k i x).size := by
  refine .of_approx fun A => ⟨_, h.table A (fun _ j _ => 1 / 2 ^ j) fun _ => ⟨0, fun i j _ m _ => ?_⟩, fun i m _ x _ => ?_⟩
  · rw [abs_of_nonneg (by positivity)]; simpa using inv_le_one_of_one_le₀ (one_le_pow₀ (M₀ := ℝ) one_le_two)
  · rcases le_total (k i x).size (A * S.p i) with h1 | h1
    · rw [min_eq_left h1, sub_self, abs_zero]; positivity
    · rw [min_eq_right h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (one_div_two_pow_le h1))]
      exact sub_le_self _ (by positivity)

end Label

/-- A family of functions of a label that is, up to a small error, the restriction of analytic functions.
We only need labels `k` with at most `cap` digits. -/
def Tame (p cap : I → ℕ) (f : I → ℕ → ℝ) : Prop :=
  ∀ A : ℕ, ∃ (C : ℕ) (L : I → ℝ) (g : I → ℂ → ℂ), 1 ≤ C ∧ (∀ i, |L i| ≤ C) ∧ ∀ i j, j ≤ cap i →
    (2 ^ j ≤ C * p i → ∀ k : ℕ, k.size = j → |f i k| ≤ 2 ^ (C * p i)) ∧
    (C * p i < 2 ^ j → (∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, DifferentiableOn ℂ (g i) (ball (2 ^ j * t) (2 ^ j / 8)) ∧
        ∀ w ∈ ball (2 ^ j * t : ℂ) (2 ^ j / 8), ‖g i w‖ ≤ C) ∧
      ∀ k : ℕ, k.size = j → |f i k - (g i k).re| ≤ 1 / 2 ^ (A * p i) ∧ (C * p i < j → |f i k - L i| ≤ 1 / 2 ^ (A * p i)))

lemma man_mem {k : ℕ} (hk : k ≠ 0) : (k : ℝ) / 2 ^ k.size ∈ Set.Icc (1 / 2 : ℝ) 1 := by
  have h1 : 2 ^ (k.size - 1) ≤ k := Nat.lt_size.1 (Nat.sub_lt (Nat.size_pos.2 (Nat.pos_of_ne_zero hk)) one_pos)
  have h2 : k.size - 1 + 1 = k.size := Nat.sub_add_cancel (Nat.size_pos.2 (Nat.pos_of_ne_zero hk))
  have h3 : ((2 : ℝ) ^ (k.size - 1)) ≤ k := by exact_mod_cast h1
  have h4 : (k : ℝ) ≤ 2 ^ k.size := by exact_mod_cast (Nat.lt_size_self k).le
  constructor
  · rw [le_div_iff₀ (by positivity), ← h2, pow_succ]; linarith
  · rw [div_le_one (by positivity)]; exact h4

/-- **Tame functions of a label can be computed.** -/
lemma Tame.good {cap : I → ℕ} {f : I → ℕ → ℝ} (hf : Tame S.p cap f) {k : ∀ i, X i → ℕ} (hk : Label S D k)
    (hcap : ∀ i, ∀ x ∈ D i, (k i x).size ≤ cap i) : Good S D fun i x _ => f i (k i x) := by
  classical
  refine .of_approx fun A => ?_
  obtain ⟨C, L, g, hC, hL, hg⟩ := hf A
  refine ⟨_, hk.ite C (P := fun i j => 2 ^ j ≤ C * S.p i) (fun i j hj => iff_of_false (Nat.lt_two_pow_self.not_ge) fun h => ?_)
    (f := fun i x _ => f i (k i x)) ?_ ((hk.mono (D' := fun i => {x ∈ D i | ¬2 ^ (k i x).size ≤ C * S.p i}) fun i x hx => hx.1).ite (C + 1) (P := fun i j => j ≤ C * S.p i)
    (g := fun i _ _ => L i) (f := fun i x _ => (g i (k i x)).re) (fun i j hj => ?_) ?_ (.const _ fun _ => ⟨C, fun i _ _ => ?_⟩)), ?_⟩
  · have := Nat.lt_two_pow_self (n := j); omega
  · -- small labels
    have h1 : Good S (fun i => {x ∈ D i | 2 ^ (k i x).size ≤ C * S.p i}) fun i x _ => ((k i x : ℕ) : ℤ) := by
      have h2 := hk.mono (D' := fun i => {x ∈ D i | 2 ^ (k i x).size ≤ C * S.p i}) fun i x hx => hx.1
      refine ((h2.table C (fun i j _ => if 2 ^ j ≤ C * S.p i then 2 ^ j else 0) fun A => ⟨C, fun i j _ m _ => ?_⟩).mul h2.man).congr fun i x hx m => ?_
      · split_ifs with h3
        · rw [abs_of_nonneg (by positivity)]
          exact_mod_cast h3.trans Nat.lt_two_pow_self.le
        · simp
      · have h3 : 2 ^ (k i x).size ≤ C * S.p i := hx.2
        rw [min_eq_left (Nat.lt_two_pow_self.le.trans h3), ite_eq_left h3]; push_cast; field_simp
    refine (Good.table (cl := k) (C₀ := C) (h1.ind.congr fun i x _ m => by simp only [Nat.cast_inj]) (fun i x hx => (Nat.lt_size_self _).trans_le hx.2)
      (fun i j _ => if 2 ^ j.size ≤ C * S.p i ∧ j.size ≤ cap i then f i j else 0) fun _ => ⟨C, fun i j _ _ _ => ?_⟩).congr fun i x hx m => ?_
    · split_ifs with h3
      · exact (hg i _ h3.2).1 h3.1 j rfl
      · simp
    · exact ite_eq_left ⟨hx.2, hcap i x hx.1⟩
  · have := S.one_le i; rw [add_mul] at hj ⊢; constructor <;> intro <;> omega
  · -- labels of moderate size
    set D' : ∀ i, Set (X i) := fun i => {x ∈ {x ∈ D i | ¬2 ^ (k i x).size ≤ C * S.p i} | (k i x).size ≤ C * S.p i}
    have h2 := hk.mono (D' := D') fun i x hx => hx.1.1
    have h3 (i x) (hx : x ∈ D' i) : k i x ≠ 0 := fun h4 => hx.1.2 (by
      rw [h4, Nat.size_zero, pow_zero]; exact Nat.mul_pos hC (S.one_le i))
    refine (Good.comp (h2.ind C) (C₀ := C + 1) (φ := fun i j w => if C * S.p i < 2 ^ j ∧ j ≤ cap i then g i (2 ^ j * w) else 0)
      (a := 1 / 2) (b := 1) (r := 1 / 8) (B := C) (fun i x hx => ?_) (by norm_num) (fun i j _ t ht => ?_) h2.man fun i x hx => man_mem (h3 i x hx)).congr
      fun i x hx m => ?_
    · have := min_le_right (k i x).size (C * S.p i); have := S.one_le i; rw [add_mul]; omega
    · split_ifs with h4
      · obtain ⟨h5, h6⟩ := ((hg i j h4.2).2 h4.1).1 t ht
        have h7 : Set.MapsTo (fun w : ℂ => 2 ^ j * w) (ball t (1 / 8)) (ball (2 ^ j * t) (2 ^ j / 8)) := fun w hw => by
          rw [mem_ball, dist_eq_norm] at hw ⊢
          rw [← mul_sub, norm_mul, norm_pow, Complex.norm_ofNat]
          calc (2 : ℝ) ^ j * ‖w - t‖ < 2 ^ j * (1 / 8) := by gcongr
            _ = _ := by ring
        exact ⟨h5.comp (by fun_prop) h7, fun w hw => (h6 _ (h7 hw)).trans (Good.le_two_pow_mul _ i)⟩
      · exact ⟨differentiableOn_const _, fun _ _ => by simp⟩
    · have h4 : (k i x).size ≤ C * S.p i := hx.2
      rw [min_eq_left h4, ite_eq_left ⟨not_le.1 hx.1.2, hcap i x hx.1.1⟩]
      congr 2; push_cast; field_simp
  · refine (hL i).trans (le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ (S.one_le i))))
  · intro i m _ x hx
    split_ifs with h1 h2
    · rw [sub_self, abs_zero]; positivity
    · exact (((hg i _ (hcap i x hx)).2 (not_le.1 h1)).2 _ rfl).1
    · exact (((hg i _ (hcap i x hx)).2 (not_le.1 h1)).2 _ rfl).2 (not_le.1 h2)

/-- A simple criterion for tame functions -/
lemma Tame.of_bounds {p cap : I → ℕ} (hp : ∀ i, 1 ≤ p i) {f : I → ℕ → ℝ} {L : I → ℝ} {B C₀ : ℝ} (hB : ∀ i k, k.size ≤ cap i → |f i k| ≤ B)
    (hL' : ∀ i, |L i| ≤ B) (hL : ∀ i k, k ≠ 0 → k.size ≤ cap i → |f i k - L i| ≤ C₀ / k) (g : ℕ → I → ℂ → ℂ)
    (h : ∀ (i : I) (j M : ℕ), j ≤ cap i → C₀ * (M + 1) ≤ 2 ^ j → (∀ t ∈ Set.Icc (1 / 2 : ℝ) 1, DifferentiableOn ℂ (g M i) (ball (2 ^ j * t) (2 ^ j / 8)) ∧
        ∀ w ∈ ball (2 ^ j * t : ℂ) (2 ^ j / 8), ‖g M i w‖ ≤ B) ∧
      ∀ k : ℕ, k.size = j → |f i k - (g M i k).re| ≤ C₀ * (1 / 2) ^ M) : Tame p cap f := by
  intro A
  obtain ⟨c, hc⟩ : ∃ c : ℕ, |C₀| ≤ 2 ^ c := ⟨⌈|C₀|⌉₊, (Nat.le_ceil _).trans (by exact_mod_cast Nat.lt_two_pow_self.le)⟩
  obtain ⟨C, hC⟩ : ∃ C : ℕ, |B| + 1 + |C₀| * (A + c + 1) ≤ C := ⟨_, Nat.le_ceil _⟩
  have h0 : 0 ≤ |C₀| * (A + c + 1) := by positivity
  have hC1 : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith [abs_nonneg B])
  have hBC : B ≤ C := by linarith [le_abs_self B]
  have hsmall (i) : C₀ * (1 / 2) ^ ((A + c) * p i) ≤ 1 / 2 ^ (A * p i) := by
    rw [one_div_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul, add_mul, pow_add, mul_comm]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hc.trans (pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ (hp i))))) (by positivity)
  refine ⟨C + A + c + 1, L, fun i => g ((A + c) * p i) i, by omega, fun i => (hL' i).trans (hBC.trans (by push_cast; linarith [(A.cast_nonneg : (0 : ℝ) ≤ A), (c.cast_nonneg : (0 : ℝ) ≤ c)])),
    fun i j hj => ⟨fun _ k hk => ?_, fun hj' => ?_⟩⟩
  · calc |f i k| ≤ C := (hB i k (hk ▸ hj)).trans hBC
      _ ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ _ := pow_le_pow_right₀ one_le_two (by have := hp i; nlinarith)
  · have h1 : C₀ * (((A + c) * p i : ℕ) + 1) ≤ 2 ^ j := by
      have h2 : (C * p i : ℝ) < 2 ^ j := by exact_mod_cast (Nat.mul_le_mul_right (p i) (by omega : C ≤ C + A + c + 1)).trans_lt hj'
      have h3 : (1 : ℝ) ≤ p i := by exact_mod_cast hp i
      push_cast
      calc C₀ * ((A + c) * p i + 1) ≤ |C₀| * ((A + c) * p i + p i) := by gcongr; exact le_abs_self _
        _ = |C₀| * (A + c + 1) * p i := by ring
        _ ≤ C * p i := by gcongr; linarith [abs_nonneg B]
        _ ≤ _ := h2.le
    obtain ⟨h2, h3⟩ := h i j _ hj h1
    refine ⟨fun t ht => ⟨(h2 t ht).1, fun w hw => ((h2 t ht).2 w hw).trans (hBC.trans (by push_cast; linarith [(A.cast_nonneg : (0 : ℝ) ≤ A), (c.cast_nonneg : (0 : ℝ) ≤ c)]))⟩,
      fun k hk => ⟨(h3 k hk).trans (hsmall i), fun h4 => ?_⟩⟩
    have hk0 : k ≠ 0 := by
      rintro rfl; rw [Nat.size_zero] at hk; omega
    have h5 := (man_mem hk0).1
    rw [hk, le_div_iff₀ (by positivity)] at h5
    have h6 : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk0
    calc _ ≤ C₀ / k := hL i k hk0 (hk ▸ hj)
      _ ≤ 2 ^ c / (1 / 2 * 2 ^ j) := div_le_div₀ (by positivity) ((le_abs_self _).trans hc) (by positivity) h5
      _ = 2 ^ (c + 1) / 2 ^ j := by rw [pow_succ]; field_simp
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        refine pow_le_pow_right₀ one_le_two (le_trans ?_ h4.le)
        have := hp i
        nlinarith

/-! ### Sequences whose consecutive ratios are products of powers -/

lemma sum_inv_sq_le {x : ℝ} (hx : 1 ≤ x) (m : ℕ) : ∑ j ∈ range m, 1 / (x + j) ^ 2 ≤ 2 / x - 2 / (x + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 0 < x + m := by positivity
    rw [sum_range_succ]
    have h2 : 1 / (x + m) ^ 2 ≤ 2 / (x + m) - 2 / (x + (m + 1 : ℕ)) := by
      push_cast
      rw [div_sub_div _ _ h1.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
    linarith

lemma tame_of_ratio {J : Type*} [Fintype J] {a e : J → ℝ} (h0 : ∑ l, e l * a l = 0) {f : ℕ → ℝ} {k₀ : ℕ}
    (hf : ∀ k ≥ k₀, f k = f (k + 1) * ∏ l, (1 + a l / k) ^ e l) {p : I → ℕ} (hp : ∀ i, 1 ≤ p i) (cap : I → ℕ) :
    Tame p cap fun _ => f := by
  set l : ℂ → ℂ := fun w => ∑ l, e l * Complex.log (1 + a l / w)
  set a₀ : ℝ := 1 + ∑ l, |a l|
  set C₁ : ℝ := ∑ l, |e l| * a l ^ 2
  have hC₁ : 0 ≤ C₁ := sum_nonneg fun _ _ => by positivity
  have ha₀ : 1 ≤ a₀ := le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)
  have ha (j) : |a j| ≤ a₀ := (single_le_sum (f := fun l => |a l|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  -- the logarithm of the ratio
  have h1 (w : ℂ) (hw : 2 * a₀ ≤ ‖w‖) (j) : ‖(a j / w : ℂ)‖ ≤ 1 / 2 := by
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by linarith)]; linarith [ha j]
  have h2 (w : ℂ) (hw : 2 * a₀ ≤ ‖w‖) : ‖l w‖ ≤ C₁ * (1 / ‖w‖ ^ 2) := by
    have h3 : l w = ∑ j, (e j : ℂ) * (Complex.log (1 + a j / w) - a j / w) := by
      have h4 : ∑ j, (e j : ℂ) * (a j / w) = 0 := by
        simp only [← mul_div_assoc, ← sum_div]; rw [show ∑ j, (e j : ℂ) * a j = 0 by exact_mod_cast h0, zero_div]
      simp only [l, mul_sub, sum_sub_distrib, h4, sub_zero]
    rw [h3, sum_mul]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
    have h4 := h1 w hw j
    have h5 := Complex.norm_log_one_add_sub_self_le (h4.trans_lt (by norm_num))
    have h6 : (1 - ‖(a j / w : ℂ)‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) two_pos]; linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    refine mul_le_mul_of_nonneg_left (h5.trans ?_) (abs_nonneg _)
    calc _ ≤ ‖(a j / w : ℂ)‖ ^ 2 * 2 / 2 := by gcongr
      _ = _ := by rw [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]; ring
  have h3 (w : ℂ) (hw : 2 * a₀ ≤ ‖w‖) : DifferentiableAt ℂ l w := by
    have h4 : w ≠ 0 := norm_pos_iff.1 (by linarith)
    refine .fun_sum fun j _ => .const_mul (.clog (by fun_prop (disch := assumption)) (.inl ?_)) _
    have h5 := (Complex.abs_re_le_norm _).trans (h1 w hw j)
    rw [Complex.add_re, Complex.one_re]; linarith [(abs_le.1 h5).1]
  -- the sum
  have h4 (x : ℝ) (hx : 2 * a₀ ≤ x) (w : ℂ) (hw : x < w.re) (j : ℕ) : x + j ≤ ‖w + j‖ := by
    refine le_trans ?_ (Complex.re_le_norm _); simp; linarith
  have h5 (x : ℝ) (hx : 2 * a₀ ≤ x) : Summable (fun j : ℕ => C₁ * (1 / (x + j) ^ 2)) ∧ ∑' j : ℕ, C₁ * (1 / (x + j) ^ 2) ≤ C₁ * (2 / x) := by
    have h6 (m : ℕ) : ∑ j ∈ range m, C₁ * (1 / (x + j) ^ 2) ≤ C₁ * (2 / x) := by
      rw [← mul_sum]
      refine mul_le_mul_of_nonneg_left ((sum_inv_sq_le (by linarith) m).trans (sub_le_self _ ?_)) hC₁
      have : 0 < x + m := add_pos_of_pos_of_nonneg (by linarith) m.cast_nonneg
      positivity
    exact ⟨summable_of_sum_range_le (fun j => by positivity) h6, Real.tsum_le_of_sum_range_le (fun j => by positivity) h6⟩
  have h6 (x : ℝ) (hx : 2 * a₀ ≤ x) (w : ℂ) (hw : x < w.re) (j : ℕ) : ‖l (w + j)‖ ≤ C₁ * (1 / (x + j) ^ 2) := by
    have h7 := h4 x hx w hw j
    have h8 : 0 < x + j := add_pos_of_pos_of_nonneg (by linarith) j.cast_nonneg
    refine (h2 _ (by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)])).trans ?_
    gcongr
  set T : ℂ → ℂ := fun w => ∑' j : ℕ, l (w + j)
  have h7 (x : ℝ) (hx : 2 * a₀ ≤ x) : DifferentiableOn ℂ T {w | x < w.re} :=
    Complex.differentiableOn_tsum_of_summable_norm (h5 x hx).1 (fun j w hw => ((h3 _ (by linarith [h4 x hx w hw j, (j.cast_nonneg : (0 : ℝ) ≤ j)])).comp w
      (by fun_prop)).differentiableWithinAt) (isOpen_lt continuous_const Complex.continuous_re) fun j w hw => h6 x hx w hw j
  have h8 (x : ℝ) (hx : 2 * a₀ ≤ x) (w : ℂ) (hw : x < w.re) : ‖T w‖ ≤ C₁ * (2 / x) :=
    (tsum_of_norm_bounded (h5 x hx).1.hasSum (h6 x hx w hw)).trans (h5 x hx).2
  -- the sequence
  obtain ⟨k₁, hk₁⟩ : ∃ k₁ : ℕ, k₀ ≤ k₁ ∧ 2 * a₀ + 1 ≤ k₁ := ⟨max k₀ ⌈2 * a₀ + 1⌉₊, le_max_left _ _, (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  set L : ℂ := f k₁ * Complex.exp (-T k₁)
  have h9 (k : ℕ) (hk : k₁ ≤ k) : 2 * a₀ + 1 ≤ (k : ℝ) := hk₁.2.trans (by exact_mod_cast hk)
  have h10 (k : ℕ) (hk : k₁ ≤ k) : (f k : ℂ) = f (k + 1) * Complex.exp (l k) := by
    rw [hf k (hk₁.1.trans hk), Complex.ofReal_mul, Complex.ofReal_prod, Complex.exp_sum]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    have h11 := h1 k (by rw [Complex.norm_natCast]; linarith [h9 k hk]) j
    have h12 : |a j / k| ≤ 1 / 2 := by rw [← Real.norm_eq_abs, ← Complex.norm_real]; simpa using h11
    have h13 : 0 < 1 + a j / k := by linarith [(abs_le.1 h12).1]
    rw [Real.rpow_def_of_pos h13, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_log h13.le, mul_comm]
    push_cast; rfl
  have h11 (k : ℕ) (hk : k₁ ≤ k) : T k = l k + T (k + 1 : ℕ) := by
    simp only [T]
    rw [((h5 (2 * a₀) le_rfl).1.of_norm_bounded (h6 (2 * a₀) le_rfl k (by simpa using by linarith [h9 k hk]))).tsum_eq_zero_add]
    push_cast
    simp only [add_zero, add_assoc, add_comm (1 : ℂ)]
  have h12 (k : ℕ) (hk : k₁ ≤ k) : (f k : ℂ) = L * Complex.exp (T k) := by
    induction k, hk using Nat.le_induction with
    | base => simp only [L]; rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    | succ k hk ih =>
      rw [h10 k hk, h11 k hk, Complex.exp_add, mul_left_comm, mul_comm (f (k + 1) : ℂ)] at ih
      exact mul_left_cancel₀ (Complex.exp_ne_zero _) ih
  have h13 (w : ℂ) (hw : 2 * a₀ < w.re) : ‖L * Complex.exp (T w)‖ ≤ ‖L‖ * Real.exp C₁ := by
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ((h8 _ le_rfl w hw).trans ?_))) (norm_nonneg _)
    exact mul_le_of_le_one_right hC₁ ((div_le_one (by linarith)).2 (by linarith))
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ k, |f k| ≤ B := by
    refine ⟨∑ k ∈ range k₁, |f k| + ‖L‖ * Real.exp C₁, fun k => ?_⟩
    rcases lt_or_ge k k₁ with hk | hk
    · exact (single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _) (mem_range.2 hk)).trans (le_add_of_nonneg_right (by positivity))
    · rw [← Real.norm_eq_abs, ← Complex.norm_real, h12 k hk]
      exact (h13 k (by simpa using by linarith [h9 k hk])).trans (le_add_of_nonneg_left (sum_nonneg fun _ _ => abs_nonneg _))
  intro A
  obtain ⟨C, hC⟩ : ∃ C : ℕ, 4 * k₁ + 8 * C₁ + 1 + B + ‖L‖ * Real.exp C₁ + A + ‖L‖ * (16 * C₁) + ‖L‖ ≤ C := ⟨_, Nat.le_ceil _⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hL := norm_nonneg L
  have hk0 : (0 : ℝ) ≤ k₁ := k₁.cast_nonneg
  have hA0 : (0 : ℝ) ≤ A := A.cast_nonneg
  have hLe : 0 ≤ ‖L‖ * Real.exp C₁ := by positivity
  have hLC : 0 ≤ ‖L‖ * (16 * C₁) := by positivity
  have hC1 : 1 ≤ C := by exact_mod_cast (show (1 : ℝ) ≤ C by linarith)
  refine ⟨C, fun _ => L.re, fun _ w => L * Complex.exp (T w), hC1, fun _ => (Complex.abs_re_le_norm _).trans (by linarith),
    fun i j _ => ⟨fun _ k _ => ?_, fun hj => ?_⟩⟩
  · calc |f k| ≤ C := (hB k).trans (by linarith)
      _ ≤ 2 ^ C := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ _ := pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_right _ (hp i))
  have hj' : (C : ℝ) < 2 ^ j := by exact_mod_cast (Nat.le_mul_of_pos_right C (hp i)).trans_lt hj
  have h14 (t : ℝ) (ht : t ∈ Set.Icc (1 / 2 : ℝ) 1) (w : ℂ) (hw : w ∈ ball (2 ^ j * t : ℂ) (2 ^ j / 8)) : 2 * a₀ < w.re := by
    rw [mem_ball, dist_eq_norm] at hw
    have h15 := (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hw)).1
    rw [show (w - 2 ^ j * t).re = w.re - 2 ^ j * t by
      rw [Complex.sub_re, show (2 ^ j * t : ℂ) = ((2 ^ j * t : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]] at h15
    have h16 : (2 : ℝ) ^ j * (1 / 2) ≤ 2 ^ j * t := mul_le_mul_of_nonneg_left ht.1 (by positivity)
    linarith [h9 k₁ le_rfl]
  refine ⟨fun t ht => ⟨((h7 _ le_rfl).mono (h14 t ht)).cexp.const_mul _, fun w hw => (h13 w (h14 t ht w hw)).trans (by linarith)⟩, fun k hk => ?_⟩
  have hk0 : k ≠ 0 := by
    rintro rfl; rw [Nat.size_zero] at hk; rw [← hk, pow_zero] at hj'
    linarith
  have h15 := (man_mem hk0).1
  rw [hk, le_div_iff₀ (by positivity)] at h15
  have hk₁' : 2 * k₁ ≤ k := by exact_mod_cast (show (2 * k₁ : ℝ) ≤ k by linarith)
  have hk₁'' : k₁ ≤ k := by omega
  refine ⟨?_, fun hj2 => ?_⟩
  · show |f k - (L * Complex.exp (T k)).re| ≤ _
    rw [← h12 k hk₁'', Complex.ofReal_re, sub_self, abs_zero]; positivity
  · have hk2 : (2 * k₁ : ℝ) ≤ k := by exact_mod_cast hk₁'
    have h16 := h8 (k / 2) (by linarith [h9 k₁ le_rfl]) k (by rw [Complex.natCast_re]; linarith [h9 k hk₁''])
    have hk3 : (0 : ℝ) < k := by linarith [h9 k hk₁'']
    have h17 : ‖T k‖ ≤ 1 := h16.trans (by rw [← mul_div_assoc, div_le_one (by linarith)]; linarith)
    calc |f k - L.re| = |(L * (Complex.exp (T k) - 1)).re| := by
          rw [mul_sub, mul_one, ← h12 k hk₁'', Complex.sub_re, Complex.ofReal_re]
      _ ≤ ‖L‖ * (2 * (C₁ * (2 / (k / 2)))) := by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((Complex.norm_exp_sub_one_le h17).trans (by linarith)) hL
      _ ≤ ‖L‖ * (2 * (C₁ * (8 / 2 ^ j))) := by
        gcongr ‖L‖ * (2 * (C₁ * ?_))
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; linarith
      _ = ‖L‖ * (16 * C₁) / 2 ^ j := by ring
      _ ≤ 2 ^ (C - A) / 2 ^ (C * p i) := by
        have hAC : A ≤ C := by exact_mod_cast (show (A : ℝ) ≤ C by linarith)
        have h18 : ‖L‖ * (16 * C₁) ≤ 2 ^ (C - A) := calc
          _ ≤ ((C - A : ℕ) : ℝ) := by rw [Nat.cast_sub hAC]; linarith
          _ ≤ _ := by exact_mod_cast Nat.lt_two_pow_self.le
        exact div_le_div₀ (by positivity) h18 (by positivity) (pow_le_pow_right₀ one_le_two hj2.le)
      _ ≤ 1 / 2 ^ (A * p i) := by
        have hAC : A ≤ C := by exact_mod_cast (show (A : ℝ) ≤ C by linarith)
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
        refine pow_le_pow_right₀ one_le_two ?_
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAC
        rw [Nat.add_sub_cancel_left, add_mul]
        have := Nat.le_mul_of_pos_right d (hp i); omega

end Jacobi
