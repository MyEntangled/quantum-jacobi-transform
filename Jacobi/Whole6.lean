import Jacobi.Avg6

/-!
# The whole step of Theorem 6: its gate count and its block

The step prepares the coins, runs the circuit on the side of the positions, the middle part and the inverse of the circuit on
the side of the degrees, and undoes the preparation. It contains one Fourier transform. Its block on the data is the mean
over the coins of the blocks for given coins.
-/

open Finset Matrix

set_option linter.unusedSectionVars false

noncomputable section

namespace Jacobi

lemma only_blocks {ι Γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype Γ] [DecidableEq Γ] (M : Bits Γ → Matrix (Bits ι) (Bits ι) ℂ) :
    Only (Set.range Sum.inl) (blocks M) := fun y x h q hq => by
  rcases q with q | q
  · exact absurd ⟨q, rfl⟩ hq
  · simp only [blocks, of_apply] at h
    split_ifs at h with h1
    · exact congrFun h1 q
    · exact absurd rfl h

namespace T6

variable {m W C₀ C : ℕ} {ιE KQ : Type} [Fintype ιE] [DecidableEq ιE] [Fintype KQ] [DecidableEq KQ]

local notation "Z" => Reg m W C₀ C ιE KQ

lemma SR_sub : (SR : Set Z) ⊆ Set.range Sum.inl := by
  rintro q ((((⟨t, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩) | rfl) <;> exact ⟨_, rfl⟩

lemma SL_sub : (SL : Set Z) ⊆ Set.range Sum.inl := by
  rintro q ((((⟨t, rfl⟩ | ⟨c, rfl⟩) | ⟨c, rfl⟩) | ⟨c, rfl⟩) | rfl) <;> exact ⟨_, rfl⟩

variable {A : unitaryGroup (Fin 2) ℂ} {ζ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → ℤ} {δ : Bits (Fin (m + 2) ⊕ Fin (m + 1)) → Fin 2}

/-- The gate count of the middle part -/
lemma exact_midR {g : ℝ} {w : ℕ} (h : Exact (m + 2) (blocks (step0 A ζ δ : Bits (Coins m W ∅) → _)) 1 g w) :
    Exact (m + 2) (midR A ζ δ : Matrix (Bits Z) (Bits Z) ℂ) 1 (g + 300 * (m + 1)) (w + 10 * (m + 1)) := by
  have h1 := (exact_preG (n := m + 1) (A := A) (β := (.inl () : Coins m W ∅))).embed
    (withCoins (.inl : Fin (m + 2) ↪ Fin (m + 2) ⊕ Fin (m + 1))) le_rfl (show 4 + (m + 1) ≤ w + 10 * (m + 1) by omega)
  have h2 := (exact_postG (n := m + 1) (A := A) (β := (.inl () : Coins m W ∅))).embed
    (withCoins (.inl : Fin (m + 2) ↪ Fin (m + 2) ⊕ Fin (m + 1))) le_rfl (show 5 + 5 * (m + 1) ≤ w + 10 * (m + 1) by omega)
  rw [← blocks_onQubits'] at h1 h2
  have h3 := (h1.mul (h.mono le_rfl (show w ≤ w + 10 * (m + 1) by omega))).mul h2
  rw [blocks_mul, blocks_mul, zero_add, add_zero] at h3
  have h4 : (fun c => onQubits .inl (postG (m + 1) A (fun c => 1 + c (.inl ())) c) *
      (step0 A ζ δ c * onQubits .inl (preG (m + 1) A (fun c => 1 + c (.inl ())) c))) = mid1 A ζ δ (W := W) :=
    funext fun c => (Matrix.mul_assoc _ _ _).symm
  rw [h4] at h3
  rw [midR, blocks_onQubits]
  refine (h3.embed _ le_rfl le_rfl).mono ?_ le_rfl
  push_cast
  linarith

/-- The gate count of the whole step -/
lemma exact_whole {f₀ : ℕ} {gU gR gM gQ : ℝ} {wU wR wM : ℕ} {K₁ K₂ Q : Matrix (Bits Z) (Bits Z) ℂ}
    (hU : Exact (m + 2) K₁ 0 gU wU) (hR : Exact (m + 2) K₂ 0 gR wR) (hM : Exact (m + 2) (midR A ζ δ : Matrix (Bits Z) (Bits Z) ℂ) f₀ gM wM)
    (hQ : Exact (m + 2) Q 0 gQ 0) :
    Exact (m + 2) (Qᴴ * ((K₁ᴴ * (midR A ζ δ * K₂)) * Q)) f₀ (gU + gR + gM + 2 * gQ) (wU + wR + wM) := by
  have h1 := ((((hQ.mono le_rfl (Nat.zero_le (wU + wR + wM))).mul ((((hR.mono le_rfl (by omega)).mul
    (hM.mono le_rfl (by omega))).mul (hU.inv.mono le_rfl (by omega))))).mul (hQ.inv.mono le_rfl (Nat.zero_le _))))
  simp only [zero_add, add_zero] at h1
  refine h1.mono ?_ le_rfl
  linarith

lemma load_loE (k : Bits (Fin (m + 1))) : load (loE m W C₀ C ιE KQ) k = zst k 0 := by
  funext q
  rcases q with ((t | t) | t) | t
  · induction t using Fin.lastCases with
    | last =>
      rw [load, Function.extend_apply' _ _ _ (by rintro ⟨u, hu⟩; simp [loE, dq] at hu)]
      exact (Fin.snoc_last (α := fun _ => Fin 2) _ _).symm
    | cast u =>
      rw [show (Sum.inl (Sum.inl (Sum.inl u.castSucc)) : Z) = loE m W C₀ C ιE KQ u from rfl, load,
        (loE m W C₀ C ιE KQ).injective.extend_apply]
      exact (Fin.snoc_castSucc (α := fun _ => Fin 2) _ _ _).symm
  all_goals
    rw [load, Function.extend_apply' _ _ _ (by rintro ⟨u, hu⟩; simp [loE, dq] at hu)]
    rfl

/-- **The block of the whole step** is the mean over the coins of the blocks for given coins. -/
lemma block_whole {q : Coins m W ∅ ⊕ KQ → ℝ} (hq : ∀ t, q t ∈ Set.Icc (0 : ℝ) 1) {Q : Matrix (Bits Z) (Bits Z) ℂ}
    (hQ : ∀ x y, (Q * pad ((Fin (m + 2) ⊕ Fin (m + 1)) ⊕ Ext m C₀ C ιE) (Coins m W ∅ ⊕ KQ)) x y = if x ∘ Sum.inl = y then ((√(weight q (x ∘ Sum.inr)) : ℝ) : ℂ) else 0)
    {K : Matrix (Bits Z) (Bits Z) ℂ} (hK : Only (Set.range Sum.inl) K) (k j : Bits (Fin (m + 1))) :
    block (loE m W C₀ C ιE KQ) (loE m W C₀ C ιE KQ) (Qᴴ * (K * Q)) k j = ∑ c, (weight q c : ℂ) * K (zst k c) (zst j c) := by
  rw [block, submatrix_apply, load_loE, load_loE]
  conv_lhs => rw [eq_blocks hK]
  exact average_apply hq hQ _ _ _

/-- The circuit of the step does not change the coins. -/
lemma only_whole {aL aR wL wR sgL sgR} (U : LL m W C₀ C ιE KQ A aL wL sgL) (R : RL m W C₀ C ιE KQ A aR wR sgR) :
    Only (Set.range Sum.inl) (U.circᴴ * (midR A ζ δ * R.circ) : Matrix (Bits Z) (Bits Z) ℂ) :=
  (U.only.mono SL_sub).conjTranspose.mul ((only_blocks _).mul (R.only.mono SR_sub))

end T6

end Jacobi
