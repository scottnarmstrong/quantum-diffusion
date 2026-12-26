module

public import QD.Defs.M3.Band

/-!
# Library: block-sum band approximations from bounds on the far blocks

The input `M3.HasBlockSumBandApprox` of Lemma 7.10 from bounds on the blocks beyond a width `w`: the truncation `truncBlocks`
to the blocks within `w` has range `w`, and its error is the far blocks. If they are bounded by `f` with row and column sums of `f`
beyond `w` at most `ε`, the truncation is a band approximation to accuracy `ε` (`hasBlockSumBandApprox_of_block_le`); a uniform
bound `K` gives accuracy `|Λ|·K` (`hasBlockSumBandApprox_of_uniform`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.BandApprox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The truncation of an orbital matrix to the blocks within distance `w`. -/
noncomputable def truncBlocks (w : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun p q => if (supDist p.1.1 q.1.1 : ℝ) ≤ w then G p q else 0

lemma orbHasRange_truncBlocks (w : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : OrbHasRange w (truncBlocks w G) := by
  intro x y h
  ext a b
  simp [block, truncBlocks, not_le.2 h]

lemma block_sub_truncBlocks (w : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (G - truncBlocks w G) x y = if w < (supDist x.1 y.1 : ℝ) then block G x y else 0 := by
  ext a b
  by_cases h : w < (supDist x.1 y.1 : ℝ)
  · simp [block, truncBlocks, h, not_le.2 h]
  · simp [block, truncBlocks, h, not_lt.1 h]

/-- **Band approximation from block bounds**: if the blocks beyond `w` are bounded by `f`, and the sums of `f` beyond `w` over
rows and columns are at most `ε`, the truncation within `w` is a block-sum band approximation to accuracy `ε`. -/
theorem hasBlockSumBandApprox_of_block_le {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {w ε : ℝ} (f : Λ → Λ → ℝ)
    (hb : ∀ x y : Λ, w < (supDist x.1 y.1 : ℝ) → ‖block G x y‖ ≤ f x y)
    (hrow : ∀ x : Λ, ∑ y : Λ, (if w < (supDist x.1 y.1 : ℝ) then f x y else 0) ≤ ε)
    (hcol : ∀ y : Λ, ∑ x : Λ, (if w < (supDist x.1 y.1 : ℝ) then f x y else 0) ≤ ε) :
    M3.HasBlockSumBandApprox w ε G := by
  have key : ∀ x y : Λ, matOpNorm (block (G - truncBlocks w G) x y) ≤
      if w < (supDist x.1 y.1 : ℝ) then f x y else 0 := by
    intro x y
    rw [block_sub_truncBlocks]
    split_ifs with h
    · exact hb x y h
    · exact (norm_zero (E := Matrix (Fin M) (Fin M) ℂ)).le
  refine ⟨truncBlocks w G, orbHasRange_truncBlocks w G, fun x => ?_, fun y => ?_⟩
  · exact (Finset.sum_le_sum fun y _ => key x y).trans (hrow x)
  · exact (Finset.sum_le_sum fun x _ => key x y).trans (hcol y)

/-- **Band approximation from a uniform bound beyond `w`**: both absolute block sums beyond `w` are at most `|Λ|·K`. -/
theorem hasBlockSumBandApprox_of_uniform {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {w K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x y : Λ, w < (supDist x.1 y.1 : ℝ) → ‖block G x y‖ ≤ K) :
    M3.HasBlockSumBandApprox w (Fintype.card Λ * K) G := by
  have hs : ∀ (x : Λ) (F : Λ → Prop) [DecidablePred F], ∑ y : Λ, (if F y then K else 0) ≤ Fintype.card Λ * K := by
    intro x F _
    calc ∑ y : Λ, (if F y then K else 0) ≤ ∑ _y : Λ, K := Finset.sum_le_sum fun y _ => by split_ifs <;> linarith
      _ = Fintype.card Λ * K := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact hasBlockSumBandApprox_of_block_le (fun _ _ => K) hb (fun x => hs x _) (fun y => hs y _)

end QD.Lib.BandApprox
