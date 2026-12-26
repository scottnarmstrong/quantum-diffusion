module

public import QD.Defs.M1.Matrices
public import QD.Lib.MomentKernel

/-!
# Lemma 13.8: the block bound along a chain of corrections

"Summing these changes and the jumps gives the stated block bound." Along a chain `A₀, …, A_m` of resolvents (the right values
at the corrections and the left values before them, then the value at the time asked), every block of `A_m - A₀` is at most the
sum of the blocks of the consecutive differences (`norm_block_chain_le`); with at most `2K_corr` pieces, each at most
`ℓ_in^{-0.02}/(2K_corr)` (Step 3 for the intervals, `CIntervalBound`; the corrections step for the jumps, `ℓ_in^{-700}`), the
total is at most
`ℓ_in^{-0.02}` (`norm_block_chain_le_of_pieces`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

/-- The blocks of a difference. -/
lemma block_sub {σ : Type*} {M : ℕ} (A B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    block (A - B) x y = block A x y - block B x y := by
  ext a b
  simp [block]

variable {σ : Type*} {M : ℕ}

/-- **Blocks along a chain**: `‖(A_m - A₀)_{xy}‖ ≤ ∑_{i < m} ‖(A_{i+1} - A_i)_{xy}‖`. -/
lemma norm_block_chain_le (A : ℕ → Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (m : ℕ) :
    matOpNorm (block (A m - A 0) x y) ≤ ∑ i ∈ Finset.range m, matOpNorm (block (A (i + 1) - A i) x y) := by
  induction m with
  | zero =>
    have e : block (0 : Matrix (σ × Fin M) (σ × Fin M) ℂ) x y = 0 := by
      ext a b
      simp [block]
    simp [QD.Lib.Moment.matOpNorm_eq_norm, e]
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have e : block (A (m + 1) - A 0) x y = block (A (m + 1) - A m) x y + block (A m - A 0) x y := by
      simp only [block_sub]
      abel
    rw [e]
    simp only [QD.Lib.Moment.matOpNorm_eq_norm] at ih ⊢
    linarith [norm_add_le (block (A (m + 1) - A m) x y) (block (A m - A 0) x y)]

end QD.M8Distances
