module

public import QD.Proofs.PResponse.EqualCore
public import QD.Defs.Setting.Inputs
public import QD.Lib.ContinuationReverse

/-!
# Proposition 17.1: one pair of equal signs (Step 3)

From the (G5) same-sign error `h^{-2}‖X - K‖ ≤ b` (`QD.sameSignError`,
`h^{-2} = τ + η`), a kernel bound `‖K‖ ≤ k` and `τk + b ≤ ½` (`equal_pair`):

* `1 - τXS` is invertible and `τ‖𝒴‖ ≤ 1` (`‖𝒴‖ ≤ J²`);
* both lines of (17.4) with `ū = 0` are at most `r^{-2}τ^{-1}F²` and `2r^{-2}τ^{-1}F` for test norms `≤ F`.

Two lower parameters: `sameSignError_conjTranspose`, `norm_conjTranspose_eq` (apply `equal_pair` to `Xᴴ`, `Kᴴ`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset Site}

/-- Two lower parameters (proof of Proposition 17.1, "also for two lower parameters by adjunction"): with `X_s = (X'_s)ᴴ`
(`QD.Lib.OppositeSigns.twoRes_conjTranspose_conjTranspose`) the (G5) error of `X'` against `K'` is that of `X` against `K'ᴴ`. -/
lemma sameSignError_conjTranspose (τ η : ℝ) (X K : Matrix Λ Λ ℂ) :
    sameSignError τ η Xᴴ Kᴴ = sameSignError τ η X K := by
  unfold sameSignError
  rw [← Matrix.conjTranspose_sub]
  congr 1
  exact Matrix.l2_opNorm_conjTranspose (X - K)

lemma norm_conjTranspose_eq (K : Matrix Λ Λ ℂ) : ‖Kᴴ‖ = ‖K‖ := Matrix.l2_opNorm_conjTranspose K

end QD.PResponse
