module

public import QD.Defs.M12.Coefficients
public import QD.Lib.LagPowers
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: a rate of convergence of the coefficients gives their limit

Proposition 3.6 gives `a_M, ρ_M` with `‖a_J - a_M‖ + |ρ_J - ρ_M| ≤ CJ^{-c}` at the lengths
`J = J_j`; the statements of §§18–22 read `𝒟_M` through the limit predicate `QD.IsCoeffLimit` (Proposition 17.2). Since
`J_j → ∞`,
the rate gives the limit. Also: a matrix sequence whose `matOpNorm` distance to `a` tends to zero converges to `a`.
-/

@[expose] public section

open Filter Topology
open scoped Matrix.Norms.L2Operator

namespace QD.Lib.CoeffLimitRate

/-- A sequence of matrices whose `matOpNorm` distance to `a` tends to `0` converges to `a`. -/
lemma tendsto_of_matOpNorm_sub {𝕜 n ι : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {l : Filter ι}
    {A : ι → Matrix n n 𝕜} {a : Matrix n n 𝕜} (h : Tendsto (fun i => matOpNorm (A i - a)) l (𝓝 0)) :
    Tendsto A l (𝓝 a) :=
  tendsto_iff_norm_sub_tendsto_zero.2 h

/-- **A rate gives the limit pair**: if at every length `J_j` (`M ≥ 1`, `B > 1`) every `a_{J_j}` exists and
`‖a_{J_j} - a‖ + |ρ_{J_j} - ρ| ≤ C J_j^{-c}` with `c > 0`, then `(a, ρ)` is the limit `QD.IsCoeffLimit μ M B E a ρ`. -/
lemma isCoeffLimit_of_rate {μ : MeasureTheory.Measure Cond} {M : ℕ} {B E C c : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ} {ρ : ℝ}
    (hM : 1 ≤ M) (hB : 1 < B) (hc : 0 < c)
    (h : ∀ (j : ℕ) (sol : UpperSolMap M),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
        (∃ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A) ∧
        ∀ A, IsCoeffMatrixJ (inputLaw μ) sol E (lengthJ M B j) A →
          matOpNorm (A - a) + |massJ (inputLaw μ) sol E (lengthJ M B j) - ρ| ≤ C * lengthJ M B j ^ (-c)) :
    IsCoeffLimit μ M B E a ρ := by
  intro sol hsol
  refine ⟨fun j => (h j (sol j) (hsol j)).1, fun A hA => ?_⟩
  have hJ : Tendsto (fun j => lengthJ M B j) atTop atTop := by
    simpa only [zero_add] using QD.Lib.LagPowers.tendsto_lengthJ hM hB 0
  have hb : Tendsto (fun j => C * lengthJ M B j ^ (-c)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using ((tendsto_rpow_neg_atTop hc).comp hJ).const_mul C
  have hle := fun j => (h j (sol j) (hsol j)).2 (A j) (hA j)
  have hn : ∀ j, 0 ≤ matOpNorm (A j - a) := fun j => norm_nonneg _
  refine ⟨tendsto_of_matOpNorm_sub (squeeze_zero hn (fun j => ?_) hb), ?_⟩
  · linarith only [hle j, abs_nonneg (massJ (inputLaw μ) (sol j) E (lengthJ M B j) - ρ)]
  · refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hb)
    rw [Real.norm_eq_abs]
    linarith only [hle j, hn j]

end QD.Lib.CoeffLimitRate
