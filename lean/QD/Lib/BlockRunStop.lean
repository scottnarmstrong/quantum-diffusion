module

public import QD.Lib.M6Path

/-!
# Library: the input at time zero and the minimum of a stopping time with a constant
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ENNReal Matrix.Norms.L2Operator

namespace QD.Lib.BlockRun

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma input_zero (S : Matrix Λ Λ ℝ) : input (M := M) S 0 = 0 := by
  simp [input]

/-- A minimum with a constant is a stopping time. -/
lemma isStoppingTime_min_const {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (c : ℝ≥0) :
    IsStoppingTime ℱ (fun ω => ((min (σ ω) c : ℝ≥0) : WithTop ℝ≥0)) := by
  have e : (fun ω => ((min (σ ω) c : ℝ≥0) : WithTop ℝ≥0)) = fun ω => min (σ ω : WithTop ℝ≥0) (c : WithTop ℝ≥0) :=
    funext fun ω => WithTop.coe_min _ _
  rw [e]
  exact hσ.min (isStoppingTime_const ℱ c)

end QD.Lib.BlockRun
