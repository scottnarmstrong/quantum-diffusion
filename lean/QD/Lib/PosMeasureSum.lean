module

public import QD.Defs.Observables.Position

/-!
# Lower integrals against the position measure

Moved from the proof `QD.Proofs.RandomLocal.PosMeasure` (its copy stays), declaration unchanged:
the measure `∑_x ‖P_x v‖² δ_{x/r}` integrates `f ≥ 0` to `∑_x ‖P_x v‖² f(x/r)` (proof of Theorem 1).
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.PosMeasureSum

variable {M : ℕ}

/-- `∫⁻ f d(posMeasure v r) = ∑_x ‖P_x v‖² f(x/r)`. -/
theorem lintegral_posMeasure (v : Hil M) (r : ℝ) (f : R3 → ENNReal) :
    ∫⁻ y, f y ∂posMeasure M v r =
      ∑' x : Site, ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) * f (r⁻¹ • Site.toE x) := by
  rw [posMeasure, lintegral_sum_measure]
  refine tsum_congr fun x => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

end QD.Lib.PosMeasureSum
