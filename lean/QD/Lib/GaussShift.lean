module

public import QD.Lib.BLDistance

/-!
# Library: shifting the mean of Gaussian laws

`N(a, S)` is the image of `N(0, S)` under the translation by `a`, so the bounded-Lipschitz distance between two Gaussian laws
with a common mean is that of the centred laws at most. Used for Proposition 3.8 (the
laws `δ_{x₀/r} * N(0, 2|t|𝒟_M(λ))` compared through the centred coupling of Lemma 21.3).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.Lib.GaussShift

/-- `N(a, S)` is the translate by `a` of `N(0, S)`. -/
lemma gaussianLaw_eq_map_add (a : R3) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    gaussianLaw a S = (gaussianLaw 0 S).map (fun x => a + x) := by
  unfold gaussianLaw multivariateGaussian
  rw [Measure.map_map (measurable_const_add a) (by fun_prop)]
  congr 1
  funext x
  simp

/-- `d_BL(N(a, S₁), N(a, S₂)) ≤ d_BL(N(0, S₁), N(0, S₂))`. -/
lemma dBL_gaussianLaw_le (a : R3) (S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ) :
    dBL (gaussianLaw a S₁) (gaussianLaw a S₂) ≤ dBL (gaussianLaw 0 S₁) (gaussianLaw 0 S₂) := by
  rw [gaussianLaw_eq_map_add a S₁, gaussianLaw_eq_map_add a S₂]
  have h₁ : IsProbabilityMeasure (gaussianLaw 0 S₁) := by
    unfold gaussianLaw
    infer_instance
  have h₂ : IsProbabilityMeasure (gaussianLaw 0 S₂) := by
    unfold gaussianLaw
    infer_instance
  have hL : LipschitzWith 1 fun x : R3 => a + x :=
    LipschitzWith.of_dist_le_mul fun x y => by simp
  exact QD.Lib.BLDistance.dBL_map_le hL _ _

end QD.Lib.GaussShift
