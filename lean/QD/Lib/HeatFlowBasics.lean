module

public import QD.Defs.M17.Filters

/-!
# Library: the Gaussian laws are probability measures; the heat flow of the constant and of a bounded test

`gaussianLaw a S` is a probability measure, `u_1 ≡ 1` and `|u_f| ≤ 1` when `|f| ≤ 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.Lib.HeatFlowBasics

instance instIsProbabilityGaussianLaw (a : R3) (S : Matrix (Fin 3) (Fin 3) ℝ) :
    IsProbabilityMeasure (gaussianLaw a S) := by
  unfold gaussianLaw
  infer_instance

lemma heatFlow_one (D : Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) (u : R3) : heatFlow D (fun _ => 1) s u = 1 := by
  unfold heatFlow
  simp

lemma abs_heatFlow_le (D : Matrix (Fin 3) (Fin 3) ℝ) {f : R3 → ℝ} (hf : ∀ y, |f y| ≤ 1) (s : ℝ) (u : R3) :
    |heatFlow D f s u| ≤ 1 := by
  unfold heatFlow
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun y => ?_)).trans ?_
  · rw [Real.norm_eq_abs]
    exact hf _
  · simp

end QD.Lib.HeatFlowBasics
