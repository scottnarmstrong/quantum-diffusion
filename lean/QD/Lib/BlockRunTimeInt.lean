module

public import QD.Lib.Ito

/-!
# Library: time integrals of pairs `(1, D)` and the comparison of an integrated drift with an integrated nonnegative bound
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.BlockRun

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] in
lemma intervalIntegrable_pair {f : ℝ → V} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    IntervalIntegrable (fun s => ((1 : ℝ), f s)) volume a b :=
  ⟨(intervalIntegrable_const (c := (1 : ℝ))).1.prodMk hf.1, (intervalIntegrable_const (c := (1 : ℝ))).2.prodMk hf.2⟩

lemma integral_pair_one {f : ℝ → V} {a b : ℝ} (hf : IntervalIntegrable f volume a b) :
    ∫ s in a..b, ((1 : ℝ), f s) = (b - a, ∫ s in a..b, f s) := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have h := intervalIntegrable_pair hf
  refine Prod.ext ?_ ?_
  · have e := (ContinuousLinearMap.fst ℝ ℝ V).intervalIntegral_comp_comm h
    simp only [ContinuousLinearMap.coe_fst', intervalIntegral.integral_const, smul_eq_mul, mul_one] at e
    exact e.symm
  · exact ((ContinuousLinearMap.snd ℝ ℝ V).intervalIntegral_comp_comm h).symm

/-- An integrated drift is at most the integral of a nonnegative integrable bound if it is bounded before the end. -/
lemma timeIntegral_le_of_lt {D g : ℝ≥0 → ℝ} {t : ℝ≥0}
    (hg : IntervalIntegrable (fun r : ℝ => g r.toNNReal) volume ((0 : ℝ≥0) : ℝ) t) (hg0 : ∀ s, 0 ≤ g s)
    (hb : ∀ s : ℝ≥0, s < t → D s ≤ g s) : timeIntegral D 0 t ≤ timeIntegral g 0 t := by
  unfold timeIntegral
  have h0 : 0 ≤ ∫ r in ((0 : ℝ≥0) : ℝ)..(t : ℝ), g r.toNNReal :=
    intervalIntegral.integral_nonneg (by simp) fun r _ => hg0 _
  by_cases hD : IntervalIntegrable (fun r : ℝ => D r.toNNReal) volume ((0 : ℝ≥0) : ℝ) t
  · refine intervalIntegral.integral_mono_on_of_le_Ioo (by simp) hD hg fun r hr => hb _ ?_
    rw [NNReal.coe_zero] at hr
    exact Real.toNNReal_lt_iff_lt_coe hr.1.le |>.2 hr.2
  · rw [intervalIntegral.integral_undef hD]
    exact h0

end QD.Lib.BlockRun
