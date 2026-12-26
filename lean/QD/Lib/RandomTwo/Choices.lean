module

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.InnerProductSpace.Basic
public import UnboundedSpectral.Defs.Calculus
public import QD.Defs.Observables.Position

/-!
# Choices: a smooth cutoff, and calculi that agree on bounded Borel functions

§4 ("Choices"): a smooth `F_0` with `0 ≤ F_0 ≤ 1`, `F_0 = 1` on `I` and support in the
interior of `I'`. For clause (ii) any such cutoff serves (the paper's partition of unity is needed only in clause (iii)); here it
is a `ContDiffBump`. Two Borel calculi of the same operator agree on bounded Borel functions (`BorelCalculusUnique`), so the
objects of the clauses (`e^{-itH}`, `1_B(H)`, spectral measures) do not depend on the calculus.
-/

@[expose] public section

open UnboundedSpectral
open scoped ContDiff

namespace QD.Lib.RandomTwo

/-- A smooth cutoff `F` with `0 ≤ F ≤ 1`, `F = 1` on `[a, b]` and `tsupport F ⊆ (a', b')`. -/
theorem exists_cutoff {a b a' b' : ℝ} (haa : a' < a) (hab : a ≤ b) (hbb : b < b') :
    ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ tsupport F ⊆ Set.Ioo a' b' ∧ (∀ s, 0 ≤ F s ∧ F s ≤ 1) ∧
      ∀ s ∈ Set.Icc a b, F s = 1 := by
  set m := min (a - a') (b' - b)
  have hm : 0 < m := lt_min (by linarith) (by linarith)
  have hma : m ≤ a - a' := min_le_left _ _
  have hmb : m ≤ b' - b := min_le_right _ _
  let f : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2 + m / 3, (b - a) / 2 + 2 * m / 3, by linarith, by linarith⟩
  refine ⟨f, f.contDiff, ?_, fun s => ⟨f.nonneg, f.le_one⟩, fun s hs => f.one_of_mem_closedBall ?_⟩
  · rw [f.tsupport_eq]
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hs
    change -((b - a) / 2 + 2 * m / 3) ≤ s - (a + b) / 2 ∧ s - (a + b) / 2 ≤ (b - a) / 2 + 2 * m / 3 at hs
    constructor <;> linarith [hs.1, hs.2]
  · rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -((b - a) / 2 + m / 3) ≤ s - (a + b) / 2 ∧ s - (a + b) / 2 ≤ (b - a) / 2 + m / 3
    constructor <;> linarith [hs.1, hs.2]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Calculi agreeing on bounded Borel functions have the same unitary group. -/
theorem evol_congr {Φ Ψ : (ℝ → ℂ) → E →L[ℂ] E}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) (t : ℝ) : evol Φ t = evol Ψ t := by
  refine h _ ?_ ⟨1, fun s => ?_⟩
  · exact Complex.measurable_exp.comp ((measurable_const.mul Complex.measurable_ofReal).neg)
  · rw [Complex.norm_exp]
    simp

theorem indicator_bounded (B : Set ℝ) : ∃ C : ℝ, ∀ s, ‖B.indicator (1 : ℝ → ℂ) s‖ ≤ C :=
  ⟨1, fun s => by by_cases hs : s ∈ B <;> simp [hs]⟩

/-- Calculi agreeing on bounded Borel functions have the same spectral measures. -/
theorem isSpectralMeasureOfCalculus_congr {Φ Ψ : (ℝ → ℂ) → E →L[ℂ] E}
    (h : ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f) (ψ : E) (μ : MeasureTheory.Measure ℝ) :
    IsSpectralMeasureOfCalculus Φ ψ μ ↔ IsSpectralMeasureOfCalculus Ψ ψ μ := by
  refine forall₂_congr fun B hB => ?_
  rw [h _ (measurable_one.indicator hB) (indicator_bounded B)]

end QD.Lib.RandomTwo
