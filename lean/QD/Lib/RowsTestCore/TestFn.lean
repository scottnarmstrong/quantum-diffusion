module

public import QD.Lib.SampleSum
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Complex.OperatorNorm

/-!
# Lemma 18.6: the sampled test `f_r`

"`‖f_r‖₂ ≤ C r^{3/2} J^{5ν₁/2}` by the support and supremum bounds": for a listed real test with support in the ball of radius
`K = J^{ν₁}` and supremum at most `K`, `‖f_r‖_∞ ≤ K` and `‖f_r‖₂² ≤ K² (2rK + 1)³` (`QD.Lib.SampleSum.sum_norm_sq_sample_le` for the
complexified test).
-/

@[expose] public section

open scoped ContDiff

namespace QD.Lib.RowsTestCore

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A listed real test, complexified, is a test function within `K`. -/
lemma isTest_ofReal {K : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ tsupport f ⊆ Metric.closedBall 0 K ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K) :
    IsTestFunctionWithin K (fun u => (f u : ℂ)) := by
  obtain ⟨hs, hsupp, hd⟩ := hf
  have e : (fun u => (f u : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  refine ⟨?_, ?_, fun k hk u => ?_⟩
  · rw [e]
    exact Complex.ofRealCLM.contDiff.comp hs
  · refine (tsupport_comp_subset (g := Complex.ofReal) Complex.ofReal_zero f).trans hsupp
  · rw [e, Complex.ofRealCLM.iteratedFDeriv_comp_left hs.contDiffAt (by exact_mod_cast le_top)]
    refine (Complex.ofRealCLM.norm_compContinuousMultilinearMap_le _).trans ?_
    rw [Complex.ofRealCLM_norm, one_mul]
    exact hd k hk u

/-- The supremum of the sampled test. -/
lemma norm_fr_le {K r : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hd : ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K)
    (x : Λ) : ‖((sampleScaled r f x.1 : ℝ) : ℂ)‖ ≤ K := by
  have h := hd 0 (by norm_num) (r⁻¹ • Site.toE x.1)
  rw [norm_iteratedFDeriv_zero] at h
  rw [Complex.norm_real]
  exact h

/-- The `ℓ²` size of the sampled test. -/
lemma sum_norm_sq_fr_le {K r : ℝ} (hr : 0 < r) (hK : 0 ≤ K) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧ tsupport f ⊆ Metric.closedBall 0 K ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K) :
    ∑ x : Λ, ‖((sampleScaled r f x.1 : ℝ) : ℂ)‖ ^ 2 ≤ K ^ 2 * (2 * (r * K) + 1) ^ 3 :=
  QD.Lib.SampleSum.sum_norm_sq_sample_le Λ hr hK (isTest_ofReal hf)

end QD.Lib.RowsTestCore
