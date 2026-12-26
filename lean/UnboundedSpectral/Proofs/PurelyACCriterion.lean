module

public import UnboundedSpectral.Statements.PurelyACCriterion
public import UnboundedSpectral.Statements.BorelCalculusMeasures

/-!
# Proof of the criterion for pure absolute continuity

For a spectral measure `μ` of `ψ` and a Borel set `N`, `μ(N) = ‖1_N(A) ψ‖²`, so `1_N(A) ψ = 0` exactly when `μ(N) = 0`. The
kernel of the bounded operator `1_N(A)` is a closed subspace; if it contains a set with dense span, `1_N(A) = 0`.
-/

public section

open MeasureTheory

/-- **Pure absolute continuity in `I`** is absolute continuity on `I` of the spectral measures, and it suffices to check this
on a set with dense span. -/
theorem UnboundedSpectral.PurelyACCriterion.proof : UnboundedSpectral.BorelCalculusMeasures.Stmt →
    UnboundedSpectral.PurelyACCriterion.Stmt := by
  intro hMeas E _ _ _ A Φ hΦ I hI
  have hμN := (hMeas E A Φ hΦ).2.2.1
  have hfwd : IsPurelyACOn Φ I → ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ → μ.restrict I ≪ volume := by
    intro hac ψ μ hμ
    refine Measure.AbsolutelyContinuous.mk fun N hN hN0 => ?_
    rw [Measure.restrict_apply hN, (hμN ψ μ).2 hμ _ (hN.inter hI),
      hac _ Set.inter_subset_right (hN.inter hI) (measure_mono_null Set.inter_subset_left hN0)]
    simp
  have hbwd : ∀ S : Set E, Dense (Submodule.span ℂ S : Set E) →
      (∀ ψ ∈ S, ∀ μ : Measure ℝ, IsSpectralMeasure A ψ μ → μ.restrict I ≪ volume) → IsPurelyACOn Φ I := by
    intro S hS hac N hNI hN hN0
    have hker : Set.EqOn (Φ (N.indicator 1)) (0 : E →L[ℂ] E) S := by
      intro ψ hψ
      obtain ⟨μ, hμ, -⟩ := hΦ.2 ψ
      have h0 : μ N = 0 := by
        rw [← Measure.restrict_eq_self μ hNI]
        exact hac ψ hψ μ hμ hN0
      rw [(hμN ψ μ).2 hμ N hN, ENNReal.ofReal_eq_zero] at h0
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _)))
    exact ContinuousLinearMap.ext_on hS hker
  refine ⟨⟨hfwd, fun h => ?_⟩, fun S hS => ⟨fun hac ψ _ μ hμ => hfwd hac ψ μ hμ, hbwd S hS⟩⟩
  refine hbwd Set.univ ?_ fun ψ _ => h ψ
  rw [Submodule.span_univ, Submodule.top_coe]
  exact dense_univ
