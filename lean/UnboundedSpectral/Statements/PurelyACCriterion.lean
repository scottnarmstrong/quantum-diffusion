module

public import UnboundedSpectral.Defs.Calculus

/-!
# Pure absolute continuity in `I`: equivalence with absolute continuity of the spectral measures, on a total set
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.PurelyACCriterion

/-- **Pure absolute continuity in `I`, three equivalent forms** (Reed–Simon I, Section VII.2: `𝓗_ac` is a closed
subspace, and `ψ ∈ 𝓗_ac` iff `μ_ψ ≪ Lebesgue`; "the spectrum of `A` is purely absolutely continuous in `I`" means
`Ran 1_I(A) ⊆ 𝓗_ac`).

Clause map (textbook clause; Lean form; difference and reason), for `Φ` with `IsBorelCalculus A Φ` and a Borel set `I`:
* the predicate of `Defs/Calculus` (the form the paper proves, proof of Theorem 1): `IsPurelyACOn Φ I`, i.e.
  `1_N(A) = 0` for every Lebesgue-null Borel `N ⊆ I`.
* "the standard definition": `IsPurelyACOn Φ I ↔ ∀ ψ μ, IsSpectralMeasure A ψ μ → μ.restrict I ≪ volume` (every spectral
  measure, restricted to `I`, is absolutely continuous).
* "it suffices to check a total set" (the paper's "by density", and "annihilates each site orbital
  and therefore vanishes on `𝓗`", proof of Lemma 15.6): for every `S : Set E` whose span is dense,
  `IsPurelyACOn Φ I ↔ ∀ ψ ∈ S, ∀ μ, IsSpectralMeasure A ψ μ → μ.restrict I ≪ volume`.
* `I` is assumed Borel (`MeasurableSet I`): every use has `I` a compact interval.

Uses: (clause (i), absolute continuity: from (4.2) for finitely supported `ψ` to
`1_N(H) = 0`); with `S = range (siteBasis M)` or `finSupp M`. It proves the conjunct
`IsPurelyACOn Φ (Set.Icc a b)` of the main statements from Proposition 3.4(ii), and it shows that `IsPurelyACOn` is the
standard
notion. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ → ∀ I : Set ℝ, MeasurableSet I →
      (IsPurelyACOn Φ I ↔ ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ → μ.restrict I ≪ volume) ∧
      ∀ S : Set E, Dense (Submodule.span ℂ S : Set E) →
        (IsPurelyACOn Φ I ↔ ∀ ψ ∈ S, ∀ μ : Measure ℝ, IsSpectralMeasure A ψ μ → μ.restrict I ≪ volume)

end UnboundedSpectral.PurelyACCriterion
