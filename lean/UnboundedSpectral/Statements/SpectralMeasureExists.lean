module

public import UnboundedSpectral.Defs.Calculus

/-!
# Existence of the spectral measure of a vector, with mass `‖ψ‖²`
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.SpectralMeasureExists

/-- **Existence of the spectral measure** (Reed–Simon I, Theorem VIII.5 and Section VII.2; the resolvent form is
Reed–Simon I, Theorem VIII.5(b) read through the functional calculus, `⟪ψ, (A - z)⁻¹ ψ⟫ = ∫ (s - z)⁻¹ dμ_ψ(s)`).

Every vector `ψ` of a complex Hilbert space has, for a self-adjoint operator `A`, a spectral measure in the sense of
`IsSpectralMeasure` (a finite Borel measure on `ℝ` whose Stieltjes transform is `z ↦ ⟪ψ, (A - z)⁻¹ ψ⟫` off the real axis),
and its total mass is `‖ψ‖²`.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` self-adjoint on the Hilbert space `𝓗`": `∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] (A : E →ₗ.[ℂ] E), IsSelfAdjoint A` (Mathlib's `LinearPMap` and its `IsSelfAdjoint`, `A† = A`, which
  forces a dense domain). The carrier is in `Type` (universe `0`): every use is on `Hil M : Type`; a universe-polymorphic
  statement would put a universe parameter on every proof that takes it as a hypothesis.
* "for every `ψ ∈ 𝓗` there is a finite positive Borel measure `μ_ψ` with `⟪ψ, f(A) ψ⟫ = ∫ f dμ_ψ`": `∀ ψ, ∃ μ,
  IsSpectralMeasure A ψ μ`. The characterizing property of `IsSpectralMeasure` is the resolvent identity at every non-real
  `z`; for the Borel calculus see `BorelCalculusExists`, `BorelCalculusMeasures` (which give the identity for every bounded
  Borel `f`).
* "`μ_ψ(ℝ) = ‖ψ‖²`": `μ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2)`. With `SpectralMeasureUnique` every spectral measure of `ψ` has
  this mass.

Uses: §1.1 (`μ_ψ`), proof of Theorem 1, Lemma 15.6, proof of Lemma 15.6;
every statement quantifying `∀ μ, IsSpectralMeasure A ψ μ → …` is non-vacuous by this one.
Not trivially true: `IsFiniteMeasure` and the identity at every non-real `z` are both required, and for `A` the zero operator
on `ℂ` the measure is forced to be `‖ψ‖² δ₀` (`UnboundedSpectral.Examples.zeroOp_isSpectralMeasure`). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    IsSelfAdjoint A → ∀ ψ : E, ∃ μ : Measure ℝ, IsSpectralMeasure A ψ μ ∧ μ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2)

end UnboundedSpectral.SpectralMeasureExists
