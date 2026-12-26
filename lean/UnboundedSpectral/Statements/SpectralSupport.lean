module

public import UnboundedSpectral.Defs.Calculus

/-!
# Spectral measures vanish near real points of the resolvent set (`supp μ_ψ ⊆ σ(A)`)
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.SpectralSupport

/-- **The support of every spectral measure lies in the spectrum** (Reed–Simon I, Section VII.2–VIII.3: `σ(A)` is the
support of the projection-valued measure; equivalently `1_{(e-ε, e+ε)}(A) = 0` when `dist(e, σ(A)) > ε`).

Clause map (textbook clause; Lean form; difference and reason):
* "`A` self-adjoint, `e ∈ ℝ` not in the spectrum": `IsSelfAdjoint A`, `(e : ℂ) ∈ resolventSet A` (the complement of
  `UnboundedSpectral.spectrum A`).
* "some neighbourhood of `e` is `μ_ψ`-null for every `ψ`": `∃ ε > 0, ∀ ψ μ, IsSpectralMeasure A ψ μ →
  μ (Set.Ioo (e - ε) (e + ε)) = 0`. One `ε` for all vectors, as in the textbook (`ε = ‖(A - e)⁻¹‖⁻¹` works); read
  contrapositively: a point of the support of one `μ_ψ` is in the spectrum.

Uses: proof of Theorem 1 ("every `E ∈ I` lies in the support of `μ_ψ`, which is contained in the spectrum"), which
proves the clause `∀ E ∈ I, (E : ℂ) ∈ spectrum (hamOp (H w)).closure` of the statements `QD.Main.Stmt`,
`QD.RandomLocal.Stmt`. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    IsSelfAdjoint A → ∀ e : ℝ, (e : ℂ) ∈ resolventSet A →
      ∃ ε : ℝ, 0 < ε ∧ ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ → μ (Set.Ioo (e - ε) (e + ε)) = 0

end UnboundedSpectral.SpectralSupport
