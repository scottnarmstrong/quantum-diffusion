module

public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import UnboundedSpectral.Statements.SpectralMeasureUnique
import UnboundedSpectral.Proofs.SpectralMeasureUnique.Stieltjes

/-!
# Proof of the uniqueness of the spectral measure of a vector

For a self-adjoint `A` and `Im z > 0`, `z` lies in the resolvent set (`SelfAdjointResolvent`), so `φ = (A - z)⁻¹ ψ` lies in the
domain and solves `(A - z) φ = ψ`. Both spectral measures then have the Stieltjes transform `⟪ψ, φ⟫` at `z`, and finite measures
with equal Stieltjes transforms on the upper half-plane are equal (`ext_of_stieltjes_eq`, ported from an earlier formalization).
-/

@[expose] public section

namespace UnboundedSpectral.SpectralMeasureUnique

/-- Uniqueness of the spectral measure, from the resolvent theorem. -/
theorem proof : UnboundedSpectral.SelfAdjointResolvent.Stmt → UnboundedSpectral.SpectralMeasureUnique.Stmt := by
  intro hR E _ _ _ A hA ψ μ ν hμ hν
  have : MeasureTheory.IsFiniteMeasure μ := hμ.1
  have : MeasureTheory.IsFiniteMeasure ν := hν.1
  refine ext_of_stieltjes_eq fun z hz => ?_
  have hz0 : z.im ≠ 0 := hz.ne'
  obtain ⟨R, hRz⟩ := ((hR E A).2 hA).1 z hz0
  obtain ⟨hd, hsolve⟩ := hRz.1 ψ
  exact (hμ.2 z hz0 ⟨R ψ, hd⟩ hsolve).trans (hν.2 z hz0 ⟨R ψ, hd⟩ hsolve).symm

end UnboundedSpectral.SpectralMeasureUnique
