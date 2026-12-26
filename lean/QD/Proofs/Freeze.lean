module

public import QD.Proofs.Freeze.PartOne
public import QD.Proofs.Freeze.Plancherel
public import QD.Statements.M15.Freeze

/-!
# Proposition 20.2: two profile factors before normalization

By unitarity and the spectral theorem, `‖U_λ - W_λ‖² = ∫ f((u-λ)/δ')² |F(u) - F(λ)|²
μ_ψ(du)`; the support of the window and the mean value bound give (20.3), and Tonelli for the squared window gives it and
`‖U‖² = Z_H` (`Freeze/Norms.lean`, `Freeze/PartOne.lean`). For the last identity, `U^j_λ` is the inverse transform of
`g^j(ω) = f̂(ω) e^{-ir²(t - ω/(r²δ'))H} F_j(H)ψ_j` and the transform of `U^j` is `δ' g^j` (Fourier inversion and the transform
of the window, through the spectral Fubini identity, `Freeze/Transform.lean`); Plancherel in `λ` is then Fubini
(`Freeze/Plancherel.lean`), and (20.1) rewrites the pairing.
-/

@[expose] public section

namespace QD.Freeze

/-- **Proposition 20.2**, from the Borel calculus algebra, the calculus and its spectral measures, and the unitary
group. -/
theorem proof : UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.BorelCalculusMeasures.Stmt →
    UnboundedSpectral.UnitaryGroup.Stmt → QD.Freeze.Stmt := by
  intro hA hM hU M H Φ hΦ E δ δ' hδ' hδδ f hf hfs hf2 t r hr
  refine ⟨fun ψ χ hχ hχc => part_one hA hM hU hΦ hδ' hδδ hf hfs hf2 r t ψ hχ hχc, ?_⟩
  intro ψ₁ ψ₂ χ₁ χ₂ hχ₁ hχ₁c hχ₂ hχ₂c q
  exact part_three hA hM hU hΦ hf hfs hδ' (hδ'.trans_le hδδ) hχ₁ hχ₁c hχ₂ hχ₂c hf2 hr t q ψ₁ ψ₂

end QD.Freeze
