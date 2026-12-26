module

public import QD.Defs.M5.Gaussian
public import Mathlib.Probability.Independence.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `M5ImaginaryClaim` ((9.7), (9.8), the exterior σ-field): the exact statement

Source: §9, §9.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder

namespace QD.M5ImaginaryClaim

/-- **Text claim `M5ImaginaryClaim`**, §9.2, with the facts of §9 it rests on.

Setting: `H'` Hermitian on a finite index set `ι` (orbitals), `Im z > 0`, a set `𝓘` of coordinates (the orbitals of
`Ω`); `Y = QD.compressedResolvent H' z 𝓘`, `𝒦 = Y⁻¹ = QD.compressionInverse`, `Γ = -Im 𝒦 = QD.compressionGamma`; the resolvent
with `𝓘` deleted is `QD.deletedResolvent H' z 𝓘` (`𝒴^{(Ω)}`).

Clause map (paper clause; Lean form; difference and reason):

* "Since `Im 𝒴 = (Im z)𝒴^*𝒴 ≻ 0`, the compression `Y` is invertible": `IsUnit Y`; also the
  inverses read by `𝒴` and `𝒴^{(Ω)}` exist: `IsUnit (H' - z)`, `IsUnit (H'_{𝓘ᶜ𝓘ᶜ} - z)`.
* ((9.7), §9.2) "`𝒦 = H'_{ΩΩ} - z Id - 𝒲^*𝒴^{(Ω)}_{∂⁺Ω,∂⁺Ω}𝒲`": written with all exterior coordinates,
  `𝒦 = H'_{𝓘𝓘} - z - H'_{𝓘,𝓘ᶜ} 𝒴^{(Ω)} H'_{𝓘ᶜ,𝓘}`. On the graph of §9 the blocks of `H'_{𝓘,𝓘ᶜ}` outside `∂⁺Ω` vanish, which gives
  the paper's form; the general Schur formula is the same identity without that restriction.
* "In particular, `Γ` is determined by `𝓕_Ω`": for Hermitian `H₁, H₂` with the same exterior entries
  (`QD.exteriorEntries 𝓘`, which generate `𝓕_Ω`), `Γ(H₁) = Γ(H₂)`.
* "whereas `H'_{ΩΩ}` is independent of `𝓕_Ω`": under the Gaussian law of §9 (`QD.M5.IsBlockGaussianLaw` on a finite graph),
  `H ↦ H_{𝓘𝓘}` and `H ↦ QD.exteriorEntries 𝓘 H` are independent random variables, for `𝓘 = QD.orbitalsOf M Ω`.
* ((9.8)) "`Γ ⪰ (Im z) Id`, `Im Y = Y^*ΓY = YΓY^*`": `(Γ - (Im z) Id).PosSemidef` and the two identities.

Satisfiable and not vacuous: `H' = 0`, `z = i`: `Y = -i Id`, `Γ = Id`; the Gaussian law exists (`QD.gaussMatLaw`).

Uses: Proposition 9.3, Proposition 9.1 (proof of Lemma 9.8), Proposition 9.9; also Lemma 9.7 ("only
`H'_{ΩΩ}` is random" under the conditioning) and the conditional forms of Lemma 9.7 and Proposition 9.9, which freeze
the exterior entries (their docstrings).

Words of the paper: Schur complementation; the identity `Im(A⁻¹) = -A⁻¹(Im A)A^{-*}`; independence of the Gaussian entries on
distinct pairs. -/
def Stmt : Prop :=
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ), H.IsHermitian → ∀ z : ℂ, 0 < z.im → ∀ I : Finset ι,
    IsUnit (H - z • (1 : Matrix ι ι ℂ)) ∧ IsUnit (compress H Iᶜ - z • (1 : Matrix (Iᶜ : Finset ι) (Iᶜ : Finset ι) ℂ)) ∧
    IsUnit (compressedResolvent H z I) ∧
    compressionInverse H z I =
      compress H I - z • (1 : Matrix I I ℂ) - rectBlock H I Iᶜ * deletedResolvent H z I * rectBlock H Iᶜ I ∧
    (compressionGamma H z I - ((z.im : ℝ) : ℂ) • (1 : Matrix I I ℂ)).PosSemidef ∧
    matImPart (compressedResolvent H z I) =
      (compressedResolvent H z I)ᴴ * compressionGamma H z I * compressedResolvent H z I ∧
    matImPart (compressedResolvent H z I) =
      compressedResolvent H z I * compressionGamma H z I * (compressedResolvent H z I)ᴴ ∧
    ∀ H₂ : Matrix ι ι ℂ, H₂.IsHermitian → exteriorEntries I H = exteriorEntries I H₂ →
      compressionGamma H z I = compressionGamma H₂ z I) ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (G : SimpleGraph σ) (cg Cg : ℝ) (M : ℕ)
    (μ : Measure (Matrix (σ × Fin M) (σ × Fin M) ℂ)), M5.IsBlockGaussianLaw G cg Cg M μ → ∀ Ω : Finset σ,
    IndepFun (fun H : Matrix (σ × Fin M) (σ × Fin M) ℂ => compress H (orbitalsOf M Ω))
      (exteriorEntries (orbitalsOf M Ω)) μ

end QD.M5ImaginaryClaim
