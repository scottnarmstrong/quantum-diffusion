module

public import QD.Defs.M9.Replacement
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Claim `M9MultiplierClaim` (multipliers of a coordinate difference): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder FourierTransform ContDiff

namespace QD.M9MultiplierClaim

/-- **Claim `M9MultiplierClaim`**, §14.13: "If `ψ` is smooth and compactly supported, multiplication by
`ψ((x_i - y_i)/a)` has operator norm on matrices at most `C‖ψ̂‖₁`, uniformly in `a`. … This also applies to products in the three
coordinates, and to smooth functions which vanish near zero and agree with `u^{-k}` for `|u| ≥ 1`, `k ≥ 1`, since the function and
its derivative belong to `L²`."

Clause map: `∃ C` (absolute) `∀ ψ` smooth with compact support, every cube, `a > 0`, coordinate `i`, matrix `Y`:
`‖QD.entryMultiplier ψ a i Y‖ ≤ C ‖ψ̂‖₁ ‖Y‖` with `ψ̂ = 𝓕ψ` (Mathlib's Fourier transform on `ℝ`) and `‖ψ̂‖₁ = ∫ |ψ̂|`.
Second conjunct: for `k ≥ 1`
and smooth `ψ` vanishing on a neighbourhood of `0` with `ψ(u) = u^{-k}` for `|u| ≥ 1`, a constant `C_ψ` uniform in `a, i, Y, Λ`.
Products in the three coordinates are compositions of these multipliers (norms multiply), not restated.
Not vacuous: `ψ = 0`. Uses: Lemma 14.18, Lemma 14.19, Lemma 14.22. Words: Fourier inversion, diagonal unitary
conjugations. -/
def Stmt : Prop :=
  (∃ C : ℝ, ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ), 0 < a →
      matOpNorm (entryMultiplier ψ a i Y) ≤
        C * (∫ ξ, ‖𝓕 (fun t : ℝ => (ψ t : ℂ)) ξ‖) * matOpNorm Y) ∧
  ∀ k : ℕ, 1 ≤ k → ∀ ψ : ℝ → ℝ, ContDiff ℝ ∞ ψ → (∃ δ > 0, ∀ u, |u| < δ → ψ u = 0) →
    (∀ u : ℝ, 1 ≤ |u| → ψ u = u ^ (-(k : ℤ))) →
    ∃ Cψ : ℝ, ∀ (Λ : Finset (Fin 3 → ℤ)) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ), 0 < a →
      matOpNorm (entryMultiplier ψ a i Y) ≤ Cψ * matOpNorm Y

end QD.M9MultiplierClaim
