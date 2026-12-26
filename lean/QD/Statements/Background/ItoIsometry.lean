module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral

/-!
# Itô isometry, the martingale property and Doob's `L²` maximal inequality for square-integrable Itô integrals
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIsometry

/-- **Square-integrable Itô integrals.** If `𝔼 ∫₀ᵀ ∑ᵢ bᵢ² ds < ∞`, the Itô integral `I = ∑ᵢ ∫ bᵢ dWᵢ` stopped at `T` is a
martingale, `𝔼 I_T = 0`, `𝔼 I_T² = 𝔼 ∫₀ᵀ ∑ᵢ bᵢ² ds` (Itô isometry) and `𝔼 sup_{t ≤ T} I_t² ≤ 4 𝔼 ∫₀ᵀ ∑ᵢ bᵢ² ds` (Doob).

Source: Karatzas–Shreve, Prop. 3.2.10 (isometry, martingale), Thm. 1.3.8 (iv) (Doob's `L²` inequality for continuous
martingales); Revuz–Yor, Ch. IV, Prop. (1.23) and Cor. (1.25). Mathlib has Doob's inequality only for `ℕ`-indexed submartingales
(`MeasureTheory.maximal_ineq`).

Clause map (textbook clause; Lean form; difference and reason):
* "`W` Brownian, `I` the Itô integral of a progressive `b`": `IsBrownianFamily P ℱ W`, `IsItoIntegralReal P ℱ W b I` (real
  case; vector cases follow coordinatewise, by the definition of `QD.IsItoIntegral`).
* "`𝔼 ∫₀ᵀ |b|² < ∞`": `∫⁻ ω, ∫⁻ s ∈ (0, T], ∑ᵢ ofReal (bᵢ(s)²) ∂P < ⊤` (lower Lebesgue integrals: no integrability side condition
  is hidden).
* "`(I_{t ∧ T})_t` is a martingale": `Martingale (fun t ω => I (min t T) ω) ℱ P`.
* "zero mean" (the use at the proof of Lemma 13.10): `∫ ω, I T ω ∂P = 0` (a consequence of the previous clause and `I₀ = 0`,
  stated
  because it is what is used).
* "isometry": equality of lower integrals `∫⁻ ofReal (I_T²) = ∫⁻ ∫⁻ ∑ ofReal (bᵢ²)`.
* "Doob": `∫⁻ ω, ⨆_{t ≤ T} ofReal (I_t(ω)²) ∂P ≤ 4 · ∫⁻ ∫⁻ ∑ ofReal (bᵢ²)`. The supremum over the uncountable `[0, T]` need not be
  measurable; the lower integral is still the right quantity, and it equals the integral of the supremum over rationals a.s.

Uses: proof of Lemma 6.7 ("by the Itô isometry and the maximal inequality for square-integrable martingales, in the
stochastic integral uniformly in probability"; with the linearity clause of `ItoIntegralExists`); proof of Lemma 13.10 ("The
stopped
stochastic integrals have zero expectation, since … bounded coefficients up to stopping"; with the stopping clause of
`ItoIntegralExists`); the expectation bounds. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (b : κ → ℝ≥0 → Ω → ℝ) (I : ℝ≥0 → Ω → ℝ), IsItoIntegralReal P ℱ W b I → ∀ T : ℝ≥0,
    ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (b i s.toNNReal ω ^ 2)) ∂P < ⊤ →
      Martingale (fun t ω => I (min t T) ω) ℱ P ∧ ∫ ω, I T ω ∂P = 0 ∧
        ∫⁻ ω, ENNReal.ofReal (I T ω ^ 2) ∂P =
          ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (b i s.toNNReal ω ^ 2)) ∂P ∧
        ∫⁻ ω, ⨆ (t : ℝ≥0) (_ : t ≤ T), ENNReal.ofReal (I t ω ^ 2) ∂P ≤
          4 * ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (b i s.toNNReal ω ^ 2)) ∂P

end QD.ItoIsometry
