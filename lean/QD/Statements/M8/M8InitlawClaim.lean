module

public import QD.Defs.M8.Setup
public import QD.Defs.M2.Directions

/-!
# Claim `M8InitlawClaim` (the initial data keep their law under `P'`): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal

namespace QD.M8InitlawClaim

/-- **Claim `M8InitlawClaim`**, §13.2.

"Under `P'` the initial data have precisely their original Gaussian input law. Thus in the first case Definition 13.1
holds with probability at least `9/10`." ("For the initial data `G_{s₀}, g_{s₀}` ... we always use `Ĥ_{s₀}`, before
the first correction.")

Clause map (paper clause; Lean form; difference and reason):

* The initial data are functions of the input `Ĥ_{s₀} = hermitianBM S Ŵ s₀` (the trace field and resolvent are determined by it,
  Proposition 5.1). "their original Gaussian input law": for every Brownian family `Ŵ` under a probability `P'` (as produced by
  `M8LawClaim`) and every measurable set `B` of input matrices, `P'(Ĥ_{s₀} ∈ B) = P(H_{s₀} ∈ B)` with `H_{s₀} = hermitianBM S W s₀`
  for a Brownian family `W` under `P`. Stated for any two Brownian families: the law of `hermitianBM` at a fixed time depends only on
  `S` and `s₀`.
* "Thus ... Definition 13.1 holds with probability at least `9/10`": with `B` the set of inputs satisfying
  `M8.InitialEstimate`, `P(H_{s₀} ∈ B) ≥ 9/10` implies `P'(Ĥ_{s₀} ∈ B) ≥ 9/10`; this is the case `B = {H | InitialEstimate ...}`
  of the first clause, stated separately because that set need not be shown measurable (outer measures are compared).

Uses: the proof of Proposition 13.2 (initialization under `P'`).

Not vacuous: `P' = P`, `Ŵ = W`.

Words of the proof: `Ŵ` is a Brownian family under `P'`; the law of a finite Gaussian vector. -/
def Stmt : Prop :=
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, ∀ M : ℕ,
  ∀ (Ω Ω' : Type) (mΩ : MeasurableSpace Ω) (mΩ' : MeasurableSpace Ω') (P : Measure Ω) (P' : Measure Ω')
    (ℱ : Filtration ℝ≥0 mΩ) (ℱ' : Filtration ℝ≥0 mΩ')
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (What : LatticeDirection M → ℝ≥0 → Ω' → ℝ),
    IsBrownianFamily P ℱ W → IsBrownianFamily P' ℱ' What →
  ∀ s₀ : ℝ≥0,
    let S := walkMatrix c Λ
    (∀ B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), MeasurableSet B →
      P' {ω | hermitianBM S What s₀ ω ∈ B} = P {ω | hermitianBM S W s₀ ω ∈ B}) ∧
    ∀ (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ)), (s₀ : ℝ) = M8.startTime ℓin →
      (9 / 10 : ℝ≥0∞) ≤ P {ω | M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (hermitianBM S W s₀ ω)} →
      (9 / 10 : ℝ≥0∞) ≤ P' {ω | M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs (hermitianBM S What s₀ ω)}

end QD.M8InitlawClaim
