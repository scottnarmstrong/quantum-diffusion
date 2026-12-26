module

public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Föllmer's drift: conditioning Brownian motion on an endpoint event adds an adapted drift of energy at most `2 log(1/p)`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.FollmerDrift

/-- **Föllmer's drift for an endpoint event** (Lehec 2013, Thm. 2; Föllmer 1985). Let `W` be a finite Brownian family for `ℱ`
with continuous paths, `X` a random element known at time `0` (in the paper: the conductances), `T ≥ 0`, and
`A = {(X, W_T) ∈ K}` an event of positive probability `p`. Under `P' = P[· | A]` there is an `ℱ`-progressive drift `β`, zero
after `T`, such that `Ŵ_t = W_t - ∫₀ᵗ β ds` is again a Brownian family for `ℱ` and `𝔼' ∫₀ᵀ |β|² ds ≤ 2 log(1/p)`.

Source: J. Lehec, *Representation formula for the entropy and functional inequalities*, Ann. IHP 49 (2013), Thm. 2 (the
paper's `[Lehec2010, Theorem 2]`): for `μ ≪ γ` on Wiener space with finite entropy, the Föllmer drift `u` satisfies
`H(μ | γ) = ½ 𝔼_μ ∫₀ᵀ |u|²`; with `μ = γ(· | A)`, `H = log(1/p)`. Here the drift is `βₜ = ∇_w log h(t, X, W_t)` with
`h(t, x, w) = P((x, w + W_T - W_t) ∈ K)` (the `h`-transform), and the energy is
`2 (H(P'|_{σ(X, W_T)} ‖ P) - H(P'∘X⁻¹ ‖ P∘X⁻¹)) ≤ 2 log(1/p)`.

Clause map (textbook/paper clause; Lean form; difference and reason):
* "the driving Brownian motions": `IsBrownianFamily P ℱ W`, `κ` finite, with everywhere continuous paths (asserted so that
  `W`, hence `β`, is progressive without completing `ℱ`; `QD.BrownianFamilyExists.Stmt` supplies such `W`).
* "the failure event, closed in the time-one matrix `H^Λ_{s_fin}`" (§13.2), "conditionally on `𝐜`": an event of the
  endpoint and of an `ℱ 0`-measurable `X`, `A = {ω | (X ω, (W i T ω)ᵢ) ∈ K}` with `K` measurable. Lehec's theorem allows any
  event of the path; the endpoint case is the one used, and it gives an explicit drift.
* "`p = P(A) > 0`, `P'` the conditional law": `P A ≠ 0`, `P[|A]` (Mathlib's `ProbabilityTheory.cond`).
* "Brownian motions under `P'` plus the integral of an adapted drift `b`" with "increments after every `s` independent of the
  information at `s`": `IsBrownianFamily (P[|A]) ℱ (fun i t ω => W i t ω - timeIntegral (β i · ω) 0 t)`,
  `β` progressive for `ℱ` (the original filtration; the paper's completion under `P'` is not needed), `β = 0` after `T`, locally
  integrable `P'`-a.s.
* "`𝔼' ∫₀^{s_fin} |b|² ds = 2 log(1/p)`" (only `≤` is used, (13.8)): `∫⁻ ω, ∫⁻ s ∈ (0, T], ∑ᵢ ofReal (βᵢ²) ∂P' ≤
  ofReal (2 log (P A)⁻¹)`. With `X` non-trivial the equality becomes `≤` (the law of `X` also changes), so `≤` is the true
  general form.

Uses: (§13.2, (13.8): `H^Λ_s = Ĥ^Λ_s + ∫₀ˢ Ḣ_u du`, `𝔼' ∫ M ‖Ḣ‖²_HS ≤ CΘ`, from
`p > e^{-2Θ}` and `‖V_ι‖²_HS ≤ C/M`); hence (13.9), the comparison path `H'` ("Under `P'` the initial data have precisely their
original Gaussian input law") and §13.4.

Alternatively DOV
`explicitDensity_exponential_martingale_provider` on `[0, T - δ]`, `δ → 0`. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W → (∀ i ω, Continuous fun t => W i t ω) →
  ∀ (α : Type) [MeasurableSpace α] (X : Ω → α), Measurable[ℱ 0] X →
  ∀ (T : ℝ≥0) (K : Set (α × (κ → ℝ))), MeasurableSet K →
    P {ω | (X ω, fun i => W i T ω) ∈ K} ≠ 0 →
    ∃ β : κ → ℝ≥0 → Ω → ℝ,
      (∀ i, IsStronglyProgressive ℱ (β i)) ∧ (∀ i t ω, T < t → β i t ω = 0) ∧
      (∀ᵐ ω ∂(P[|{ω | (X ω, fun i => W i T ω) ∈ K}]), ∀ i (t : ℝ≥0),
        IntervalIntegrable (fun s : ℝ => β i s.toNNReal ω) volume 0 t) ∧
      IsBrownianFamily (P[|{ω | (X ω, fun i => W i T ω) ∈ K}]) ℱ
        (fun i t ω => W i t ω - timeIntegral (fun s => β i s ω) 0 t) ∧
      ∫⁻ ω, (∫⁻ s in Set.Ioc (0 : ℝ) T, ∑ i, ENNReal.ofReal (β i s.toNNReal ω ^ 2))
          ∂(P[|{ω | (X ω, fun i => W i T ω) ∈ K}]) ≤
        ENNReal.ofReal (2 * Real.log (P {ω | (X ω, fun i => W i T ω) ∈ K}).toReal⁻¹)

end QD.FollmerDrift
