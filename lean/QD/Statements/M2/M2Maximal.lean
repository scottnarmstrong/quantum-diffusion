module

public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M2.Directions
public import QD.Defs.M2.Displacement

/-!
# Lemma 6.6 (Maximal inequality): the exact statement

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance
`Matrix.Norms.L2Operator`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M2Maximal

/-- **Lemma 6.6**.

Clause map (paper clause; Lean form; difference and reason):

* Probability setting (§6.1): a probability space `(Ω, P)` with a filtration `ℱ` and a finite Brownian family `W`
  (`QD.IsBrownianFamily P ℱ W`; the lattice family restricted to a cube is one, `QD/Defs/M2/ItoIntegral.lean`).
* "Let `B_ι` be predictable `n₁ × n₂` matrices": `B : κ → ℝ≥0 → Ω → Matrix m n ℂ` over finite `m`, `n` (`n₁ = |m|`,
  `n₂ = |n|`); predictable is weakened to progressive (`QD.IsItoIntegral` asks progressive integrands, ItoIntegral.lean
  docstring),
  which is more general. The stochastic integral `∫ ∑_ι B_ι dW_ι` is any `I` with `QD.IsItoIntegral P ℱ W B I`
  (it exists by `ItoIntegralExists` when the integrand is locally square integrable; the integral from `s₀` is `I_s - I_{s₀}`).
* "set to zero after a stopping time": not written; the statement is for every such `B` (a `B` set to zero after a stopping time
  is one; the time of stopping enters only through `𝒱(B) ≤ b`, which is then needed only before it). More general.
* "On an interval starting at `s₀`, assume `𝒱(B) ≤ b(s)`, where `b` is deterministic given the information at `s₀` and has
  integral at most `v₀ > 0`": an interval `[s₀, s₁]`; `b : ℝ≥0 → Ω → ℝ` with each `b s` `ℱ_{s₀}`-measurable, almost surely
  integrable on `[s₀, s₁]` with `∫_{s₀}^{s₁} b ≤ v₀` (`QD.timeIntegral`; integrability asserted so the junk `0` is not read);
  almost surely `QD.familyVariance (B · s ω) ≤ b s ω` for `s ∈ [s₀, s₁]`. `v₀` is allowed to be `ℱ_{s₀}`-measurable and
  positive ("conditionally on that information"; a deterministic `v₀` is a special case).
* "Conditionally on that information, for every `u > 0`, `P[sup_s ‖∫_{s₀}^s ∑B_ι dW_ι‖ ≥ u] ≤ (n₁+n₂) exp(-u²/(2v₀))`": in the
  conditional form of the background `SupermartingaleMaximal`: for every `A ∈ ℱ_{s₀}` and every `ℱ_{s₀}`-measurable `u > 0`,
  `P(A ∩ {sup_{s ∈ [s₀,s₁]} ‖I_s - I_{s₀}‖ ≥ u}) ≤ ∫_A (n₁+n₂) exp(-u²/(2v₀)) dP`, the supremum in `ℝ≥0∞`. This is equivalent
  to the conditional probability bound. `s₁` is arbitrary, so the supremum over every bounded interval is covered.

Satisfiable and not vacuous: `B = 0`, `I = 0` (the zero integral, ItoIntegral.lean examples), `b = 0`, any `v₀ > 0`.

Uses: Lemma 10.6, Lemma 10.7, Lemma 10.9, Lemma 10.10 (§10), (6.22) (`M2EntriesClaim`), §7, §8.

Words of the paper's proof: Itô's formula for `Tr exp(λY)`, `Y` the dilation (`M2DilationClaim`); second derivative of the trace
exponential bounded by the endpoint mean; `∑𝒟(B_ι)² ⪯ b`; nonnegative local supermartingale; optional stopping at the first
passage; `λ = u/v₀`. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : κ → ℝ≥0 → Ω → Matrix m n ℂ) (I : ℝ≥0 → Ω → Matrix m n ℂ), IsItoIntegral P ℱ W B I →
  ∀ (s₀ s₁ : ℝ≥0) (b : ℝ≥0 → Ω → ℝ) (v₀ : Ω → ℝ), s₀ ≤ s₁ →
    (∀ s, Measurable[ℱ s₀] (b s)) → Measurable[ℱ s₀] v₀ → (∀ ω, 0 < v₀ ω) →
    (∀ᵐ ω ∂P, IntervalIntegrable (fun s : ℝ => b s.toNNReal ω) volume s₀ s₁ ∧
      timeIntegral (fun s => b s ω) s₀ s₁ ≤ v₀ ω ∧
      ∀ s, s₀ ≤ s → s ≤ s₁ → familyVariance (fun i => B i s ω) ≤ b s ω) →
  ∀ (u : Ω → ℝ), Measurable[ℱ s₀] u → (∀ ω, 0 < u ω) →
  ∀ A : Set Ω, MeasurableSet[ℱ s₀] A →
    P (A ∩ {ω | ENNReal.ofReal (u ω) ≤ ⨆ s ∈ Set.Icc s₀ s₁, ‖I s ω - I s₀ ω‖ₑ}) ≤
      ∫⁻ ω in A, ENNReal.ofReal ((Fintype.card m + Fintype.card n : ℝ) * Real.exp (-(u ω ^ 2) / (2 * v₀ ω))) ∂P

end QD.M2Maximal
