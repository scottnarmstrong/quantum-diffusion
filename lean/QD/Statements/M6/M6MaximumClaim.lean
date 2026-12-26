module

public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M2.Directions
public import QD.Defs.M2.Displacement

/-!
# Text claim `M6MaximumClaim` ((10.22): maximal bound with a deterministic variance bound): the exact statement

Source: §10.4.

`‖·‖` on rectangular matrices is the operator norm on Euclidean spaces (Mathlib's scoped instance `Matrix.Norms.L2Operator`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M6MaximumClaim

/-- **Text claim `M6MaximumClaim`** ((10.22)), §10.4.

Probability setting as in `QD.M2Maximal.Stmt`: a filtered probability space, a finite Brownian family `W` (`QD.IsBrownianFamily`), an
integrand `B` (progressive, as `QD.IsItoIntegral` asks) and a stochastic integral `I` of `∑_ι B_ι dW_ι` (`QD.IsItoIntegral`).

Clause map (paper clause; Lean form; difference and reason):

* "For a stopped matrix martingale starting from zero with noise coefficients `B_ι` of size `n₁ × n₂`": the increment `I_s - I_{s₀}` of the
  integral from the left endpoint `s₀`; `B : κ → ℝ≥0 → Ω → Matrix m n ℂ`, `n₁ = |m|`, `n₂ = |n|`. "Stopped": the bound below is only
  required on the interval, almost surely, so a `B` set to zero after a stopping time is covered (as in `QD.M2Maximal.Stmt`).
* "a deterministic bound `𝒱(B) ≤ a(s)`": `a : ℝ≥0 → ℝ` deterministic, integrable on `[s₀, s₁]` (hypothesis: the paper's integral of `a`
  is a number), and almost surely `QD.familyVariance (B · s) ≤ a(s)` for `s ∈ [s₀, s₁]`.
* "where the integrals start at the left endpoint of the interval and the integral of `a` over it is positive": `0 < ∫_{s₀}^{s₁} a`
  (`QD.timeIntegral`).
* "gives, for `u > 0`, `P[sup_{s'} ‖∫^{s'} ∑_ι B_ι dW_ι‖ ≥ u(∫a)^{1/2}] ≤ (n₁+n₂)e^{-u²/2}`": the supremum over `s' ∈ [s₀, s₁]` in
  `[0, ∞]`, outer measure.
* "We take `u = M^{0.48}`. In this subsection we may therefore make polynomially many comparisons in `n+M`, with total exceptional
  probability at most `(n+M)^{C_q}exp(-cM^{0.96})`": how the bound is used (a union bound), not a separate assertion.

Satisfiable and not vacuous: `B = 0`, `I = 0`, `a = 1`.

Uses: Lemma 10.6, Lemma 10.7, Lemma 10.9, Lemma 10.10, Proposition 10.1 (the nets for `‖H‖`).

Words of the paper: Lemma 6.6 with `v₀ = ∫ a` (deterministic) and `u` replaced by `u v₀^{1/2}`. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (m n : Type) [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    (B : κ → ℝ≥0 → Ω → Matrix m n ℂ) (I : ℝ≥0 → Ω → Matrix m n ℂ), IsItoIntegral P ℱ W B I →
  ∀ (s₀ s₁ : ℝ≥0) (a : ℝ≥0 → ℝ), s₀ ≤ s₁ →
    IntervalIntegrable (fun s : ℝ => a s.toNNReal) volume s₀ s₁ → 0 < timeIntegral a s₀ s₁ →
    (∀ᵐ ω ∂P, ∀ s, s₀ ≤ s → s ≤ s₁ → familyVariance (fun i => B i s ω) ≤ a s) →
  ∀ u : ℝ, 0 < u →
    P {ω | ENNReal.ofReal (u * √(timeIntegral a s₀ s₁)) ≤ ⨆ s ∈ Set.Icc s₀ s₁, ‖I s ω - I s₀ ω‖ₑ} ≤
      ENNReal.ofReal ((Fintype.card m + Fintype.card n : ℝ) * Real.exp (-(u ^ 2) / 2))

end QD.M6MaximumClaim
