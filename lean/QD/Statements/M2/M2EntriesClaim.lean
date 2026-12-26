module

public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M2.Directions

/-!
# Claim `M2EntriesClaim` (the union bound for entries, (6.22)): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M2EntriesClaim

/-- **Claim `M2EntriesClaim`**, §6.5 ((6.22)).

Clause map (paper clause; Lean form; difference and reason):

* Probability setting as in Lemma 6.6: `(Ω, P, ℱ)`, a finite Brownian family `W` (`QD.IsBrownianFamily`).
* "`N` entries": complex scalar processes `X j`, `j ∈ J` finite and nonempty, `N = |J|`, each of the form
  `X_j(t) = X_j(s₀) + (I_j(t) - I_j(s₀)) + ∫_{s₀}^t D_j` on the interval (almost surely), with `I_j` the Itô integral of the noise
  coefficients `β_j : κ → ℝ≥0 → Ω → ℂ` (`QD.IsItoIntegral` with values in `ℂ` as a real vector space) and drift `D_j`
  (almost surely integrable on the interval, asserted so the junk `0` of `QD.timeIntegral` is not read).
* "with Euclidean norms of their noise coefficients at most `b₁` and absolute drifts at most `b₂`, over an interval of length
  `a₁`": interval `[s₀, s₀ + a₁]`, almost surely `√(∑_ι |β_{j,ι}(s)|²) ≤ b₁` and `|D_j(s)| ≤ b₂` there.
* "provided the bounds are known at the start": `b₁, b₂ ≥ 0` are `ℱ_{s₀}`-measurable (so is `w`; a deterministic `w` is a special
  case).
* "for every `w > 0` … every increment from the start is bounded by `b₁√(2a₁(log(2N) + w)) + b₂a₁` outside an event of conditional
  probability at most `e^{-w}`": for every `A ∈ ℱ_{s₀}`,
  `P(A ∩ {∃ j, ∃ t ∈ [s₀, s₀ + a₁], |X_j(t) - X_j(s₀)| > b₁√(2a₁(log(2N) + w)) + b₂a₁}) ≤ ∫_A e^{-w} dP`.

Satisfiable and not vacuous: `β = 0`, `D = 0`, `X` constant, `I = 0`.

Uses: the paper uses (6.22) in §7, §8, §10
(entrywise increments) through Lemma 6.6.

Words of the paper's justification: "For a complex scalar the prefactor is two and `𝒱(B) = ∑_ι|B_ι|²`"; "This is the union bound
in (6.21)". -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) [Fintype κ]
    (W : κ → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (J : Type) [Fintype J] [Nonempty J] (X I D : J → ℝ≥0 → Ω → ℂ) (β : J → κ → ℝ≥0 → Ω → ℂ),
    (∀ j, IsItoIntegral P ℱ W (β j) (I j)) →
  ∀ (s₀ a₁ : ℝ≥0) (b₁ b₂ w : Ω → ℝ),
    Measurable[ℱ s₀] b₁ → Measurable[ℱ s₀] b₂ → Measurable[ℱ s₀] w →
    (∀ ω, 0 ≤ b₁ ω) → (∀ ω, 0 ≤ b₂ ω) → (∀ ω, 0 < w ω) →
    (∀ᵐ ω ∂P, ∀ j, IntervalIntegrable (fun s : ℝ => D j s.toNNReal ω) volume s₀ (s₀ + a₁) ∧
      ∀ t, s₀ ≤ t → t ≤ s₀ + a₁ →
        X j t ω = X j s₀ ω + (I j t ω - I j s₀ ω) + timeIntegral (fun s => D j s ω) s₀ t ∧
        √(∑ i, ‖β j i t ω‖ ^ 2) ≤ b₁ ω ∧ ‖D j t ω‖ ≤ b₂ ω) →
  ∀ A : Set Ω, MeasurableSet[ℱ s₀] A →
    P (A ∩ {ω | ∃ j, ∃ t, s₀ ≤ t ∧ t ≤ s₀ + a₁ ∧
        b₁ ω * √(2 * a₁ * (Real.log (2 * Fintype.card J) + w ω)) + b₂ ω * a₁ < ‖X j t ω - X j s₀ ω‖}) ≤
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-w ω)) ∂P

end QD.M2EntriesClaim
