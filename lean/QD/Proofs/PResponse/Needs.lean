module

public import QD.Defs.M11.Inputs
public import QD.Defs.Setting.Inputs
public import QD.Lib.BrownianIncrementLaw
public import QD.Lib.ContMeasurable
public import QD.Lib.GoodMeasurable

/-!
# The measurability and law facts needed by Proposition 17.1

"Conditionally on `c`, the sum of the failure probabilities is at most `Cr^kn^{-D_0}`. Given the input at `s_J`, the later
increments are fresh, and on the initial event Proposition 11.1 applies to this list with conditional failure at most
`exp(-J^{0.00002})`."

`QD.Induction.Stmt` and `QD.Propagation.Stmt` bound outer probabilities for a deterministic field `c`; in Proposition 17.1 the
field
`cr` is random (law `μ`, `ℱ₀`-measurable). The averaging over `c` (Fubini, `QD.Lib.SectionAverage`) needs:

* (c) `jointLaw` (proved, `QD.Lib.BrownianIncrementLaw.map_triple_std`): the law of `(cr, W(s₁)/√s₁, (W(s₂) - W(s₁))/√(s₂ - s₁))`
  is `μ ⊗ γ^⊗ ⊗ γ^⊗` (used at `s₁ = s_J`, `s₂ = 1`; the inputs are `QD.Lib.BrownianCubeInput`'s).
* (a) `NeedGoodMeasurable` (proved: `goodMeasurable`, from the `QD.Lib.GoodMeasurable`): `{GoodAtLevel …}` is null
  measurable for `inputLaw μ` in the input coordinates `(c, w)` (`H' = cubeInputOf c w Λ s_J`). Only `Z` with upper parameters
  is needed.
* (b) `contMeasurable` (proved, `QD.Lib.ContMeasurable.nullMeasurableSet_contClauses`): the set where the time-one continuation
  clauses `contClauses` hold is null measurable for `inputLaw₂ μ`. The averaged bad set is `{Good ∧ ¬ contClauses}`, which lies
  inside `{Init ∧ ¬ Good_prop}` section by section (Good gives `Init` by `QD.Lib.GoodInitial`, `Good_prop` gives `contClauses`),
  so no measurability of `Init` or of the path event of Proposition 11.1 is needed.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.PResponse

/-- The standard Gaussian law of the direction values. -/
noncomputable abbrev gaussDirs (M : ℕ) : Measure (LatticeDirection M → ℝ) :=
  Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1

/-- Inputs at two times: the field, the standardized values at `s_J`, the standardized increments on `[s_J, 1]`. -/
abbrev Input₂ (M : ℕ) : Type :=
  Cond × (LatticeDirection M → ℝ) × (LatticeDirection M → ℝ)

/-- The law of `Input₂`: `μ ⊗ γ^⊗ ⊗ γ^⊗`. -/
noncomputable def inputLaw₂ {M : ℕ} (μ : Measure Cond) : Measure (Input₂ M) :=
  μ.prod ((gaussDirs M).prod (gaussDirs M))

/-- **(a)** `GoodAtLevel` is null measurable in the inputs `(c, w)`, with `H' = cubeInputOf c w Λ s_J`. -/
def NeedGoodMeasurable : Prop :=
  ∀ (μ : Measure Cond) (cstar : ℝ) (Rdep : ℕ), IsAdmissibleLaw μ cstar Rdep →
  ∀ (Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ) (M : ℕ), 0 < M → 1 < B →
  ∀ (j n : ℕ) (Λ : Finset Site), IsCubeOfSide Λ n → 18 ≤ lengthJ M B j →
  ∀ (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ), (∀ z ∈ Z, 0 < z.im) → ∀ a e : ℝ,
    NullMeasurableSet {ω : Input M | GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG ω.1 j E 𝒢 Z a e
      (cubeInputOf ω.1 ω.2 Λ (timeOf (lengthJ M B j)))} (inputLaw μ)

/-- **(b)** The time-one continuation clauses (`QD.Lib.ContMeasurable.contClauses`) are null measurable in `(c, w₁, w₂)`,
with `H₀ = cubeInputOf c w₁ Λ s_J` and `H₁ = H₀ + cubeInputOf c w₂ Λ (1 - s_J)`. -/
theorem contMeasurable (hstab : QD.Stability.Stmt) {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ}
    (hμ : IsAdmissibleLaw μ cstar Rdep) {M : ℕ} (hM : 0 < M) {n : ℕ} (hn : 1 ≤ n) {Λ : Finset Site}
    (hΛ : IsCubeOfSide Λ n) {sJ : ℝ} (h0 : 0 ≤ sJ) (h1 : sJ ≤ 1) (U : List ℂ) (hU : ∀ z ∈ U, 0 < z.im) (b : ℝ) :
    NullMeasurableSet {ω : Input₂ M | QD.Lib.ContMeasurable.contClauses (walkMatrix ω.1 Λ) sJ U b
      (cubeInputOf ω.1 ω.2.1 Λ sJ) (cubeInputOf ω.1 ω.2.1 Λ sJ + cubeInputOf ω.1 ω.2.2 Λ (1 - sJ))} (inputLaw₂ μ) :=
  QD.Lib.ContMeasurable.nullMeasurableSet_contClauses hstab hμ.2.1 hμ.2.2.1 hμ.2.2.2.2.2.2 hM hn hΛ h0 h1 U hU b

/-- **(a)** holds: `QD.Lib.GoodMeasurable.nullMeasurableSet_goodAtLevel` is `NeedGoodMeasurable` verbatim. -/
theorem goodMeasurable : NeedGoodMeasurable :=
  QD.Lib.GoodMeasurable.nullMeasurableSet_goodAtLevel

end QD.PResponse
