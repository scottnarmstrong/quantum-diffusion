module

public import QD.Defs.Setting.Lengths
public import QD.Defs.Model.Hamiltonian

/-!
# The level of a scale, "with high probability", and the exponents of §§18–22

* `IsLevelOf M B r j` (Definition 18.1 ): "For a real `r ≥ J_0^{200}` let `J = J_j` be the length of Theorem 3.3 with
  `J^{200} ≤ r < J^{200B}`." A predicate: since `J_{j+1} = J_j^B`, the windows `[J_j^{200}, J_j^{200B})` are consecutive, so the
  level exists and is unique for `r ≥ J_0^{200}` and `B > 1`, `J_0 > 1` (a statement of its own; Lean does not choose it).
* `HoldsWHP Model A` (Definition 18.1 ): "An assertion about `H` and an integer `r` holds *with high probability* if there is `M_0`,
  and for every `M ≥ M_0` there is `C`, such that for every integer `r ≥ C` the assertion holds outside an event of probability at
  most `C r^{-3}`. Here `M_0` depends only on the law of `c` and the fixed data of the assertion, and `C` also on `M`. The event
  may depend on `r`, but not on the parameters for which the assertion is stated simultaneously."
  - The assertion `A M r c H` is a proposition about the sample `(c, H)` at the scale `r`; the parameters stated simultaneously are
    quantified inside `A`, so the exceptional event, which is `{ω | ¬ A M r (c ω) (H ω)}`, does not depend on them.
  - "Outside an event of probability at most `ε`" is `P {ω | ¬ A …} ≤ ε` for the measure `P` (an outer measure on all sets): this
    holds iff some measurable event of probability `≤ ε` contains the failure set (`MeasureTheory.measurableSet_toMeasurable`).
  - `Model M Ω P c H` says which probability spaces carry the model at `M` (for example: `P` a probability measure, the law of `c`
    is the given law, and `IsConditionalHamiltonian M P c H`). `C` is chosen after `M` and before the probability space, so it
    depends on `M` and the law only.
  - "`M_0` depends only on the law of `c` and the fixed data": the order of quantifiers in the statement that uses `HoldsWHP`
    (the law and the data are quantified before it).
* `RowExponents c_D ν ν₁ ν₂` (§18), `M17Powers ν₁ ν₂ σ` ((18.19), §18.5), `BetaChoice B σ β`:
  the constraints on the exponents, as predicates (the paper fixes some exponents with them; statements quantify).
* The lag: `lagCond`, `IsLagIndex B β l j₀` ("the least integer `j₀ ≥ 1` with `B^{-j₀}(1+3(l+2)³) < β/10⁵`"),
  `lagLength M B j j₀ = J_{j-j₀}` (`L`), `D1lag B j₀ = 1200 B^{j₀+1}` (the lag confidence, called `D_1` in the paper; it is renamed,
  since `D_1` is also the count confidence of §14, `D1count`), `shellConst L = L^{1/50}`
  (`K`).
-/

@[expose] public section

open MeasureTheory

namespace QD

/-- **The level of a scale** (Definition 18.1 ): `J_j^{200} ≤ r < J_j^{200B}` with `J_j = lengthJ M B j`. -/
def IsLevelOf (M : ℕ) (B r : ℝ) (j : ℕ) : Prop :=
  lengthJ M B j ^ (200 : ℝ) ≤ r ∧ r < lengthJ M B j ^ (200 * B)

/-- **With high probability** (Definition 18.1 ): there is `M₀`, and for every `M ≥ M₀` there is `C`, such that for every
probability space carrying the model at `M` and every integer `r ≥ C` the assertion `A M r` fails on a set of probability at most
`C r^{-3}`. -/
def HoldsWHP
    (Model : ∀ M : ℕ, ∀ (Ω : Type), [MeasurableSpace Ω] → Measure Ω → (Ω → Cond) → (Ω → Mat M) → Prop)
    (A : ∀ M : ℕ, ℕ → Cond → Mat M → Prop) : Prop :=
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∃ C : ℝ,
    ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (c : Ω → Cond) (H : Ω → Mat M), Model M Ω P c H →
      ∀ r : ℕ, C ≤ r → P {ω | ¬ A M r (c ω) (H ω)} ≤ ENNReal.ofReal (C * (r : ℝ) ^ (-3 : ℝ))

/-- The exponents `ν₁, ν₂` of §18: `0 < ν₂ < min(c_D/10, 0.001)`, `0 < ν₁`, `2ν₁ ≤ ν`, `2ν₁ < 0.005`,
`20ν₁ < ν₂/10`, where `c_D` is a common lower bound for the powers of Proposition 17.1 and Proposition 17.2 and `ν` the exponent
of the spectral
range of Proposition 17.1. -/
def RowExponents (cD ν ν₁ ν₂ : ℝ) : Prop :=
  0 < ν₂ ∧ ν₂ < min (cD / 10) 0.001 ∧ 0 < ν₁ ∧ 2 * ν₁ ≤ ν ∧ 2 * ν₁ < 0.005 ∧ 20 * ν₁ < ν₂ / 10

/-- The constraints (18.19) on `σ` (§18.5): `σ > 0`, `12σ < ν₁`, `2000σ < 1/4`,
`min{ν₁/4 - σ/2, ν₂/10 - σ} ≥ 201σ`. (The paper also requires Proposition 17.2 with power `201σ`; that is a statement, asserted where
used.) -/
def M17Powers (ν₁ ν₂ σ : ℝ) : Prop :=
  0 < σ ∧ 12 * σ < ν₁ ∧ 2000 * σ < 1 / 4 ∧ 201 * σ ≤ min (ν₁ / 4 - σ / 2) (ν₂ / 10 - σ)

/-- The choice of `β` (§18.5): `0 < β < 1/10` and `8000 B β ≤ σ`. -/
def BetaChoice (B σ β : ℝ) : Prop :=
  0 < β ∧ β < 1 / 10 ∧ 8000 * B * β ≤ σ

/-- The condition defining the lag (§18.5): `B^{-j}(1 + 3(l+2)³) < β/10⁵`. -/
def lagCond (B β : ℝ) (l j : ℕ) : Prop :=
  B ^ (-(j : ℝ)) * (1 + 3 * ((l : ℝ) + 2) ^ 3) < β / 10 ^ 5

/-- **The lag** `j₀` (§18.5): the least integer `j₀ ≥ 1` with `B^{-j₀}(1 + 3(l+2)³) < β/10⁵`. A predicate; it exists for
`B > 1`, `β > 0` (a statement), and is unique by minimality. -/
def IsLagIndex (B β : ℝ) (l j₀ : ℕ) : Prop :=
  1 ≤ j₀ ∧ lagCond B β l j₀ ∧ ∀ j : ℕ, 1 ≤ j → j < j₀ → ¬ lagCond B β l j

/-- The lagged length `L = J_{j-j₀}` (§18.5); the paper uses it for `j > j₀`. -/
noncomputable def lagLength (M : ℕ) (B : ℝ) (j j₀ : ℕ) : ℝ :=
  lengthJ M B (j - j₀)

/-- **The lag confidence** `D₁ = 1200 B^{j₀+1}` (§18.5; called `D_1` in the paper). -/
noncomputable def D1lag (B : ℝ) (j₀ : ℕ) : ℝ :=
  1200 * B ^ (j₀ + 1)

/-- The shell constant `K = L^{1/50}` (§18.5, Proposition 19.4). -/
noncomputable def shellConst (L : ℝ) : ℝ :=
  L ^ (1 / 50 : ℝ)

end QD
