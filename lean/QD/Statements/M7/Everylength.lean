module

public import QD.Defs.M6.Initial
public import QD.Defs.M6.Profiles
public import QD.Defs.M3.Band
public import QD.Defs.M2.Directions

/-!
# Proposition 12.4 (The initial estimate at every length): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Everylength

/-- **Proposition 12.4** (setting §12.3; proof Proposition 12.4).

Clause map (paper clause; Lean form; difference and reason):

* Setting: the Brownian path of (H) on the cube starting at zero, "conditionally on a fixed field satisfying (C3)": a
  deterministic field `c` with (C3), a Brownian family `W` and `H_s = hermitianBM S W s`.
* Constants: `C_pr` is fixed by the walk estimate (§10.1): `∃ C_pr⁰, ∀ C_pr ≥ C_pr⁰` (a larger profile constant weakens the
  profile bound). "`C_emp` above the fixed bounds ... with room at least one" (§10.3): `∃ C_emp⁰, ∀ C_emp ≥ C_emp⁰`. The input
  order `q₀` is that of (11.5): `∃ q₀⁰, ∀ q₀ ≥ q₀⁰`. `0 < ν₀ ≤ 10^{-16}`. "Fix `b > 10³/ν₀`, `D > 0`", the grid
  comparability constant `C_g ≥ 1`; "For large `M`": `∃ M₀, ∀ M ≥ M₀`.
* "Let `J ≥ M^b`, `n ≥ J^{90}` and `log(n+1) ≤ M^{0.95}`."
* "one prescribed parameter of Definition 10.2 with its adjoint and repetition": `z = E` (`η = 0`) or `M6.IsInitialParams J n [z]`
  (`n^{-2} ≤ Im z ≤ J^{-10}`), real part in `I`. "on the singleton grid for `Im z > 0` and on any prescribed grid of sides comparable
  to `J^{0.6}` for `Im z = 0`": `M6.singletonGrid Λ`; resp. every cell is a box with sides `≥ C_g⁻¹ J^{0.6}` and the cells have
  diameter `≤ C_g J^{0.6}`.
* "outside probability `(n+M)^{-D}`": `P(¬Good) ≤ (n+M)^{-D}` (unconditional, for the fixed field).
* "the initial estimate at `J` holds with error `M^{-0.47}`": `M6.InitialEstimateUpper/Real ... J (M^{-0.47})` for `H_{s_J}`;
  "with `‖g_{s_J} - msc‖_∞ ≤ M^{-0.47}`, the displacement errors below `1/5` and `J^{ν₀/2}` in place of `R` in the block bound":
  for every solution `g` at `s_J` (unique by Proposition 5.1), `‖g_x - msc‖ ≤ M^{-0.47}`, `displacementError < 1/5` (`i = 1,2,3`),
  `‖G_{xy}‖ ≤ J^{ν₀/2} p_J(x, y)` (order `q₀`).

Uses: Lemma 14.21, Lemma 14.8, Lemma 15.5, `M7bEveryJ0Claim`.

Not vacuous: the probability bound is a nontrivial assertion for large `M`.

Words of the proof: case `J < L₀^{100/ν₀}`: Proposition 10.1, Proposition 10.3, Schur's test on profiles; case `J ≥ L₀^{100/ν₀}`:
Proposition 10.3
at `L₀ = M^b`, Markov property, Proposition 11.1 with the family of Proposition 11.6 (`q₁ = q₀`); Lemma 5.15, Lemma 5.17;
`M7aBlockNetsClaim`; union bound. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 →
  ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ Cemp₀ : ℝ, ∀ Cemp : ℝ, Cemp₀ ≤ Cemp →
  ∃ q₀₀ : ℕ, ∀ q₀ : ℕ, q₀₀ ≤ q₀ →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∀ b : ℝ, 10 ^ (3 : ℕ) / ν₀ < b → ∀ D : ℝ, 0 < D → ∀ Cg : ℝ, 1 ≤ Cg →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ J : ℝ, (M : ℝ) ^ b ≤ J → ∀ n : ℕ, J ^ (90 : ℝ) ≤ n → Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf J →
    let S := walkMatrix c Λ
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W sJ ω
    let err : ℝ := (M : ℝ) ^ (-0.47 : ℝ)
    let Extra : ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun z m g G =>
      (∀ x, ‖g x - m‖ ≤ err) ∧
      (∀ i : Fin 3, displacementError (tauOf J) z.im i (twoRes G Gᴴ)
          (walkKernel S sJ m (conj m)) < 1 / 5) ∧
      ∀ x y, matOpNorm (block G x y) ≤ J ^ (ν₀ / 2) * profile Cpr q₀ J x.1 y.1
    -- an upper parameter, singleton grid
    (∀ z : ℂ, M6.IsInitialParams J n [z] → z.re ∈ Set.Icc a b' →
      P {ω | ¬ (M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J err (M6.singletonGrid Λ) [z] (H ω) ∧
          ∀ g : Λ → ℂ, IsUpperSolution (H ω) S sJ z g →
            Extra z (scStieltjes z) g (shiftedResolvent (H ω) S sJ z g))} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D))) ∧
    -- a real parameter, a grid of sides comparable to `J^{0.6}`
    ∀ E : ℝ, E ∈ Set.Icc a b' → ∀ 𝒢 : Finpartition Λ,
      (∀ Q ∈ 𝒢.parts, IsBoxWithSidesAtLeast (Cg⁻¹ * J ^ (0.6 : ℝ)) Q) → (M3.gridDiameter 𝒢 : ℝ) ≤ Cg * J ^ (0.6 : ℝ) →
      P {ω | ¬ (M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J err 𝒢 E (H ω) ∧
          ∀ g : Λ → ℂ, IsPositiveBranch (H ω) S sJ E g →
            Extra E (mscBoundary E) g (shiftedResolvent (H ω) S sJ E g))} ≤
        ENNReal.ofReal (((n : ℝ) + M) ^ (-D))

end QD.Everylength
