module

public import QD.Defs.M6.Initial
public import QD.Defs.M6.Profiles
public import QD.Defs.M3.Band
public import QD.Defs.M2.Directions

/-!
# Claim `M7bEveryJ0Claim` (the initial estimate at `J₀ = exp(M^{0.9})`): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M7bEveryJ0Claim

/-- **Claim `M7bEveryJ0Claim`**, §12.3.

"For each fixed `B` this applies at `J₀ = exp(M^{0.9})` on all sides `J₀^{90} ≤ n ≤ J₀^{B³}`, since
`log(n+1) ≤ B³M^{0.9} + log 2 ≤ M^{0.95}` for large `M`."

Clause map: the conclusion of `QD.Everylength.Stmt` (see its clause map) at the length `J = exp(M^{0.9})`, for every side `n` with
`J^{90} ≤ n ≤ J^{B³}`, for each fixed `B ≥ 1` (quantified before "large `M`", in place of `b`; `J ≥ M^b` holds for large `M` for
every `b`, so `b` is not needed). The hypothesis `log(n+1) ≤ M^{0.95}` of Proposition 12.4 is dropped: it is what the claim
derives.

Uses: Lemma 14.21, Lemma 15.5 (level zero, `J₀ = exp(M^{0.9})`).

Words of the proof: `log(n+1) ≤ B³M^{0.9} + log 2 ≤ M^{0.95}` and `exp(M^{0.9}) ≥ M^b` for large `M`; Proposition 12.4. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 →
  ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ Cemp₀ : ℝ, ∀ Cemp : ℝ, Cemp₀ ≤ Cemp →
  ∃ q₀₀ : ℕ, ∀ q₀ : ℕ, q₀₀ ≤ q₀ →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∀ B : ℝ, 1 ≤ B → ∀ D : ℝ, 0 < D → ∀ Cg : ℝ, 1 ≤ Cg →
  ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M →
  ∀ J : ℝ, J = Real.exp ((M : ℝ) ^ (0.9 : ℝ)) → ∀ n : ℕ, J ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ J ^ (B ^ 3) →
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

end QD.M7bEveryJ0Claim
