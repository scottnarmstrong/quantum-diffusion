module

public import QD.Proofs.M9Transport.StrictProb

/-!
# Lemma 14.8, Step 1 at a level step: the joint probability

"Apply (G5) at the level of `J_-` to the two data on this larger cube … the joint probability exceeds `1/4` by addition of
the two marginal exceptions." `level_quarter`: `prob_not_strictAt` at both imaginary parts and `quarter_lt_inter`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Transport

/-- **The joint probability at a level step** `J_- = J_i`, `i < j`. -/
theorem level_quarter {I : Set ℝ} {Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ : ℝ} {M : ℕ} {c : Cond} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {j : ℕ}
    (hIH : InductionHypothesis I Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ M c P W j) {i : ℕ} (hi : i < j)
    {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) (h90 : lengthJ M B i ^ (90 : ℝ) ≤ n)
    (hB3 : (n : ℝ) ≤ lengthJ M B i ^ (B ^ 3)) {Es : ℝ} (hEs : Es ∈ intervalJ I M B Cbulk i) {𝒢 : Finpartition Λ}
    (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B i)) Λ 𝒢) {η₁ η₂ : ℝ} (h₁ : (n : ℝ) ^ (-2 : ℝ) ≤ η₁)
    (h₁' : η₁ ≤ lengthJ M B i ^ (-10 : ℝ)) (h₂ : (n : ℝ) ^ (-2 : ℝ) ≤ η₂) (h₂' : η₂ ≤ lengthJ M B i ^ (-10 : ℝ))
    (hJ : 1 ≤ lengthJ M B i) (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀)
    (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ (M : ℝ) ^ (-0.40 : ℝ))
    (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ (M : ℝ) ^ (-0.40 : ℝ)) (hD : (n : ℝ) ^ (-D₀) ≤ 1 / 4) :
    1 / 4 < P {ω | StrictAt (walkMatrix c Λ) Cpr q₀ Cemp ν₀ (lengthJ M B i) ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₁⟩
        (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M B i)).toNNReal ω) ∧
      StrictAt (walkMatrix c Λ) Cpr q₀ Cemp ν₀ (lengthJ M B i) ((M : ℝ) ^ (-0.40 : ℝ)) 𝒢 ⟨Es, η₂⟩
        (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M B i)).toNNReal ω)} :=
  quarter_lt_inter
    (prob_not_strictAt hIH hi hΛ h90 hB3 hEs h𝒢 h₁ h₁' hJ hν hCpr hq₀ hform hsame)
    (prob_not_strictAt hIH hi hΛ h90 hB3 hEs h𝒢 h₂ h₂' hJ hν hCpr hq₀ hform hsame) hD

end QD.M9Transport
