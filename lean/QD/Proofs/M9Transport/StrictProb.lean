module

public import QD.Defs.M9.Event
public import QD.Proofs.M9Transport.Strict

/-!
# Lemma 14.8, Step 1 at a level: the probability of the strict family

"Apply (G5) at the level of `J_-` to the two data on this larger cube with the energy `E_*`, one grid and the single
parameters at the two imaginary parts." and "the joint probability exceeds `1/4` by addition of the two marginal
exceptions". `prob_not_strictAt` applies the induction hypothesis to the datum `(Λ, E_*, 𝒢, [E_* + iη])` at a level
`i < j`; `quarter_lt_inter` adds the two exceptions.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate ENNReal NNReal

namespace QD.M9Transport

/-- **The strict family from the induction hypothesis** at a level `i < j` (proof of Lemma 14.8), for the single
parameter
`E_* + iη` with `n^{-2} ≤ η ≤ J_i^{-10}` on a cube of side `n ∈ [J_i^{90}, J_i^{B³}]`, the energy `E_* ∈ I_i` and a grid
of level `i`. -/
theorem prob_not_strictAt {I : Set ℝ} {Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ μ : ℝ} {M : ℕ} {c : Cond} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {j : ℕ}
    (hIH : InductionHypothesis I Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ M c P W j) {i : ℕ} (hi : i < j)
    {Λ : Finset (Fin 3 → ℤ)} {n : ℕ} (hΛ : IsCubeOfSide Λ n) (h90 : lengthJ M B i ^ (90 : ℝ) ≤ n)
    (hB3 : (n : ℝ) ≤ lengthJ M B i ^ (B ^ 3)) {Es : ℝ} (hEs : Es ∈ intervalJ I M B Cbulk i) {𝒢 : Finpartition Λ}
    (h𝒢 : IsGridOfLevel (ellOf (lengthJ M B i)) Λ 𝒢) {η : ℝ} (hη₁ : (n : ℝ) ^ (-2 : ℝ) ≤ η)
    (hη₂ : η ≤ lengthJ M B i ^ (-10 : ℝ)) (hJ : 1 ≤ lengthJ M B i) (hν : 0 ≤ ν₀) (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀)
    (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ) (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ) :
    P {ω | ¬ StrictAt (walkMatrix c Λ) Cpr q₀ Cemp ν₀ (lengthJ M B i) μ 𝒢 ⟨Es, η⟩
        (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M B i)).toNNReal ω)} ≤ ENNReal.ofReal ((n : ℝ) ^ (-D₀)) := by
  have hdatum : IsDatumAtLevel I M B Cbulk i Λ n Es 𝒢 [⟨Es, η⟩] := by
    refine ⟨hΛ, ?_, hB3, hEs, h𝒢, by simp, η, hη₁, ?_, ?_⟩
    · unfold Numbers.minSideExp
      exact h90
    · unfold Numbers.paramExp
      exact hη₂
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz
      refine ⟨rfl, ?_⟩
      simp only [sub_self, abs_zero]
      exact (Real.rpow_pos_of_pos (one_pos.trans_le hJ) _).le
  refine (measure_mono fun ω hω => ?_).trans (hIH i hi Λ n Es 𝒢 [⟨Es, η⟩] hdatum)
  intro hgood
  exact hω (strictAt_of_good hgood hJ hν hCpr hq₀ hform hsame)

/-- **Addition of the two marginal exceptions** (proof of Lemma 14.8): if each of two properties fails with (outer)
probability at most
`x ≤ 1/4`, both hold with probability greater than `1/4`. No measurability is needed. -/
theorem quarter_lt_inter {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p q : Ω → Prop}
    {x : ℝ} (hp : P {ω | ¬ p ω} ≤ ENNReal.ofReal x) (hq : P {ω | ¬ q ω} ≤ ENNReal.ofReal x) (hx : x ≤ 1 / 4) :
    1 / 4 < P {ω | p ω ∧ q ω} := by
  have hx' : ENNReal.ofReal x ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ≥0∞) = ENNReal.ofReal (1 / 4) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
    exact ENNReal.ofReal_le_ofReal hx
  have hcover : (Set.univ : Set Ω) ⊆ {ω | p ω ∧ q ω} ∪ ({ω | ¬ p ω} ∪ {ω | ¬ q ω}) := by
    intro ω _
    by_cases h₁ : p ω <;> by_cases h₂ : q ω <;> simp [h₁, h₂]
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | p ω ∧ q ω} + (1 / 4 + 1 / 4) := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | p ω ∧ q ω} ∪ ({ω | ¬ p ω} ∪ {ω | ¬ q ω})) := measure_mono hcover
      _ ≤ P {ω | p ω ∧ q ω} + (P {ω | ¬ p ω} + P {ω | ¬ q ω}) :=
          (measure_union_le _ _).trans (add_le_add le_rfl (measure_union_le _ _))
      _ ≤ P {ω | p ω ∧ q ω} + (1 / 4 + 1 / 4) :=
          add_le_add le_rfl (add_le_add (hp.trans hx') (hq.trans hx'))
  by_contra hlt
  push Not at hlt
  have h2 : P {ω | p ω ∧ q ω} + (1 / 4 + 1 / 4) ≤ 1 / 4 + (1 / 4 + 1 / 4) := add_le_add hlt le_rfl
  have h3 : (1 / 4 + (1 / 4 + 1 / 4) : ℝ≥0∞) < 1 := by
    rw [← ENNReal.toReal_lt_toReal (by simp) (by simp)]
    simp [ENNReal.toReal_add]
    norm_num
  exact absurd (h1.trans h2) (not_le.2 h3)

end QD.M9Transport
