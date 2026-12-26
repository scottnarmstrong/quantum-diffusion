module

public import QD.Statements.M9.Levelcount
public import QD.Statements.M9.M9Cells
public import QD.Statements.M9.M9Transport
public import QD.Statements.M8.Box
public import QD.Statements.M8.Count
public import QD.Statements.M9.Induction
public import QD.Statements.M9.M9CountstepClaim

/-!
# Proof of Proposition 14.1 (Count at every positive level) 

The paper proves the count at level `j` assuming Theorem 3.3 below `j` (proof of Proposition 14.1), which is the claim
`M9CountstepClaim`, and then closes the printed form with the induction (proof of Theorem 3.3 "For `j ≥ 1` the earlier levels
give
Proposition 14.1"). Here: the structural thresholds are the larger (for `ν₀`, `γ₂` the smaller) of those of the two
statements; `C_G` is the threshold of Theorem 3.3, `D₀` the larger of the two thresholds, `C_𝖺, C_𝖾` those of Theorem 3.3,
and `M₀` the larger of the two. Theorem 3.3 at every level `i < j` is the hypothesis `IH(j)` of `M9CountstepClaim`.
The inputs Lemma 14.5, Lemma 14.8, Proposition 13.2 and Proposition 13.3 are used inside `M9CountstepClaim` and are not used
here.
-/

public section

open MeasureTheory
open scoped ENNReal NNReal

namespace QD.Levelcount

theorem proof : QD.M9Cells.Stmt → QD.M9Transport.Stmt → QD.Box.Stmt → QD.Count.Stmt → QD.Induction.Stmt →
    QD.M9CountstepClaim.Stmt → QD.Levelcount.Stmt := by
  intro _ _ _ _ hInd hStep a b ha hab hb cstar hc hc'
  obtain ⟨Cpr₁, Cbulk₁, hInd⟩ := hInd a b ha hab hb cstar hc hc'
  obtain ⟨Cpr₂, Cbulk₂, hStep⟩ := hStep a b ha hab hb cstar hc hc'
  refine ⟨max Cpr₁ Cpr₂, max Cbulk₁ Cbulk₂, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  obtain ⟨ν₁, γ₁, hν₁, hγ₁, Cemp₁, qStar₁, m₁, hInd⟩ :=
    hInd Cpr Cbulk (le_of_max_le_left hCpr) (le_of_max_le_left hCbulk)
  obtain ⟨ν₂, γ₂, hν₂, hγ₂, Cemp₂, qStar₂, m₂, hStep⟩ :=
    hStep Cpr Cbulk (le_of_max_le_right hCpr) (le_of_max_le_right hCbulk)
  refine ⟨min ν₁ ν₂, min γ₁ γ₂, lt_min hν₁ hν₂, lt_min hγ₁ hγ₂, fun x y z => max (Cemp₁ x y z) (Cemp₂ x y z),
    fun x => max (qStar₁ x) (qStar₂ x), fun x => max (m₁ x) (m₂ x), ?_⟩
  intro p hp hq hm hq₀ hqMid hν hγ Cemp hCemp hqs hqm hm₀
  obtain ⟨CG, hInd⟩ := hInd p hp hq hm hq₀ hqMid (le_trans hν (min_le_left _ _))
    (le_trans hγ (min_le_left _ _)) Cemp (le_of_max_le_left hCemp) (le_of_max_le_left hqs) hqm
    (le_of_max_le_left hm₀)
  obtain ⟨NStar, hStep⟩ := hStep p hp hq hm hq₀ hqMid (le_trans hν (min_le_right _ _))
    (le_trans hγ (min_le_right _ _)) Cemp (le_of_max_le_right hCemp) (le_of_max_le_right hqs) hqm
    (le_of_max_le_right hm₀)
  refine ⟨NStar, fun cp hcp hN => ?_⟩
  obtain ⟨D₁, hInd⟩ := hInd CG le_rfl
  obtain ⟨D₂, hStep⟩ := hStep CG
  obtain ⟨Ca, Ce, M₁, hInd⟩ := hInd (max D₁ D₂) (le_max_left _ _)
  obtain ⟨M₂, hStep⟩ := hStep (max D₁ D₂) (le_max_right _ _) Ca Ce cp hcp hN
  refine ⟨max M₁ M₂, fun M hM j hj c hc₁ hc₂ Ω mΩ P ℱ W hW => ?_⟩
  refine hStep M (le_of_max_le_right hM) j hj c hc₁ hc₂ Ω mΩ P ℱ W hW ?_
  intro i _ Λ n E 𝒢 Z hD
  exact (hInd M (le_of_max_le_left hM) c hc₁ hc₂ Ω mΩ P ℱ W hW i Λ n E 𝒢 Z hD).1

end QD.Levelcount
