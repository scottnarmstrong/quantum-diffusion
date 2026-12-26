module

public import QD.Statements.M7.Propagation
public import QD.Statements.M2.M2Continuation
public import QD.Proofs.Propagation.Bad
public import QD.Proofs.Propagation.Clauses

/-!
# Proof of proposition 11.1 (Proposition 11.1, The continuation estimate)

Paper proof. The constants are those of `QD.Propagation.Consts`, chosen in the order of
the statement. For fixed data, `QD.Propagation.exists_bad` gives an event of conditional probability at most
`exp(-J^{0.00003})` outside which every path on the initial event is tracked up to `s_fin` (the common stop of Steps 1-3 is
`s_fin`); along a tracked path each clause of `Good` holds (`QD.Propagation.clause_*`).
-/

public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Propagation

theorem proof : QD.M1RealChain.Stmt → QD.M1Exit.Stmt → QD.M1Inverse.Stmt → QD.M1Recover.Stmt → QD.M1Two.Stmt →
    QD.M2Continuation.Stmt → QD.M2Ito.Stmt → QD.M3Moment.Stmt → QD.ContinuationInitial.Stmt → QD.FContinuation.Stmt →
    QD.Continuation.Stmt → QD.Persist.Stmt → QD.Stability.Stmt → QD.M1ContinuationClaim.Stmt → QD.M3MomentconsClaim.Stmt →
    QD.AugmentBrownian.Stmt → QD.ExistDampedMoment.Stmt → QD.ExitStopping.Stmt → QD.WardPairClaim.Stmt →
    QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.Propagation.Stmt := by
  intro h1 h2 h3 h4 h5 hm2c h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 hward h18 h19 h20
  have hy : Hyps := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr Cgrid hCgrid Cemp hCemp
  set B : Base := ⟨cstar, a, b, Cpr, Cgrid, Cemp, hc0, hc1, ha, hab, hb, hCpr, hCgrid, hCemp⟩
  refine ⟨cDist hy B, cDist_pos hy B, qStar0 hy B, fun qStar hq0 hq => ?_⟩
  refine ⟨cd0 hy B qStar, fun Cd hCd0 hCd q₀ hq₀ => ?_⟩
  refine ⟨mu0 hy B qStar Cd, mu0_pos hy B qStar Cd, mu0_le_one hy B qStar Cd, cfam0 hy B qStar Cd,
    fun further hfur ν₀ hν0 hν1 => ?_⟩
  refine ⟨cBig hy B qStar Cd ν₀, cBig_pos hy B qStar Cd ν₀, deltaFn hy B qStar Cd, mOneFn hy B qStar Cd,
    deltaFn_pos hy B qStar Cd, mZero hy B qStar Cd q₀ further ν₀, jZero hy B qStar Cd q₀ further ν₀, ?_⟩
  intro M hM J hJ n hset Λ _ hcube c hc hdeg 𝒢 h𝒢 η U hU hUre μ hμ hμ0 Ω mΩ P ℱ W hW sJ sF hsJ hsF H' hH hrk sa
    hsa1 hsa2
  have hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF := ⟨hset, hcube, hc, hdeg, h𝒢, hU, hUre, hsJ, hsF⟩
  have hM0 : 0 < M := by
    have := one_le_mZero hy B qStar Cd q₀ further ν₀
    exact_mod_cast (show (0 : ℝ) < M by linarith)
  obtain ⟨Bad, hBad, hTr⟩ := exists_bad hy hward hm2c B hq0 hq
    ((max_le le_rfl (persistCfam_le_cd0 hy B qStar)).trans hCd0) hCd hq₀ hfur hν1 hM hJ hst hμ hμ0 hW hH hrk
  intro S 𝒬 R msc mscLow hgt Gof Br Init Good A hA
  refine (measure_mono ?_).trans (hBad A hA)
  rintro ω ⟨hωA, hI, hG⟩
  refine ⟨hωA, by_contra fun hω => hG ?_⟩
  have hT := hTr ω hω hI
  have hC7 : 7 ≤ cBig hy B qStar Cd ν₀ := seven_le_cBig hy B qStar Cd ν₀
  have hεR := εDist_le_contR0 hy B qStar Cd
  have hβ := fun k => cont_small hy B qStar Cd q₀ further ν₀ hJ hst k
  refine ⟨clause_exists hT, clause_pathNorm hT, clause_blocks hy hst hM0 (big_of_jZero hy B qStar Cd q₀ further ν₀ hJ) le_rfl hT,
    fun s hs1 hs2 g₀ gs ga h₀ hs ha => ?_⟩
  refine ⟨clause_dist (H := fun t => H' t ω) (q₀ := q₀) hy hward hst hM0 le_rfl hI le_rfl hT hεR hβ le_rfl s hs1 hs2 gs hs,
    clause_jacobian hy hst hM0 hC7 (εStop_nonneg hy B qStar Cd) (jac_small hy B qStar Cd q₀ further ν₀ hJ) le_rfl hT s hs1 hs2 gs
      hs,
    clause_real (H := fun t => H' t ω) (q₀ := q₀) hy hward hst hM0 le_rfl hI le_rfl hT le_rfl s hs1 hs2 g₀ gs h₀ hs,
    (clause_disp hy hst hM0 le_rfl hT s hs1 hs2 gs hs).1, (clause_disp hy hst hM0 le_rfl hT s hs1 hs2 gs hs).2,
    clause_tests hy hst hM0 le_rfl hT s hs1 hs2 g₀ gs h₀ hs, fun hsa z₁ hz₁ z₂ hz₂ => ?_⟩
  have ho := clause_cont_opp hy hward hst hM0 le_rfl le_rfl hT hεR hβ hsa1 hsa2 le_rfl s hs1 hs2 gs ga hs ha hsa z₁ hz₁ z₂ hz₂
  have hsm := clause_cont_same hy hst hM0 (cont_le_cBig hy B qStar Cd ν₀) hεR hβ le_rfl hT hsa1 s hs2 gs ga hs ha hsa z₁ hz₁ z₂
    hz₂
  exact ⟨ho.1, hsm.1, hsm.2, ho.2⟩

end QD.Propagation
