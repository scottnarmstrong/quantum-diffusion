module

public import QD.Proofs.M8Distances.EAssembly
public import QD.Proofs.M8Distances.EBlocks
public import QD.Proofs.M8Distances.Step3Assembly
public import QD.Statements.M2.M2Entries
public import QD.Statements.M8.M8DampingClaim
public import QD.Statements.M1.M1Sums
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M2Locality
public import QD.Statements.M3.M3Moment
public import QD.Statements.M8.M8Jump
public import QD.Statements.M2.M2Localization
public import QD.Statements.M1.Continuation
public import QD.Statements.M3.Increments
public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1ContinuationClaim
public import QD.Statements.M1.M1FloorClaim
public import QD.Statements.M3.M3DistanceboundClaim
public import QD.Statements.M3.M3LocderivClaim
public import QD.Statements.M3.M3RelincrementClaim
public import QD.Statements.M7.M7aFourierCutoffClaim
public import QD.Statements.M8.M8XjumpClaim
public import QD.Statements.M8.M8LawClaim
public import QD.Statements.Exist.AugmentBrownian
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.M8.PolyinverseClaim
public import QD.Statements.M1.WardPairClaim
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.FollmerDrift
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.SupermartingaleMaximal

/-!
# Lemma 13.8, the assembly: the statement's type with parts C and D as named hypotheses

**`proof_of_CD`**: for `hCI : CIntervalBound` (Step 3, to be supplied by `cIntervalBound_holds`, Step3Final.lean) and
`hSR : StrictRight` (the strict-bounds step), the exact type of `QD.M8Distances.proof`: the statement's 29 inputs in order,
then
`QD.M8Distances.Stmt`. Only Proposition 5.1 is used here (in `distances_of_C`); parts C and D use the others.
-/

@[expose] public section

namespace QD.M8Distances

/-- The statement's type, from Step 3 (`cIntervalBound_holds`), the blocks of the strict-bounds step (`strictBlocks_holds`)
and the remaining two
part-D propositions. -/
theorem proof_of_dist_disp (hDi : StrictDist) (hDp : StrictDisp) :
    QD.M2Entries.Stmt → QD.M8DampingClaim.Stmt → QD.M1Sums.Stmt → QD.M2Continuation.Stmt → QD.M2Ito.Stmt →
    QD.M2Locality.Stmt → QD.M3Moment.Stmt → QD.M8Jump.Stmt → QD.M2Localization.Stmt → QD.Continuation.Stmt →
    QD.Increments.Stmt → QD.Stability.Stmt → QD.M1ContinuationClaim.Stmt → QD.M1FloorClaim.Stmt →
    QD.M3DistanceboundClaim.Stmt → QD.M3LocderivClaim.Stmt → QD.M3RelincrementClaim.Stmt →
    QD.M7aFourierCutoffClaim.Stmt → QD.M8XjumpClaim.Stmt → QD.M8LawClaim.Stmt → QD.AugmentBrownian.Stmt →
    QD.ExitStopping.Stmt → QD.PolyinverseClaim.Stmt → QD.WardPairClaim.Stmt → QD.BrownianRightCont.Stmt →
    QD.FollmerDrift.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt →
    QD.M8Distances.Stmt :=
  fun hEnt _ hSums hM2Cont hM2Ito hLocal _ hJump _ hCont hInc hStab _ hFl _ hLocd hRel _ hXj hLaw hAug hExit _ hWard hRC _
    hIto hItoInt hVille =>
  distances_of_C
    (cIntervalBound_holds hEnt hSums hM2Cont hM2Ito hLocal hJump hCont hInc hStab hFl hLocd hRel hLaw hAug hExit hWard
      hRC hIto hItoInt hVille)
    (strictRight_of_parts (strictBlocks_holds hEnt hSums hJump hStab hFl hLocd hXj hWard) hDi hDp) hStab

end QD.M8Distances
