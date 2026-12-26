module

public import QD.Statements.M8.M8Distances
public import QD.Proofs.M8Distances.Start
public import QD.Proofs.M8Distances.Damping
public import QD.Proofs.M8Distances.Band
public import QD.Proofs.M8Distances.Jump
public import QD.Proofs.M8Distances.LeftLimit
public import QD.Proofs.M8Distances.DistClosed
public import QD.Proofs.M8Distances.LeftGood
public import QD.Proofs.M8Distances.Chain
public import QD.Proofs.M8Distances.Displace
public import QD.Proofs.M8Distances.Localize
public import QD.Proofs.M8Distances.Entries
public import QD.Proofs.M8Distances.DispJump
public import QD.Proofs.M8Distances.DistJump
public import QD.Proofs.M8Distances.DistOpNorm
public import QD.Proofs.M8Distances.CDelta
public import QD.Proofs.M8Distances.RelDeriv
public import QD.Proofs.M8Distances.Mesh
public import QD.Proofs.M8Distances.MeshForm
public import QD.Proofs.M8Distances.LocEntries
public import QD.Proofs.M8Distances.MeshDist
public import QD.Proofs.M8Distances.SegDeriv
public import QD.Proofs.M8Distances.MatDeriv
public import QD.Proofs.M8Distances.CircDeriv
public import QD.Proofs.M8Distances.SegCirc
public import QD.Proofs.M8Distances.CircZero
public import QD.Proofs.M8Distances.SegCircRel
public import QD.Proofs.M8Distances.CircLocApply
public import QD.Proofs.M8Distances.SegBand
public import QD.Proofs.M8Distances.SegGroups
public import QD.Proofs.M8Distances.SegFar
public import QD.Proofs.M8Distances.DistCircJump
public import QD.Proofs.M8Distances.MeshCont
public import QD.Proofs.M8Distances.CBound
public import QD.Proofs.M8Distances.UnionBound
public import QD.Proofs.M8Distances.BlockChain
public import QD.Proofs.M8Distances.PartNorm
public import QD.Proofs.M8Distances.LeftHorizon
public import QD.Proofs.M8Distances.MeshNext
public import QD.Proofs.M8Distances.PartFacts
public import QD.Proofs.M8Distances.PartBound
public import QD.Proofs.M8Distances.CorrCirc
public import QD.Proofs.M8Distances.CorrInputs
public import QD.Proofs.M8Distances.CorrNum
public import QD.Proofs.M8Distances.CorrJump
public import QD.Proofs.M8Distances.CorrBand
public import QD.Proofs.M8Distances.CorrPhi
public import QD.Proofs.M8Distances.CorrOrder
public import QD.Proofs.M8Distances.CorrSol
public import QD.Proofs.M8Distances.CorrCount
public import QD.Proofs.M8Distances.CorrEps
public import QD.Proofs.M8Distances.CorrSmall
public import QD.Proofs.M8Distances.CorrLarge
public import QD.Proofs.M8Distances.CorrDist
public import QD.Proofs.M8Distances.CorrM8
public import QD.Proofs.M8Distances.FirstFail
public import QD.Proofs.M8Distances.RightOpen
public import QD.Proofs.M8Distances.LeftStep
public import QD.Proofs.M8Distances.CorrEnum
public import QD.Proofs.M8Distances.ChainPts
public import QD.Proofs.M8Distances.IntervalLeft
public import QD.Proofs.M8Distances.RightBlock
public import QD.Proofs.M8Distances.ChainNear
public import QD.Proofs.M8Distances.ChainDist
public import QD.Proofs.M8Distances.HatCont
public import QD.Proofs.M8Distances.DispLeft
public import QD.Proofs.M8Distances.EProof
public import QD.Proofs.M8Distances.ESplit
public import QD.Proofs.M8Distances.EBlocks
public import QD.Proofs.M8Distances.DistHolds
public import QD.Proofs.M8Distances.DispStrict


/-!
# Proof of Lemma 13.8

`QD.M8Distances.proof`, at the end of this file, proves `QD.M8Distances.Stmt`. The files of `M8Distances/` contain:

* the bounds at a time-side and the initial data (`Start`);
* the localization of `C°` and the far sums (`Band`, `Localize`, `LocEntries`, `CircLoc`, `SegFar`);
* the corrections: the changes of the blocks, of the distances from the walk and of the displacement errors at a correction
  time (`Jump`, `Displace`, `Seg*`, `Part*`, `Corr*`);
* the bounds on one correction interval, Step 3 of the paper (`CBound`, `Step3*`);
* the chains of distances through the correction times and the mesh horizons, which give the strict bounds at a reached
  right side (`Chain*`, `Mesh*`, `Dist*`, `Disp*`, `EStrict`, `EBlocks`);
* the left limits (`LeftLimit`, `LeftGood`, `LeftStep`), the first failure (`FirstFail`, `RightOpen`) and the assembly
  (`ESample`, `EAssembly`, `EProof`).
-/

public section

namespace QD.M8Distances

/-- **Lemma 13.8** (lemma 13.8 ). -/
theorem proof : QD.M2Entries.Stmt → QD.M8DampingClaim.Stmt → QD.M1Sums.Stmt → QD.M2Continuation.Stmt →
    QD.M2Ito.Stmt → QD.M2Locality.Stmt → QD.M3Moment.Stmt → QD.M8Jump.Stmt → QD.M2Localization.Stmt →
    QD.Continuation.Stmt → QD.Increments.Stmt → QD.Stability.Stmt → QD.M1ContinuationClaim.Stmt → QD.M1FloorClaim.Stmt →
    QD.M3DistanceboundClaim.Stmt → QD.M3LocderivClaim.Stmt → QD.M3RelincrementClaim.Stmt →
    QD.M7aFourierCutoffClaim.Stmt → QD.M8XjumpClaim.Stmt → QD.M8LawClaim.Stmt → QD.AugmentBrownian.Stmt →
    QD.ExitStopping.Stmt → QD.PolyinverseClaim.Stmt → QD.WardPairClaim.Stmt → QD.BrownianRightCont.Stmt →
    QD.FollmerDrift.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt →
    QD.M8Distances.Stmt :=
  fun hEnt hDamp hSums hM2Cont hM2Ito hLocal hMom hJump hLzn hCont hInc hStab hKc hFl hDb hLocd hRel hF hXj hLaw hAug
    hExit hPoly hWard hRC hFoll hIto hItoInt hVille =>
  proof_of_dist_disp (strictDist_holds hEnt hSums hJump hStab hFl hLocd hXj hWard hCont hKc)
    (strictDisp_holds hDamp hJump hStab hF hXj) hEnt hDamp hSums hM2Cont hM2Ito hLocal hMom hJump hLzn
    hCont hInc hStab hKc hFl hDb hLocd hRel hF hXj hLaw hAug hExit hPoly hWard hRC hFoll hIto hItoInt hVille

end QD.M8Distances
