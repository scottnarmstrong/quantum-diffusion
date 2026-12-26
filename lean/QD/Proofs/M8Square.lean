module

public import QD.Proofs.M8Square.Jump
public import QD.Proofs.M8Square.Drift
public import QD.Proofs.M8Square.BoxJump
public import QD.Proofs.M8Square.JumpSq
public import QD.Proofs.M8Square.JumpReached
public import QD.Proofs.M8Square.JumpValue
public import QD.Proofs.M8Square.StretchIto
public import QD.Proofs.M8Square.ZeroMean
public import QD.Proofs.M8Square.GoodUnit
public import QD.Proofs.M8Square.DriftState
public import QD.Proofs.M8Square.SquareQClauses
public import QD.Proofs.M8Square.DriftLive
public import QD.Proofs.M8Square.StretchExp
public import QD.Proofs.M8Square.PhiBox
public import QD.Proofs.M8Square.StretchPatch
public import QD.Proofs.M8Square.GoodBounds
public import QD.Proofs.M8Square.JumpExp
public import QD.Proofs.M8Square.StopFirst
public import QD.Proofs.M8Square.Chain
public import QD.Proofs.M8Square.StretchSide
public import QD.Proofs.M8Square.ClauseStop
public import QD.Proofs.M8Square.ClausePath
public import QD.Proofs.M8Square.ClauseLast
public import QD.Proofs.M8Square.Grid
public import QD.Proofs.M8Square.StretchGood
public import QD.Proofs.M8Square.ChainPrefix
public import QD.Proofs.M8Square.StretchF
public import QD.Proofs.M8Square.Events
public import QD.Proofs.M8Square.PreStar
public import QD.Proofs.M8Square.InitLeft
public import QD.Proofs.M8Square.StretchCase
public import QD.Proofs.M8Square.StretchLive
public import QD.Proofs.M8Square.Majorant
public import QD.Proofs.M8Square.JumpZero
public import QD.Proofs.M8Square.GridEvents
public import QD.Proofs.M8Square.JumpPath
public import QD.Proofs.M8Square.Absorb
public import QD.Proofs.M8Square.StretchBdd
public import QD.Proofs.M8Square.Final
public import QD.Proofs.M8Square.GridSet
public import QD.Proofs.M8Square.GridInt
public import QD.Proofs.M8Square.GridX
public import QD.Proofs.M8Square.GridEv
public import QD.Proofs.M8Square.GridFam
public import QD.Proofs.M8Square.JumpClaim
public import QD.Proofs.M8Square.GridRho
public import QD.Proofs.M8Square.GridLeft
public import QD.Proofs.M8Square.GridBuild
public import QD.Proofs.M8Square.GridSides
public import QD.Proofs.M8Square.PathClaim
public import QD.Proofs.M8Square.NumClaim

/-!
# Lemma 13.10

`QD.M8Square.proof`, at the end of this file, proves `QD.M8Square.Stmt`. The files of `M8Square/` contain the drift bound of
Step 1 at a state of the good set of (13.21) (`Drift*`), the bounds on the jumps at the correction times (`Jump*`), the
stopping times on the stretches between grid times (`Stretch*`, `ClauseStop`, `Grid*`), the pathwise chain bound along the
grid (`Chain*`, `Path*`), the numerical conditions for large `ℓ_in` (`Num*`), and the assembly (`Final`).
-/

public section

/-- **Lemma 13.10**. -/
theorem QD.M8Square.proof : QD.M8DualClaim.Stmt → QD.M1Walk.Stmt → QD.M2Bracket.Stmt → QD.M2Ito.Stmt → QD.M3Drift.Stmt → QD.M3Noise.Stmt → QD.M3Residual.Stmt → QD.M8Jump.Stmt → QD.M8Weight.Stmt → QD.Ward.Stmt → QD.Orbitalbounds.Stmt → QD.Stability.Stmt → QD.M3BoxaltClaim.Stmt → QD.M4DriftClaim.Stmt → QD.M4InputsClaim.Stmt → QD.M8BasicClaim.Stmt → QD.AugmentBrownian.Stmt → QD.ExitStopping.Stmt → QD.SchattenInequalities.Stmt → QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.ItoIsometry.Stmt → QD.M8Square.Stmt := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  have hin : QD.M8Square.Inputs := ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  exact QD.M8Square.proof_of_parts (QD.M8Square.num_claim hin) (QD.M8Square.grid_claim hin)
    QD.M8Square.jump_claim (QD.M8Square.path_claim hin) QD.M8Square.bound_claim
