module

public import QD.Statements.M2.M2Entries
public import QD.Statements.M1.M1Sums
public import QD.Statements.M2.M2Cancellation
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Derivatives
public import QD.Statements.M2.M2Ito
public import QD.Statements.M3.M2Locality
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M2.M2Mesh
public import QD.Statements.M6.M6Group
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M1.Stability
public import QD.Statements.M1.M1FloorClaim
public import QD.Statements.M1.M1NormsClaim
public import QD.Statements.M6.M6EntriesClaim
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.M1.WardPairClaim
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.M6Relative.Assemble
public import QD.Proofs.M6Relative.Unit
public import QD.Proofs.M6Relative.Trace
public import QD.Proofs.M6Relative.CentredBand
public import QD.Proofs.M6Relative.CentredMesh
public import QD.Proofs.M6Relative.CentredDiag
public import QD.Proofs.M6Relative.MatrixPart
public import QD.Proofs.M6Relative.CentredPart
public import QD.Proofs.M6Relative.RealPart

/-!
# Proof of Lemma 10.7 

SKELETON: the statement is assembled from six parts (`stmt_of_parts`); the two invertibility parts (`part_unit`,
`part_realUnit`) and the trace part (`part_trace`) are proved; the relative-norm part reduces to the trace part and the `C°`
part (`part_centred_of_circ`, `CentredDiag.lean`), which is `part_circ'` (`CentredPart.lean`). The matrix part is
`part_matrix'` (`MatrixPart.lean`). The real part at `η = 0` remains (see `Plan.lean`). 
-/

public section

namespace QD.M6Relative

/-- The relative-norm part for `C°_τ` (Steps 1–5). -/
theorem part_circ : QD.M2Entries.Stmt → QD.M1Sums.Stmt → QD.M2Cancellation.Stmt → QD.M2Continuation.Stmt →
    QD.M2Derivatives.Stmt → QD.M2Ito.Stmt → QD.M2Locality.Stmt → QD.M2Maximal.Stmt → QD.M2Mesh.Stmt → QD.M6Group.Stmt →
    QD.M6Profiles.Stmt → QD.Stability.Stmt → QD.M1FloorClaim.Stmt → QD.M1NormsClaim.Stmt → QD.M6EntriesClaim.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.M6TraceClaim.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.ExitStopping.Stmt → QD.WardPairClaim.Stmt →
    QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → Part circClause :=
  fun h1 _ h3 h4 h5 h6 h7 _ h9 _ _ _ h13 _ h15 h16 h17 h18 h19 _ h21 h22 h23 h24 =>
    part_circ' h1 h3 h4 h5 h6 h7 h9 h13 h15 h16 h17 h18 h19 h21 h22 h23 h24

/-- The real part at `η = 0` (Steps 1–5 for `𝒞`). -/
theorem part_real : QD.M2Entries.Stmt → QD.M1Sums.Stmt → QD.M2Cancellation.Stmt → QD.M2Continuation.Stmt →
    QD.M2Derivatives.Stmt → QD.M2Ito.Stmt → QD.M2Locality.Stmt → QD.M2Maximal.Stmt → QD.M2Mesh.Stmt → QD.M6Group.Stmt →
    QD.M6Profiles.Stmt → QD.Stability.Stmt → QD.M1FloorClaim.Stmt → QD.M1NormsClaim.Stmt → QD.M6EntriesClaim.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.M6TraceClaim.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.ExitStopping.Stmt → QD.WardPairClaim.Stmt →
    QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → Part realClause :=
  part_real'

end QD.M6Relative

theorem QD.M6Relative.proof : QD.M2Entries.Stmt → QD.M1Sums.Stmt → QD.M2Cancellation.Stmt → QD.M2Continuation.Stmt →
    QD.M2Derivatives.Stmt → QD.M2Ito.Stmt → QD.M2Locality.Stmt → QD.M2Maximal.Stmt → QD.M2Mesh.Stmt → QD.M6Group.Stmt →
    QD.M6Profiles.Stmt → QD.Stability.Stmt → QD.M1FloorClaim.Stmt → QD.M1NormsClaim.Stmt → QD.M6EntriesClaim.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.M6TraceClaim.Stmt → QD.M7aExpConjClaim.Stmt →
    QD.ExitStopping.Stmt → QD.WardPairClaim.Stmt →
    QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.M6Relative.Stmt := by
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  exact QD.M6Relative.stmt_of_parts QD.M6Relative.part_unit (QD.M6Relative.part_trace h18)
    (QD.M6Relative.part_matrix' h4 h15 h16 h17 h18 h22)
    (QD.M6Relative.part_centred_of_circ h13 (QD.M6Relative.part_trace h18)
      (QD.M6Relative.part_circ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24))
    QD.M6Relative.part_realUnit
    (QD.M6Relative.part_real h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24)
