module

public import QD.Proofs.Rowslattice.Assembly
public import QD.Statements.M13.RowsTest
public import QD.Statements.M7.Columns
public import QD.Statements.M11.PDecay
public import QD.Statements.M7.Longprofile
public import QD.Statements.M7.Propagation
public import QD.Statements.M9.Induction
public import QD.Statements.M10.ManycentersClaim
public import QD.Statements.M13.RowsEventClaim

/-!
# Proposition 18.2 (Rows for two sites)

`QD.Rowslattice.proof`, at the end of this file, applies `QD.Rowslattice.of_conf` (`Rowslattice/Assembly.lean`). It uses the
versions `QD.RowsEventConfClaim.Stmt` and `QD.RowsTestConfClaim.Stmt` of `RowsEventClaim` and Lemma 18.6 with a prescribed
confidence; these replace `RowsEventClaim` and Lemma 18.6. The other hypotheses of `Stmt` enter through Proposition 17.2,
Proposition 16.1 and the continuum claim. The files of `Rowslattice/` contain the reduction to a cube (`Cube*`), the
energy mesh and the events at each mesh energy (`Mesh`, `ConfMesh`), the set of good states and the bound on its complement
(`GoodSet`, `CoreMem`, `CoreBad`), and the assembly (`Assembly`).
-/

@[expose] public section

/-- **Proposition 18.2**, from its 20 hypotheses. -/
theorem QD.Rowslattice.proof : QD.RowsInitial.Stmt → QD.RowsLeading.Stmt → QD.RowsTest.Stmt → QD.PBoundary.Stmt →
    QD.Columns.Stmt → QD.PCut.Stmt → QD.PDecay.Stmt → QD.PHomog.Stmt → QD.PLimit.Stmt → QD.Longprofile.Stmt →
    QD.Propagation.Stmt → QD.PResponse.Stmt → QD.Induction.Stmt → QD.ExistLevel.Stmt → QD.LagEventClaim.Stmt →
    QD.ManycentersClaim.Stmt → QD.RowsContinuumClaim.Stmt → QD.RowsEventClaim.Stmt → QD.RowsEventConfClaim.Stmt →
    QD.RowsTestConfClaim.Stmt → QD.Rowslattice.Stmt :=
  fun hInit hLead _ hBd _ hCut _ hHomog hLim _ _ hResp _ hLev hLag _ hCont _ hEv hTest =>
    QD.Rowslattice.of_conf hEv hTest hInit hLead hBd hCut hHomog hLim hResp hLev hLag hCont

end
