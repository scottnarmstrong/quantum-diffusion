module

public import QD.Statements.M4.Persist
public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M2.M2Schatten
public import QD.Statements.M4.Block
public import QD.Statements.M4.Column
public import QD.Statements.M4.Fourth
public import QD.Statements.M4.Schatten
public import QD.Statements.M1.Stability
public import QD.Statements.M2.M2DampingClaim
public import QD.Statements.M2.M2NetsClaim
public import QD.Statements.M4.M4InputsClaim
public import QD.Statements.M4.M4RatesClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.SchattenInequalities
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Statements.Background.SupermartingaleMaximal
public import QD.Proofs.Persist.Part0
public import QD.Proofs.Persist.Part1
public import QD.Proofs.Persist.Part2
public import QD.Proofs.Persist.Part3

/-!
# Proof of the persistence of the tests (proof of Proposition 8.11)

The statement is assembled by `QD.Persist.stmt_of_parts` from the setting (`QD.Stability`, Lemma 6.1, the Itô formula,
Lemma 6.6, the existence of the Itô integral, the right continuity of Brownian motion and `M4InputsClaim`) and the bounds of
the four parts of the tests: the fourth-power test (`partsBound_zero`, from Lemma 8.17 and `M2NetsClaim`), the column test
(`partsBound_one`, from Lemma 8.19 and `M2NetsClaim`), the block test (`partsBound_two`, from Lemma 8.20 and `M2NetsClaim`) and
the
Schatten test (`partsBound_three`, from Lemma 8.18, Lemma 6.7, the Schatten inequalities and the inputs of the
windows).
-/

public section

namespace QD.Persist

theorem proof : QD.M2Ito.Stmt → QD.M2Maximal.Stmt → QD.M2Schatten.Stmt → QD.Block.Stmt → QD.Column.Stmt →
    QD.Fourth.Stmt → QD.Schatten.Stmt → QD.Stability.Stmt → QD.M2DampingClaim.Stmt → QD.M2NetsClaim.Stmt →
    QD.M4InputsClaim.Stmt → QD.M4RatesClaim.Stmt → QD.ExitStopping.Stmt → QD.SchattenInequalities.Stmt →
    QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt →
    QD.Persist.Stmt := by
  intro hM2 hMax hS2 hblock hcol hfour hsch hstab _ hnets hIn _ _ hSI hBRC hIto hEx _
  refine stmt_of_parts hstab hM2 hIto hMax hEx hBRC hIn fun i => ?_
  fin_cases i
  · exact partsBound_zero hfour hnets
  · exact partsBound_one hcol hnets
  · exact partsBound_two hblock hnets
  · exact partsBound_three hsch hS2 hSI hM2 hIto hMax hEx

end QD.Persist
