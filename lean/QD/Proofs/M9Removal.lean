module

public import QD.Statements.M1.M1Ward
public import QD.Statements.M1.Stability
public import QD.Statements.M9.M9Corrected
public import QD.Statements.M9.M9Directions
public import QD.Statements.M9.M9Selection
public import QD.Statements.M9.M9ProfilefactorClaim
public import QD.Statements.M9.M9ProfileproductClaim
public import QD.Statements.M9.M9Removal
public import QD.Proofs.M9Removal.Top

/-!
# Lemma 14.17: removing a correction

The statement is deterministic on the events of Lemma 14.9 and Lemma 14.16 (they are hypotheses `DirEv`,
`CorrEv`). The proof keeps `g̃` in the shift, inverts on the support of `V` (Steps 1-2, `QD.Proofs.M9Removal.Step12`), finds
the fixed point of the trace map in a site `ℓ²` ball with the trial series (Step 3, `QD.Proofs.M9Removal.Step3`), and
bounds everything by powers of `W = J^{γ₁/1000}` (`QD.Proofs.M9Removal.Core`, `QD.Proofs.M9Removal.Finish`). The positive
branch is unique by `QD.Lib.PositiveUnique.positiveBranch_unique`.

Inputs used: (14.31) only. The other inputs (`M1Ward`, `M9Corrected`, `M9Directions`, `M9Selection`,
`Stability`, `M9ProfilefactorClaim`) are not needed: the events of the corrected and directions lemmas are hypotheses of
the statement, and uniqueness of the positive branch is a library lemma.
-/

@[expose] public section

theorem QD.M9Removal.proof : QD.M1Ward.Stmt → QD.M9Corrected.Stmt → QD.M9Directions.Stmt →
    QD.M9Selection.Stmt → QD.Stability.Stmt → QD.M9ProfilefactorClaim.Stmt → QD.M9ProfileproductClaim.Stmt →
    QD.M9Removal.Stmt :=
  fun _ _ _ _ _ _ hpp => QD.M9Removal.stmt_of_profileproduct hpp
