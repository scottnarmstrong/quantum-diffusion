module

public import QD.Statements.M7.M7aExpConjClaim
public import QD.Lib.ExpConj

/-!
# Proof of claim `M7aExpConjClaim`: exponential conjugation of a range-one inverse
-/

public section

namespace QD.M7aExpConjClaim

theorem proof : QD.M7aExpConjClaim.Stmt := QD.Lib.ExpConj.proof

end QD.M7aExpConjClaim
