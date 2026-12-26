module

public import QD.Proofs.M2GapClaim.Bound

/-!
# Proof of `QD.M2GapClaim.Stmt` (`M2GapClaim`), from `MscEquationClaim`

The argument is in `QD.Proofs.M2GapClaim.Bound`.
-/

public section

namespace QD.M2GapClaim

/-- Proof of the text claim `M2GapClaim`. -/
theorem proof : QD.MscEquationClaim.Stmt → QD.M2GapClaim.Stmt :=
  stmt_of_msc

end QD.M2GapClaim
