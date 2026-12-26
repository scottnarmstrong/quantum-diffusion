module

public import QD.Proofs.M1Sums.Core
public import QD.Statements.M1.ResidualClaim
public import QD.Statements.M1.WardPairClaim

/-!
# Proof of Lemma 5.8

The clause at `τ'` is the statement at another time, so it needs neither `ResidualClaim` nor
`WardPairClaim` here: every datum satisfying (5.19) is covered.
-/

public section

namespace QD.M1Sums

/-- **Lemma 5.8** from `ResidualClaim`, `WalkScalarClaim` and `WardPairClaim`. -/
theorem proof : QD.ResidualClaim.Stmt → QD.WalkScalarClaim.Stmt → QD.WardPairClaim.Stmt → QD.M1Sums.Stmt :=
  fun _ hwalk _ => core hwalk

end QD.M1Sums
