module

public import QD.Statements.M8.M8Distances
public import QD.Statements.M8.M8Init
public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8Tail
public import QD.Statements.M4.Persist
public import QD.Statements.M1.Stability
public import QD.Statements.M4.M4RankClaim
public import QD.Statements.M8.M8O11Claim
public import QD.Statements.M8.M8BasicClaim
public import QD.Statements.M8.M8LawClaim
public import QD.Proofs.M8PersistClaim.NoSol
public import QD.Proofs.M8PersistClaim.Weighted
public import QD.Proofs.M8PersistClaim.Dist
public import QD.Proofs.M8PersistClaim.TestsData
public import QD.Proofs.M8PersistClaim.TestsInit
public import QD.Proofs.M8PersistClaim.TestsPath
public import QD.Proofs.M8PersistClaim.TestsFinal

/-!
# Steps 1, 3, 4: the reached sides are unstopped (§13.5)

"Apply Proposition 8.11 at `s_in = s₀+` ... Intersect its conclusions with those of Lemma 13.8 and
Lemma 13.9. Up to a first exit, (8.3) and (8.9) hold. Every quantity in the stopping rule stays strictly below its
threshold, including that in (8.11), and the orbital tests hold with factor `3/4`."

`reached_step` is the union bound `shape_badReached` over four predicates (`Clauses.lean`): `badNoSol` (proved, `NoSol.lean`),
`badDist` (Lemma 13.8; proved, `Dist.lean`), `badTests` (Proposition 8.11, steps 1, 3, 4 of the plan) and `badWeighted` (`M8O11Claim`; proved,
`Weighted.lean`).

`tests_step` is `tests_main` (`TestsFinal.lean`): Proposition 8.11 at each `z_j` (`TestsMain.lean`) and the union over `j`.
-/

@[expose] public section

namespace QD.M8PersistClaim

/-- The strict tests at reached sides: Proposition 8.11 with factor `3/4` (steps 1, 3, 4 of the plan),
then
`jumpTestsStrict_of_factor` with `testU_pos`. -/
theorem tests_step (hinit : QD.M8Init.Stmt) (hjump : QD.M8Jump.Stmt) (_htail : QD.M8Tail.Stmt)
    (hpersist : QD.Persist.Stmt) (hstab : QD.Stability.Stmt) (_hrank : QD.M4RankClaim.Stmt)
    (hbasic : QD.M8BasicClaim.Stmt) (_hlaw : QD.M8LawClaim.Stmt) : Shape badTests :=
  tests_main hinit hjump hpersist hstab hbasic

/-- The reached sides are unstopped outside an event of small `P'`-probability. -/
theorem reached_step (hdist : QD.M8Distances.Stmt) (hinit : QD.M8Init.Stmt) (hjump : QD.M8Jump.Stmt)
    (htail : QD.M8Tail.Stmt) (hpersist : QD.Persist.Stmt) (hstab : QD.Stability.Stmt) (hrank : QD.M4RankClaim.Stmt)
    (hO11 : QD.M8O11Claim.Stmt) (hbasic : QD.M8BasicClaim.Stmt) (hlaw : QD.M8LawClaim.Stmt) :
    Shape badReached :=
  shape_badReached (noSol_step hstab) (dist_step hdist)
    (tests_step hinit hjump htail hpersist hstab hrank hbasic hlaw) (weighted_step hO11 hstab)

end QD.M8PersistClaim
