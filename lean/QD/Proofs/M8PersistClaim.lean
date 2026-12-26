module

public import QD.Statements.M8.M8PersistClaim
public import QD.Proofs.M8PersistClaim.Crossing
public import QD.Proofs.M8PersistClaim.Tests
public import QD.Proofs.M8PersistClaim.Positivity
public import QD.Proofs.M8PersistClaim.Reached
public import QD.Proofs.M8PersistClaim.Open

/-!
# `M8PersistClaim` (§13.5)

Hypotheses, in order:
`M8Distances, M8Init, M8Jump, M8Tail, Persist, Stability, M4RankClaim, M8O11Claim, M8BasicClaim, M8LawClaim`.
`M8Tail`, `M4RankClaim` and `M8LawClaim` are not used: the rank factor is the `JumpSystem` condition for the box `Λ`
(`QD.Lib.M8Shared.card_pow_le`), and the law of the data is a hypothesis of the statement itself.

The final theorem `QD.M8PersistClaim.proof` is assembled from named steps:

* `Frame.lean`: `Shape bad`, the statement's quantifier prefix with the failing set given by a sample-path predicate;
  `stmt_of_steps : Shape badReached → Shape badOpen → Stmt` (step 6).
* `Reduce.lean`, `Crossing.lean`: `bad_cases`: a successful initialization that does not reach `s_fin` without a failure
  gives `BadReached` (a stopped reached side) or `BadOpen` (no right neighbourhood of unstopped times).
* `Open.lean` (step 5): `open_step`.
* `Reached.lean`: `reached_step`, the union (`Clauses.lean`) over `badNoSol` (`NoSol.lean`, Proposition 5.1), `badDist`
  (`Dist.lean`, Lemma 13.8), `badWeighted` (`Weighted.lean`, `M8O11Claim`) and `badTests` (steps 1, 3, 4).
* `badTests`: `TestsFinal.tests_main`: Proposition 8.11 at each `z_j`, `j ≤ j_fin` (constants from Lemma 13.4 with
  `θ = 1/16`,
  Lemma 13.7, `M8BasicClaim`; `μ ≤ ε₂₀`, `2μ < δ`), input from `TestsInput` (comparison path on the initialized event),
  hypotheses `isOrbitalSetting_of`, `jumpSystem_of`, `ae_tendsto_preInput`, `persistP2_of`, `persistP3_sample` (TestsSample,
  from the per-correction bounds of `TestsJumpStep`, `TestsCorr`, `TestsP3`) and `tests_start_all` (TestsInit); the cover
  `pbad_of_badTests` (TestsCover: step 4 via `okAt_of_reached` and `le_exitTime`, left sides via `jumpTests_left`).
-/

@[expose] public section

/-- **Claim `M8PersistClaim`** (§13.5): the comparison reaches `s_fin` without a failure, up to `P'`-probability `o(1)`. -/
theorem QD.M8PersistClaim.proof : QD.M8Distances.Stmt → QD.M8Init.Stmt → QD.M8Jump.Stmt → QD.M8Tail.Stmt →
    QD.Persist.Stmt → QD.Stability.Stmt → QD.M4RankClaim.Stmt → QD.M8O11Claim.Stmt → QD.M8BasicClaim.Stmt →
    QD.M8LawClaim.Stmt → QD.M8PersistClaim.Stmt :=
  fun hdist hinit hjump htail hpersist hstab hrank hO11 hbasic hlaw =>
    QD.M8PersistClaim.stmt_of_steps
      (QD.M8PersistClaim.reached_step hdist hinit hjump htail hpersist hstab hrank hO11 hbasic hlaw)
      (QD.M8PersistClaim.open_step hstab)

end
