module

public import QD.Statements.M8.M8Tail
public import QD.Proofs.M8Tail.Steps24
public import QD.Statements.M8.M8DampingClaim
public import QD.Statements.M8.M8DualClaim
public import QD.Statements.M8.M8Distances
public import QD.Statements.M4.Ward
public import QD.Statements.M1.Continuation
public import QD.Statements.M4.M4SeparatedClaim
public import QD.Statements.Exist.ExitStopping

/-!
# Proof of Lemma 13.9

`QD.M8Tail.proof` below is `steps_2_4` (`M8Tail/Steps24.lean`) =
`steps_2_4_of (row_bound …) (det_tail …) (osc_bound …)`. Six of the eighteen hypotheses are unused: (13.21), (13.23),
Lemma 13.8, Lemma 8.12, Proposition 5.9, `M4SeparatedClaim` and `ExitStopping`.

* `row_bound` (`M8Tail/Step1Row.lean`): Step 1, the row bound (13.24) for the data against the continuation.
* `det_tail` (`M8Tail/Step3Det.lean`): Steps 2 and 3, the tail of the deterministic continuation.
* `osc_bound` (`M8Tail/Step4OscFinal.lean`): the oscillation between mesh points.

Tools: `Neumann` ((13.25) and the Ward identity for the continuation), `Positive` (positivity and row sums of the inverse),
`ExpTail` (the scalar exponential martingale inequality), `Gronwall`, `DualIto` and `DualAlg` ((13.23) in integral form),
`PairIto` (Itô's formula for `𝒳`).
-/

@[expose] public section

/-- **Lemma 13.9**. -/
theorem QD.M8Tail.proof : QD.M8DampingClaim.Stmt → QD.M8DualClaim.Stmt → QD.M1Walk.Stmt → QD.M2Ito.Stmt →
    QD.M3Noise.Stmt → QD.M3Residual.Stmt → QD.M3Separated.Stmt → QD.M8Distances.Stmt → QD.Ward.Stmt →
    QD.Continuation.Stmt → QD.M4SeparatedClaim.Stmt → QD.M8XjumpClaim.Stmt → QD.M8DetdampingClaim.Stmt →
    QD.ExitStopping.Stmt → QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt →
    QD.SupermartingaleMaximal.Stmt → QD.M8Tail.Stmt :=
  fun _ _ hW hIto hNoise hRes hS3 _ _ _ _ hXjump hD _ hRC hFormula hExists hVille =>
    QD.M8Tail.steps_2_4 hIto hFormula hExists hRC hVille hNoise hRes hXjump hD hS3 hW
