module

public import QD.Proofs.M8Tail.RowFinal
public import QD.Proofs.M8Tail.Step3Det
public import QD.Proofs.M8Tail.Step4Final
public import QD.Proofs.M8Tail.Step4OscFinal

/-!
# Steps 1–4 of Lemma 13.9 assembled

`steps_2_4`: the statement's statement from (13.24) (`row_bound`, Step 1), the tail of the deterministic
continuation
(`det_tail`, Steps 2–3) and the oscillation between mesh points (`osc_bound`, Step 4), by `steps_2_4_of`.
-/

@[expose] public section

namespace QD.M8Tail

/-- **Lemma 13.9 from its inputs.** -/
theorem steps_2_4 (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    (hRC : QD.BrownianRightCont.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hNoise : QD.M3Noise.Stmt)
    (hRes : QD.M3Residual.Stmt) (hXjump : QD.M8XjumpClaim.Stmt) (hD : QD.M8DetdampingClaim.Stmt)
    (hS3 : QD.M3Separated.Stmt) (hW : QD.M1Walk.Stmt) : Stmt :=
  steps_2_4_of (row_bound hIto hFormula hExists hRC hVille hNoise hRes hXjump) (det_tail hD hS3 hW hXjump)
    (osc_bound hIto hFormula hExists hRC hVille hNoise hRes)

end QD.M8Tail
