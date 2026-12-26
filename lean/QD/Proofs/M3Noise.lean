module

public import QD.Proofs.M3Noise.Core
public import QD.Lib.ModDirection

/-!
# Proof of `QD.M3Noise.Stmt` (Lemma 7.7) 

The variance of the directions is bounded by Lemma 6.5 and `M2CovarianceClaim`, the blocks of `Φ(f)` by Lemma 7.6, and
the sums over the sites by the fourth-power hypothesis and Schur's test (`QD.Proofs.M3Noise.Core`).
-/

public section

namespace QD.M3Noise

theorem proof : QD.M2Bracket.Stmt → QD.M2Continuation.Stmt → QD.M3Products.Stmt → QD.M2CovarianceClaim.Stmt →
    QD.M3Noise.Stmt :=
  of_conj fun _ _ S s G V hV => QD.Lib.modDirection_conjTranspose S s G V hV

end QD.M3Noise
