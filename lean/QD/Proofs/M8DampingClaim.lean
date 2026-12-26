module

public import QD.Statements.M8.M8DampingClaim
public import QD.Statements.M2.M2Interp
public import QD.Statements.M2.M2Localization
public import QD.Statements.M3.Increments
public import QD.Statements.M3.M3Separated
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.Background.SupermartingaleMaximal
public import QD.Proofs.M8DampingClaim.MainUnionProof
public import QD.Proofs.M8DampingClaim.MainStretchBridge

/-!
# Proof of (13.21) (proof of Lemma 13.8, stochastic damped bound)

The bad samples are covered by a union over the correction time `s_a` starting a stretch `[s_a, s_b)`, the parameter
`j ≤ j_fin`, the error `i` and a level `v = k/K` (`MainUnion*`, `MainLevel`, `MainMem`): `of_stretch` reduces the statement to
the one-stretch bound `StretchHyp` with Proposition 5.1. The one-stretch bound (`MainStretchBridge.stretchHyp`) applies
`stretch_core` (`MainStretchCore`): on the stretch the process is stopped at the exit of a closed good set (`Stop*`,
`ExitStopping`, `AugmentBrownian`, `BrownianRightCont`), the Itô setting is built from Lemma 6.1,
`ItoFormula`, `ItoIntegralExists` and `ExistDampedMoment` (`Ito*`), the live hypotheses of Lemma 7.12 and
Lemma 7.13 hold up to the stop (`Live*`, `Far*`, `Bulk`), and the two lemmas give the bound `C n³ e^{-c ℓ_in^{0.001}}`.
The constants are taken on `[min a 0, max b 0]`, which contains `√s_fin E`, and the numeric conditions ((13.20),
(13.19), the threshold, the radius) come from (13.10) and a large `ℓ_in` (`Numeric*`, `MainStretchBridgeNum`).

The inputs Lemma 6.4, Lemma 7.11, Proposition 6.10, Proposition 7.1, Proposition 8.8 and
`SupermartingaleMaximal` are not used.
-/

@[expose] public section

theorem QD.M8DampingClaim.proof : QD.M2Interp.Stmt → QD.M2Ito.Stmt → QD.M3Cutoff.Stmt → QD.M3Moment.Stmt →
    QD.M3Separated.Stmt → QD.M2Localization.Stmt → QD.Increments.Stmt → QD.Orbitalbounds.Stmt → QD.Stability.Stmt →
    QD.AugmentBrownian.Stmt → QD.ExistDampedMoment.Stmt → QD.ExitStopping.Stmt → QD.BrownianRightCont.Stmt →
    QD.ItoFormula.Stmt → QD.ItoIntegralExists.Stmt → QD.SupermartingaleMaximal.Stmt → QD.M8DampingClaim.Stmt := by
  intro _ hIto hcut hmom _ _ _ _ hstab haug hDamped hexit hrc hFormula hEx _
  exact QD.M8DampingClaim.of_stretch hstab
    (QD.M8DampingClaim.stretchHyp hstab hIto hFormula hEx hDamped haug hrc hexit hmom hcut)
