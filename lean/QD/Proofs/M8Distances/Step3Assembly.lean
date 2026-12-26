module

public import QD.Proofs.M8Distances.Step3SampleLe
public import QD.Proofs.M8Distances.Step3LocProof
public import QD.Statements.M8.M8Jump
public import QD.Statements.M8.M8LawClaim
public import QD.Statements.M3.M3LocderivClaim

/-!
# Lemma 13.8, Step 3: the final theorem `cIntervalBound_holds`

The chain, top-down, with the ordered choice of the constants:
* `cIntervalBound_of_perInterval` (`Step3Reduce`): `M₀ = max(L₀, 1)^{1/e}`, `e = 0.9·10⁻⁹` (`ℓ_in ≥ M^e`);
* `perInterval_of_sample` (`Step3PerInterval`): `μ_max = min(μ₁, δ/4, 1/4)`, `q*₀ = ⌈q₀⌉`, the stop `exists_stopSet`;
* `sampleBound_of_loc` (`Step3SampleLe`): `μ₁` from `R₀` and the `ε₂₀` of the tails, the four failure sets of
  `event_le_of_tails`;
* `locCircBound_holds` (`Step3LocProof`): `K = C_vol + 2`, `p = 6C_vol + 2` of `farCoeff_of_stop`, `q₀ = 10⁸(C_vol + q)`,
  the localized `C°` tail.
The inputs `QD.M8Jump.Stmt`, `QD.M3LocderivClaim.Stmt` and `QD.M8LawClaim.Stmt` of the planned signature are not used by
this proof (named with a leading `_`; the type is the planned one).
-/

@[expose] public section

namespace QD.M8Distances

/-- **The per-interval bound of Step 3** (Step 3, proof of Lemma 13.8). See the module docstring. -/
theorem cIntervalBound_holds (hEnt : QD.M2Entries.Stmt) (hSums : QD.M1Sums.Stmt)
    (hM2Cont : QD.M2Continuation.Stmt) (hM2Ito : QD.M2Ito.Stmt) (hLocal : QD.M2Locality.Stmt) (_hJump : QD.M8Jump.Stmt)
    (hCont : QD.Continuation.Stmt) (hInc : QD.Increments.Stmt) (hStab : QD.Stability.Stmt) (hFl : QD.M1FloorClaim.Stmt)
    (_hLocd : QD.M3LocderivClaim.Stmt) (hRel : QD.M3RelincrementClaim.Stmt) (_hLaw : QD.M8LawClaim.Stmt)
    (hAug : QD.AugmentBrownian.Stmt) (hExit : QD.ExitStopping.Stmt) (hWard : QD.WardPairClaim.Stmt)
    (hRC : QD.BrownianRightCont.Stmt) (hIto : QD.ItoFormula.Stmt) (hItoInt : QD.ItoIntegralExists.Stmt)
    (hVille : QD.SupermartingaleMaximal.Stmt) :
    QD.M8Distances.CIntervalBound :=
  cIntervalBound_of_perInterval (perInterval_of_sample hStab hAug hExit hRC
    (sampleBound_of_loc hSums hM2Cont hM2Ito hCont hInc hStab hWard hIto hItoInt
      (locCircBound_holds hEnt hM2Cont hM2Ito hLocal hInc hFl hRel hIto hItoInt hVille)))

end QD.M8Distances
