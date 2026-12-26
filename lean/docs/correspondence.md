# Correspondence with the paper

[Lean formalization](../README.md)

Every numbered theorem, proposition, lemma and corollary of the paper, with its statement and its proof in Lean, in the order of the paper. Many assertions made between the numbered results have statements of their own, and they are listed after them.

- **Statement:** a definition `X.Stmt : Prop`. The comment above it compares it with the text of the paper, clause by clause.
- **Proof:** a theorem `X.proof`, whose hypotheses are the statements which it uses. The files in [`QD/Final`](../QD/Final) prove these hypotheses too.
- The [differences](differences.md) between Lean and the paper are on a separate page.

## Section 1 Introduction

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Theorem 1** · Delocalization and quantum diffusion | [`Main`](../QD/Statements/Main.lean#L66) | [`Main`](../QD/Proofs/Main.lean#L101) |
| **Theorem 2** · Random conductances | [`RandomLocal`](../QD/Statements/RandomLocal.lean#L83) | [`RandomLocal`](../QD/Proofs/RandomLocal.lean#L127) |
| **Theorem 3** · Diffusion at one energy | [`RandomLocal`](../QD/Statements/RandomLocal.lean#L83) | [`RandomLocal`](../QD/Proofs/RandomLocal.lean#L127) |
| **Proposition 1.1** · Moments of the resolvent | [`Moments`](../QD/Statements/P1/Moments.lean#L56) | [`Moments`](../QD/Proofs/Moments.lean#L95) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §1 | [`SPsdClaim`](../QD/Statements/P1/SPsdClaim.lean#L42) | [`SPsdClaim`](../QD/Proofs/SPsdClaim.lean#L23) |
| Theorem 1 | [`ExistHamLaw`](../QD/Statements/Exist/ExistHamLaw.lean#L58) | [`ExistHamLaw`](../QD/Proofs/ExistHamLaw.lean#L309) |
| §1.2 | [`ExistNNRange`](../QD/Statements/Exist/ExistNNRange.lean#L24) | [`ExistNNRange`](../QD/Proofs/ExistNNRange.lean#L15) |

## Section 2 The mechanism

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §2.1 | [`MscEquationClaim`](../QD/Statements/P1/MscEquationClaim.lean#L38) | [`MscEquationClaim`](../QD/Proofs/MscEquationClaim.lean#L278) |
| §2.2 | [`ShiftedZeroClaim`](../QD/Statements/M1/ShiftedZeroClaim.lean#L38) | [`ShiftedZeroClaim`](../QD/Proofs/ShiftedZeroClaim.lean#L48) |

## Section 3 The principal statements

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Theorem 3.3** · The induction over lengths | [`Induction`](../QD/Statements/M9/Induction.lean#L77) | [`Induction`](../QD/Proofs/Induction.lean#L76) |
| **Proposition 3.4** · Boundary values | [`Boundaryvalues`](../QD/Statements/P1/Boundaryvalues.lean#L78) | [`Boundaryvalues`](../QD/Proofs/Boundaryvalues.lean#L64) |
| **Proposition 3.5** · Homogenization at one length | [`Onelength`](../QD/Statements/P1/Onelength.lean#L64) | [`Onelength`](../QD/Proofs/Onelength.lean#L74) |
| **Proposition 3.6** · The limit of the coefficients | [`Coefficients`](../QD/Statements/P1/Coefficients.lean#L60) | [`Coefficients`](../QD/Proofs/Coefficients.lean#L51) |
| **Proposition 3.7** · Evolution between two sites | [`Evolution`](../QD/Statements/P1/Evolution.lean#L56) | [`Evolution`](../QD/Proofs/Evolution.lean#L59) |
| **Proposition 3.8** · Filtered local preparations | [`Preparations`](../QD/Statements/P1/Preparations.lean#L52) | [`Preparations`](../QD/Proofs/Preparations.lean#L54) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §3.1 | [`FormsFactsClaim`](../QD/Statements/P1/FormsFactsClaim.lean#L51) | [`FormsFactsClaim`](../QD/Proofs/FormsFactsClaim.lean#L369) |
| §3.5 | [`DMIndepClaim`](../QD/Statements/P1/DMIndepClaim.lean#L42) | [`DMIndepClaim`](../QD/Proofs/DMIndepClaim.lean#L219) |

## Section 4 Proof of the main theorems

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §4 | [`AhomConstantClaim`](../QD/Statements/P1/AhomConstantClaim.lean#L37) | [`AhomConstantClaim`](../QD/Proofs/AhomConstantClaim.lean#L55) |
| §4.1 | [`DMScalarClaim`](../QD/Statements/P1/DMScalarClaim.lean#L42) | [`DMScalarClaim`](../QD/Proofs/DMScalarClaim.lean#L101) |

## Section 5 Walks and the shifted resolvent

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 5.1** · The shifted resolvent | [`Stability`](../QD/Statements/M1/Stability.lean#L57) | [`Stability`](../QD/Proofs/Stability.lean#L251) |
| **Lemma 5.2** | [`M1Ward`](../QD/Statements/M1/M1Ward.lean#L39) | [`M1Ward`](../QD/Proofs/M1Ward.lean#L115) |
| **Lemma 5.3** | [`M1Path`](../QD/Statements/M1/M1Path.lean#L47) | [`M1Path`](../QD/Proofs/M1Path.lean#L158) |
| **Lemma 5.4** | [`M1Inverse`](../QD/Statements/M1/M1Inverse.lean#L42) | [`M1Inverse`](../QD/Proofs/M1Inverse.lean#L265) |
| **Lemma 5.5** | [`M1Walk`](../QD/Statements/M1/M1Walk.lean#L56) | [`M1Walk`](../QD/Proofs/M1Walk.lean#L336) |
| **Lemma 5.6** | [`M1Oscillation`](../QD/Statements/M1/M1Oscillation.lean#L38) | [`M1Oscillation`](../QD/Proofs/M1Oscillation.lean#L700) |
| **Lemma 5.7** | [`M1Majorization`](../QD/Statements/M1/M1Majorization.lean#L44) | [`M1Majorization`](../QD/Proofs/M1Majorization.lean#L357) |
| **Lemma 5.8** | [`M1Sums`](../QD/Statements/M1/M1Sums.lean#L44) | [`M1Sums`](../QD/Proofs/M1Sums.lean#L19) |
| **Proposition 5.9** · Continuation | [`Continuation`](../QD/Statements/M1/Continuation.lean#L70) | [`Continuation`](../QD/Proofs/Continuation.lean#L33) |
| **Lemma 5.10** | [`M1Segment`](../QD/Statements/M1/M1Segment.lean#L44) | [`M1Segment`](../QD/Proofs/M1Segment.lean#L23) |
| **Lemma 5.11** | [`M1Variational`](../QD/Statements/M1/M1Variational.lean#L52) | [`M1Variational`](../QD/Proofs/M1Variational.lean#L182) |
| **Corollary 5.12** | [`M1RealChain`](../QD/Statements/M1/M1RealChain.lean#L44) | [`M1RealChain`](../QD/Proofs/M1RealChain.lean#L43) |
| **Lemma 5.13** | [`M1Recover`](../QD/Statements/M1/M1Recover.lean#L40) | [`M1Recover`](../QD/Proofs/M1Recover.lean#L224) |
| **Lemma 5.14** | [`M1Two`](../QD/Statements/M1/M1Two.lean#L38) | [`M1Two`](../QD/Proofs/M1Two.lean#L152) |
| **Lemma 5.15** | [`M1Grid`](../QD/Statements/M1/M1Grid.lean#L45) | [`M1Grid`](../QD/Proofs/M1Grid.lean#L561) |
| **Lemma 5.16** | [`M1Average`](../QD/Statements/M1/M1Average.lean#L43) | [`M1Average`](../QD/Proofs/M1Average.lean#L216) |
| **Lemma 5.17** | [`M1Exit`](../QD/Statements/M1/M1Exit.lean#L50) | [`M1Exit`](../QD/Proofs/M1Exit.lean#L337) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §5.2 | [`WalkScalarClaim`](../QD/Statements/M1/WalkScalarClaim.lean#L48) | [`WalkScalarClaim`](../QD/Proofs/WalkScalarClaim.lean#L291) |
| §5.2 | [`WalkColumnsClaim`](../QD/Statements/M1/WalkColumnsClaim.lean#L40) | [`WalkColumnsClaim`](../QD/Proofs/WalkColumnsClaim.lean#L38) |
| §5.3 | [`WalkWeightedClaim`](../QD/Statements/M1/WalkWeightedClaim.lean#L33) | [`WalkWeightedClaim`](../QD/Proofs/WalkWeightedClaim.lean#L23) |
| §5.4 | [`WardPairClaim`](../QD/Statements/M1/WardPairClaim.lean#L43) | [`WardPairClaim`](../QD/Proofs/WardPairClaim.lean#L60) |
| §5.4 | [`M1ContinuationClaim`](../QD/Statements/M1/M1ContinuationClaim.lean#L38) | [`M1ContinuationClaim`](../QD/Proofs/M1ContinuationClaim.lean#L69) |
| §5.4 | [`ResidualClaim`](../QD/Statements/M1/ResidualClaim.lean#L38) | [`ResidualClaim`](../QD/Proofs/ResidualClaim.lean#L78) |
| §5.5 | [`EnergyFormClaim`](../QD/Statements/M1/EnergyFormClaim.lean#L45) | [`EnergyFormClaim`](../QD/Proofs/EnergyFormClaim.lean#L65) |
| §5.5 | [`M1FloorClaim`](../QD/Statements/M1/M1FloorClaim.lean#L40) | [`M1FloorClaim`](../QD/Proofs/M1FloorClaim.lean#L39) |
| §5.5 | [`M1NormsClaim`](../QD/Statements/M1/M1NormsClaim.lean#L40) | [`M1NormsClaim`](../QD/Proofs/M1NormsClaim.lean#L210) |
| §5.6 | [`M1TransfersumsClaim`](../QD/Statements/M1/M1TransfersumsClaim.lean#L42) | [`M1TransfersumsClaim`](../QD/Proofs/M1TransfersumsClaim.lean#L28) |
| §5.8 | [`FormsCompareClaim`](../QD/Statements/M1/FormsCompareClaim.lean#L41) | [`FormsCompareClaim`](../QD/Proofs/FormsCompareClaim.lean#L407) |
| §5.8 | [`TransferExistsClaim`](../QD/Statements/M1/TransferExistsClaim.lean#L42) | [`TransferExistsClaim`](../QD/Proofs/TransferExistsClaim.lean#L100) |
| §5.9 | [`MixedReferenceClaim`](../QD/Statements/M1/MixedReferenceClaim.lean#L35) | [`MixedReferenceClaim`](../QD/Proofs/MixedReferenceClaim.lean#L226) |

## Section 6 Stochastic calculus and localization

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Lemma 6.1** · Differential of the shifted resolvent | [`M2Ito`](../QD/Statements/M2/M2Ito.lean#L74) | [`M2Ito`](../QD/Proofs/M2Ito.lean#L303) |
| **Lemma 6.2** · Differential of the continuation | [`M2Continuation`](../QD/Statements/M2/M2Continuation.lean#L60) | [`M2Continuation`](../QD/Proofs/M2Continuation.lean#L57) |
| **Lemma 6.3** · Cancellation at each root | [`M2Cancellation`](../QD/Statements/M2/M2Cancellation.lean#L67) | [`M2Cancellation`](../QD/Proofs/M2Cancellation.lean#L42) |
| **Lemma 6.4** · Interpolation of displacements | [`M2Interp`](../QD/Statements/M2/M2Interp.lean#L62) | [`M2Interp`](../QD/Proofs/M2Interp.lean#L512) |
| **Lemma 6.5** · Brackets | [`M2Bracket`](../QD/Statements/M2/M2Bracket.lean#L55) | [`M2Bracket`](../QD/Proofs/M2Bracket.lean#L737) |
| **Lemma 6.6** · Maximal inequality | [`M2Maximal`](../QD/Statements/M2/M2Maximal.lean#L51) | [`M2Maximal`](../QD/Proofs/M2Maximal.lean#L192) |
| **Lemma 6.7** · Itô inequality for the Schatten norm | [`M2Schatten`](../QD/Statements/M2/M2Schatten.lean#L59) | [`M2Schatten`](../QD/Proofs/M2Schatten.lean#L874) |
| **Lemma 6.8** · Localization in the relative norm | [`M2Boxes`](../QD/Statements/M2/M2Boxes.lean#L46) | [`M2Boxes`](../QD/Proofs/M2Boxes.lean#L326) |
| **Proposition 6.10** · Localization | [`M2Localization`](../QD/Statements/M2/M2Localization.lean#L46) | [`M2Localization`](../QD/Proofs/M2Localization.lean#L65) |
| **Corollary 6.11** · Localization with small entries | [`M2Entries`](../QD/Statements/M2/M2Entries.lean#L39) | [`M2Entries`](../QD/Proofs/M2Entries.lean#L101) |
| **Lemma 6.12** · Matrices of finite range | [`M2Range`](../QD/Statements/M2/M2Range.lean#L41) | [`M2Range`](../QD/Proofs/M2Range.lean#L97) |
| **Lemma 6.13** · Expansion about cell means | [`M2Cells`](../QD/Statements/M2/M2Cells.lean#L36) | [`M2Cells`](../QD/Proofs/M2Cells.lean#L64) |
| **Lemma 6.14** · Two estimates for inverses | [`M2Inverses`](../QD/Statements/M2/M2Inverses.lean#L43) | [`M2Inverses`](../QD/Proofs/M2Inverses.lean#L131) |
| **Lemma 6.15** · Choice of the horizon | [`M2Mesh`](../QD/Statements/M2/M2Mesh.lean#L44) | [`M2Mesh`](../QD/Proofs/M2Mesh.lean#L44) |
| **Lemma 6.16** · Derivatives in the horizon | [`M2Derivatives`](../QD/Statements/M2/M2Derivatives.lean#L53) | [`M2Derivatives`](../QD/Proofs/M2Derivatives.lean#L307) |
| **Lemma 6.17** · Agreement in the interior | [`M2Agreement`](../QD/Statements/M2/M2Agreement.lean#L54) | [`M2Agreement`](../QD/Proofs/M2Agreement.lean#L88) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §6 | [`M2InverseClaim`](../QD/Statements/M2/M2InverseClaim.lean#L46) | [`M2InverseClaim`](../QD/Proofs/M2InverseClaim.lean#L26) |
| §6.1 | [`M2HermitianLawClaim`](../QD/Statements/M2/M2HermitianLawClaim.lean#L47) | [`M2HermitianLawClaim`](../QD/Proofs/M2HermitianLawClaim.lean#L94) |
| §6.1 | [`M2CovarianceClaim`](../QD/Statements/M2/M2CovarianceClaim.lean#L38) | [`M2CovarianceClaim`](../QD/Proofs/M2CovarianceClaim.lean#L97) |
| §6.2 | [`M2UncenteredClaim`](../QD/Statements/M2/M2UncenteredClaim.lean#L55) | [`M2UncenteredClaim`](../QD/Proofs/M2UncenteredClaim.lean#L47) |
| §6.3 | [`M2SplitClaim`](../QD/Statements/M2/M2SplitClaim.lean#L41) | [`M2SplitClaim`](../QD/Proofs/M2SplitClaim.lean#L169) |
| §6.4 | [`M2VarianceClaim`](../QD/Statements/M2/M2VarianceClaim.lean#L44) | [`M2VarianceClaim`](../QD/Proofs/M2VarianceClaim.lean#L135) |
| §6.4 | [`M2GapClaim`](../QD/Statements/M2/M2GapClaim.lean#L44) | [`M2GapClaim`](../QD/Proofs/M2GapClaim.lean#L16) |
| §6.5 | [`M2DilationClaim`](../QD/Statements/M2/M2DilationClaim.lean#L35) | [`M2DilationClaim`](../QD/Proofs/M2DilationClaim.lean#L144) |
| §6.5 | [`M2EntriesClaim`](../QD/Statements/M2/M2EntriesClaim.lean#L41) | [`M2EntriesClaim`](../QD/Proofs/M2EntriesClaim.lean#L58) |
| §6.5 | [`M2DampingClaim`](../QD/Statements/M2/M2DampingClaim.lean#L42) | [`M2DampingClaim`](../QD/Proofs/M2DampingClaim.lean#L105) |
| §6.5 | [`M2NetsClaim`](../QD/Statements/M2/M2NetsClaim.lean#L47) | [`M2NetsClaim`](../QD/Proofs/M2NetsClaim.lean#L209) |
| §6.6 | [`M2FloorClaim`](../QD/Statements/M2/M2FloorClaim.lean#L35) | [`M2FloorClaim`](../QD/Proofs/M2FloorClaim.lean#L22) |
| §6.6 | [`M2AnchorFactsClaim`](../QD/Statements/M2/M2AnchorFactsClaim.lean#L38) | [`M2AnchorFactsClaim`](../QD/Proofs/M2AnchorFactsClaim.lean#L87) |

## Section 7 Coefficients from fourth powers

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 7.1** · Increments from fourth powers | [`Increments`](../QD/Statements/M3/Increments.lean#L71) | [`Increments`](../QD/Proofs/Increments.lean#L57) |
| **Lemma 7.2** | [`M3Ward`](../QD/Statements/M3/M3Ward.lean#L59) | [`M3Ward`](../QD/Proofs/M3Ward.lean#L297) |
| **Lemma 7.3** · Trace and block fluctuations | [`M3Trace`](../QD/Statements/M3/M3Trace.lean#L47) | [`M3Trace`](../QD/Proofs/M3Trace.lean#L333) |
| **Lemma 7.5** · Drift of the shifted resolvent | [`M3Drift`](../QD/Statements/M3/M3Drift.lean#L53) | [`M3Drift`](../QD/Proofs/M3Drift.lean#L52) |
| **Lemma 7.6** | [`M3Products`](../QD/Statements/M3/M3Products.lean#L53) | [`M3Products`](../QD/Proofs/M3Products.lean#L476) |
| **Lemma 7.7** · Noise of the two-resolvent matrix | [`M3Noise`](../QD/Statements/M3/M3Noise.lean#L47) | [`M3Noise`](../QD/Proofs/M3Noise.lean#L17) |
| **Lemma 7.8** · Residual drift | [`M3Residual`](../QD/Statements/M3/M3Residual.lean#L48) | [`M3Residual`](../QD/Proofs/M3Residual.lean#L30) |
| **Lemma 7.9** | [`M3Boxdrift`](../QD/Statements/M3/M3Boxdrift.lean#L67) | [`M3Boxdrift`](../QD/Proofs/M3Boxdrift.lean#L29) |
| **Lemma 7.10** · Localization at one root | [`M2Locality`](../QD/Statements/M3/M2Locality.lean#L65) | [`M2Locality`](../QD/Proofs/M2Locality.lean#L30) |
| **Lemma 7.11** · Separated boxes | [`M3Separated`](../QD/Statements/M3/M3Separated.lean#L47) | [`M3Separated`](../QD/Proofs/M3Separated.lean#L137) |
| **Lemma 7.12** · Moment of order two hundred | [`M3Moment`](../QD/Statements/M3/M3Moment.lean#L63) | [`M3Moment`](../QD/Proofs/M3Moment.lean#L39) |
| **Lemma 7.13** | [`M3Cutoff`](../QD/Statements/M3/M3Cutoff.lean#L57) | [`M3Cutoff`](../QD/Proofs/M3Cutoff.lean#L50) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §7.1 | [`M3DistanceboundClaim`](../QD/Statements/M3/M3DistanceboundClaim.lean#L32) | [`M3DistanceboundClaim`](../QD/Proofs/M3DistanceboundClaim.lean#L41) |
| §7.1 | [`M3RelincrementClaim`](../QD/Statements/M3/M3RelincrementClaim.lean#L36) | [`M3RelincrementClaim`](../QD/Proofs/M3RelincrementClaim.lean#L296) |
| §7.2 | [`M3HdruleClaim`](../QD/Statements/M3/M3HdruleClaim.lean#L30) | [`M3HdruleClaim`](../QD/Proofs/M3HdruleClaim.lean#L16) |
| §7.3 | [`ExistResidualDrift`](../QD/Statements/Exist/ExistResidualDrift.lean#L44) | [`ExistResidualDrift`](../QD/Proofs/ExistResidualDrift.lean#L23) |
| §7.3 | [`M3NoisealtClaim`](../QD/Statements/M3/M3NoisealtClaim.lean#L36) | [`M3NoisealtClaim`](../QD/Proofs/M3NoisealtClaim.lean#L44) |
| §7.3 | [`M3BoxaltClaim`](../QD/Statements/M3/M3BoxaltClaim.lean#L48) | [`M3BoxaltClaim`](../QD/Proofs/M3BoxaltClaim.lean#L38) |
| §7.5 | [`M3LocderivClaim`](../QD/Statements/M3/M3LocderivClaim.lean#L37) | [`M3LocderivClaim`](../QD/Proofs/M3LocderivClaim.lean#L102) |
| §7.6 | [`ExistDampedMoment`](../QD/Statements/Exist/ExistDampedMoment.lean#L47) | [`ExistDampedMoment`](../QD/Proofs/ExistDampedMoment.lean#L83) |
| §7.6 | [`M3MomentconsClaim`](../QD/Statements/M3/M3MomentconsClaim.lean#L42) | [`M3MomentconsClaim`](../QD/Proofs/M3MomentconsClaim.lean#L44) |

## Section 8 Orbital tests

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 8.8** · Bounds from the orbital tests | [`Orbitalbounds`](../QD/Statements/M4/Orbitalbounds.lean#L58) | [`Orbitalbounds`](../QD/Proofs/Orbitalbounds.lean#L190) |
| **Proposition 8.11** · The orbital tests persist | [`Persist`](../QD/Statements/M4/Persist.lean#L63) | [`Persist`](../QD/Proofs/Persist.lean#L43) |
| **Lemma 8.12** · Ward bounds at order zero | [`Ward`](../QD/Statements/M4/Ward.lean#L61) | [`Ward`](../QD/Proofs/Ward.lean#L530) |
| **Lemma 8.13** · Displaced columns | [`M4Columns`](../QD/Statements/M4/M4Columns.lean#L54) | [`M4Columns`](../QD/Proofs/M4Columns.lean#L74) |
| **Lemma 8.14** · Weighted displaced columns | [`Weighted`](../QD/Statements/M4/Weighted.lean#L50) | [`Weighted`](../QD/Proofs/Weighted.lean#L160) |
| **Lemma 8.15** · Weighted displaced matrices | [`Operator`](../QD/Statements/M4/Operator.lean#L57) | [`Operator`](../QD/Proofs/Operator.lean#L495) |
| **Lemma 8.16** · Coefficients of the product rule | [`M4Coefficients`](../QD/Statements/M4/M4Coefficients.lean#L41) | [`M4Coefficients`](../QD/Proofs/M4Coefficients.lean#L313) |
| **Lemma 8.17** · Fourth-power test | [`Fourth`](../QD/Statements/M4/Fourth.lean#L75) | [`Fourth`](../QD/Proofs/Fourth.lean#L43) |
| **Lemma 8.18** · Schatten test | [`Schatten`](../QD/Statements/M4/Schatten.lean#L81) | [`Schatten`](../QD/Proofs/Schatten.lean#L41) |
| **Lemma 8.19** · Column test | [`Column`](../QD/Statements/M4/Column.lean#L76) | [`Column`](../QD/Proofs/Column.lean#L61) |
| **Lemma 8.20** · Block test | [`Block`](../QD/Statements/M4/Block.lean#L75) | [`Block`](../QD/Proofs/Block.lean#L65) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §8.1 | [`M4FamiliesClaim`](../QD/Statements/M4/M4FamiliesClaim.lean#L30) | [`M4FamiliesClaim`](../QD/Proofs/M4FamiliesClaim.lean#L29) |
| §8.1 | [`M4BasicconsClaim`](../QD/Statements/M4/M4BasicconsClaim.lean#L30) | [`M4BasicconsClaim`](../QD/Proofs/M4BasicconsClaim.lean#L39) |
| §8.1 | [`M4RankClaim`](../QD/Statements/M4/M4RankClaim.lean#L29) | [`M4RankClaim`](../QD/Proofs/M4RankClaim.lean#L46) |
| Definition 8.10 | [`ExitStopping`](../QD/Statements/Exist/ExitStopping.lean#L61) | [`ExitStopping`](../QD/Proofs/ExitStopping.lean#L243) |
| §8.3 | [`M4InputsClaim`](../QD/Statements/M4/M4InputsClaim.lean#L38) | [`M4InputsClaim`](../QD/Proofs/M4InputsClaim.lean#L184) |
| §8.3 | [`M4DriftClaim`](../QD/Statements/M4/M4DriftClaim.lean#L41) | [`M4DriftClaim`](../QD/Proofs/M4DriftClaim.lean#L18) |
| §8.3 | [`M4SeparatedClaim`](../QD/Statements/M4/M4SeparatedClaim.lean#L32) | [`M4SeparatedClaim`](../QD/Proofs/M4SeparatedClaim.lean#L47) |
| §8.4 | [`M4FourthparamClaim`](../QD/Statements/M4/M4FourthparamClaim.lean#L29) | [`M4FourthparamClaim`](../QD/Proofs/M4FourthparamClaim.lean#L144) |
| §8.5 | [`M4RatesClaim`](../QD/Statements/M4/M4RatesClaim.lean#L35) | [`M4RatesClaim`](../QD/Proofs/M4RatesClaim.lean#L89) |
| §8.5 | [`M4WjClaim`](../QD/Statements/M4/M4WjClaim.lean#L31) | [`M4WjClaim`](../QD/Proofs/M4WjClaim.lean#L22) |
| §8.5 | [`M4PsiClaim`](../QD/Statements/M4/M4PsiClaim.lean#L33) | [`M4PsiClaim`](../QD/Proofs/M4PsiClaim.lean#L107) |

## Section 9 Gaussian minors

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 9.1** · Gaussian minors | [`M5Minors`](../QD/Statements/M5/M5Minors.lean#L48) | [`M5Minors`](../QD/Proofs/M5Minors.lean#L115) |
| **Proposition 9.2** · From a count to all directions | [`M5Directions`](../QD/Statements/M5/M5Directions.lean#L44) | [`M5Directions`](../QD/Proofs/M5Directions.lean#L78) |
| **Proposition 9.3** · Products of imaginary parts | [`Products`](../QD/Statements/M5/Products.lean#L39) | [`Products`](../QD/Proofs/Products.lean#L197) |
| **Proposition 9.4** · Vertex-disjoint paths | [`Paths`](../QD/Statements/M5/Paths.lean#L37) | [`Paths`](../QD/Proofs/Paths.lean#L20) |
| **Proposition 9.5** · Fresh diagonal noise | [`Multiaffine`](../QD/Statements/M5/Multiaffine.lean#L48) | [`Multiaffine`](../QD/Proofs/Multiaffine.lean#L562) |
| **Lemma 9.6** | [`M5Groups`](../QD/Statements/M5/M5Groups.lean#L38) | [`M5Groups`](../QD/Proofs/M5Groups.lean#L26) |
| **Lemma 9.7** · Linear combinations of minors | [`M5Polynomial`](../QD/Statements/M5/M5Polynomial.lean#L50) | [`M5Polynomial`](../QD/Proofs/M5Polynomial.lean#L95) |
| **Lemma 9.8** · An imaginary shift on one site | [`M5Block`](../QD/Statements/M5/M5Block.lean#L39) | [`M5Block`](../QD/Proofs/M5Block.lean#L18) |
| **Proposition 9.9** · Minors on a prescribed set | [`M5Prescribed`](../QD/Statements/M5/M5Prescribed.lean#L56) | [`M5Prescribed`](../QD/Proofs/M5Prescribed.lean#L93) |
| **Lemma 9.10** | [`M5Triples`](../QD/Statements/M5/M5Triples.lean#L41) | [`M5Triples`](../QD/Proofs/M5Triples.lean#L474) |
| **Lemma 9.11** · Deletion of orbitals | [`M5Deletion`](../QD/Statements/M5/M5Deletion.lean#L36) | [`M5Deletion`](../QD/Proofs/M5Deletion.lean#L118) |
| **Lemma 9.12** · Positive clipping | [`M5Clipping`](../QD/Statements/M5/M5Clipping.lean#L36) | [`M5Clipping`](../QD/Proofs/M5Clipping.lean#L226) |
| **Lemma 9.13** · Local pairs | [`GPairs`](../QD/Statements/M5/GPairs.lean#L57) | [`GPairs`](../QD/Proofs/GPairs.lean#L381) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §9.2 | [`M5ImaginaryClaim`](../QD/Statements/M5/M5ImaginaryClaim.lean#L47) | [`M5ImaginaryClaim`](../QD/Proofs/M5ImaginaryClaim.lean#L165) |
| §9.2 | [`M5PositiveClaim`](../QD/Statements/M5/M5PositiveClaim.lean#L36) | [`M5PositiveClaim`](../QD/Proofs/M5PositiveClaim.lean#L26) |
| §9.3 | [`M5FreshClaim`](../QD/Statements/M5/M5FreshClaim.lean#L45) | [`M5FreshClaim`](../QD/Proofs/M5FreshClaim.lean#L68) |
| §9.5 | [`M5SumClaim`](../QD/Statements/M5/M5SumClaim.lean#L34) | [`M5SumClaim`](../QD/Proofs/M5SumClaim.lean#L98) |
| §9.5 | [`M5GaussianClaim`](../QD/Statements/M5/M5GaussianClaim.lean#L38) | [`M5GaussianClaim`](../QD/Proofs/M5GaussianClaim.lean#L272) |
| §9.6 | [`M5MatchingClaim`](../QD/Statements/M5/M5MatchingClaim.lean#L36) | [`M5MatchingClaim`](../QD/Proofs/M5MatchingClaim.lean#L108) |
| §9.6 | [`M5ChoicesClaim`](../QD/Statements/M5/M5ChoicesClaim.lean#L45) | [`M5ChoicesClaim`](../QD/Proofs/M5ChoicesClaim.lean#L410) |
| §9.7 | [`M5BallClaim`](../QD/Statements/M5/M5BallClaim.lean#L36) | [`M5BallClaim`](../QD/Proofs/M5BallClaim.lean#L192) |

## Section 10 Short lengths

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 10.1** · The short lengths | [`Short`](../QD/Statements/M6/Short.lean#L59) | [`Short`](../QD/Proofs/Short.lean#L88) |
| **Proposition 10.3** · Initial estimate at the length M^b | [`Initial`](../QD/Statements/M6/Initial.lean#L67) | [`Initial`](../QD/Proofs/Initial.lean#L65) |
| **Lemma 10.4** | [`M6Profiles`](../QD/Statements/M6/M6Profiles.lean#L43) | [`M6Profiles`](../QD/Proofs/M6Profiles.lean#L422) |
| **Lemma 10.5** | [`M6Group`](../QD/Statements/M6/M6Group.lean#L53) | [`M6Group`](../QD/Proofs/M6Group.lean#L28) |
| **Lemma 10.6** | [`M6Repeated`](../QD/Statements/M6/M6Repeated.lean#L52) | [`M6Repeated`](../QD/Proofs/M6Repeated.lean#L36) |
| **Lemma 10.7** | [`M6Relative`](../QD/Statements/M6/M6Relative.lean#L66) | [`M6Relative`](../QD/Proofs/M6Relative.lean#L71) |
| **Lemma 10.8** | [`M6Bracket`](../QD/Statements/M6/M6Bracket.lean#L59) | [`M6Bracket`](../QD/Proofs/M6Bracket.lean#L261) |
| **Lemma 10.9** | [`M6Moment`](../QD/Statements/M6/M6Moment.lean#L49) | [`M6Moment`](../QD/Proofs/M6Moment.lean#L43) |
| **Lemma 10.10** | [`M6Pole`](../QD/Statements/M6/M6Pole.lean#L49) | [`M6Pole`](../QD/Proofs/M6Pole.lean#L66) |
| **Lemma 10.11** | [`M6Rows`](../QD/Statements/M6/M6Rows.lean#L51) | [`M6Rows`](../QD/Proofs/M6Rows.lean#L54) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §10.1 | [`M6RefboundClaim`](../QD/Statements/M6/M6RefboundClaim.lean#L37) | [`M6RefboundClaim`](../QD/Proofs/M6RefboundClaim.lean#L105) |
| §10.2 | [`M6MonotoneClaim`](../QD/Statements/M6/M6MonotoneClaim.lean#L37) | [`M6MonotoneClaim`](../QD/Proofs/M6MonotoneClaim.lean#L142) |
| Proof of Lemma 10.4 | [`M6FfChClaim`](../QD/Statements/M6/M6FfChClaim.lean#L32) | [`M6FfChClaim`](../QD/Proofs/M6FfChClaim.lean#L153) |
| §10.2 | [`M6PoleLevelClaim`](../QD/Statements/M6/M6PoleLevelClaim.lean#L47) | [`M6PoleLevelClaim`](../QD/Proofs/M6PoleLevelClaim.lean#L423) |
| §10.2 | [`M6ToStopClaim`](../QD/Statements/M6/M6ToStopClaim.lean#L64) | [`M6ToStopClaim`](../QD/Proofs/M6ToStopClaim.lean#L391) |
| §10.3 | [`M6EntriesClaim`](../QD/Statements/M6/M6EntriesClaim.lean#L56) | [`M6EntriesClaim`](../QD/Proofs/M6EntriesClaim.lean#L24) |
| §10.4 | [`M6MaximumClaim`](../QD/Statements/M6/M6MaximumClaim.lean#L46) | [`M6MaximumClaim`](../QD/Proofs/M6MaximumClaim.lean#L20) |
| §10.4 | [`M6TraceClaim`](../QD/Statements/M6/M6TraceClaim.lean#L54) | [`M6TraceClaim`](../QD/Proofs/M6TraceClaim.lean#L59) |
| §10.4 | [`M6DistanceClaim`](../QD/Statements/M6/M6DistanceClaim.lean#L58) | [`M6DistanceClaim`](../QD/Proofs/M6DistanceClaim.lean#L27) |
| §10.5 | [`M6NearClaim`](../QD/Statements/M6/M6NearClaim.lean#L38) | [`M6NearClaim`](../QD/Proofs/M6NearClaim.lean#L66) |

## Section 11 The continuation estimate

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 11.1** · The continuation estimate | [`Propagation`](../QD/Statements/M7/Propagation.lean#L92) | [`Propagation`](../QD/Proofs/Propagation.lean#L24) |
| **Lemma 11.2** · Initial values of the orbital tests | [`ContinuationInitial`](../QD/Statements/M7/ContinuationInitial.lean#L53) | [`ContinuationInitial`](../QD/Proofs/ContinuationInitial.lean#L414) |
| **Lemma 11.3** · Localization on a doubling interval | [`ContinuationLocal`](../QD/Statements/M7/ContinuationLocal.lean#L72) | [`ContinuationLocal`](../QD/Proofs/ContinuationLocal.lean#L29) |
| **Lemma 11.4** · Coefficients for a conjugate pair | [`ContinuationCoefficients`](../QD/Statements/M7/ContinuationCoefficients.lean#L49) | [`ContinuationCoefficients`](../QD/Proofs/ContinuationCoefficients.lean#L331) |
| **Proposition 11.5** · One doubling along the continuation | [`FContinuation`](../QD/Statements/M7/FContinuation.lean#L67) | [`FContinuation`](../QD/Proofs/FContinuation.lean#L47) |
| **Proposition 11.6** · Blocks and profiles at long lengths | [`Longprofile`](../QD/Statements/M7/Longprofile.lean#L49) | [`Longprofile`](../QD/Proofs/Longprofile.lean#L37) |
| **Proposition 11.7** · Column tests persist | [`Columns`](../QD/Statements/M7/Columns.lean#L50) | [`Columns`](../QD/Proofs/Columns.lean#L263) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §11.1 | [`M7aListboundClaim`](../QD/Statements/M7/M7aListboundClaim.lean#L48) | [`M7aListboundClaim`](../QD/Proofs/M7aListboundClaim.lean#L76) |
| Proof of Lemma 11.2 | [`M7aFourierCutoffClaim`](../QD/Statements/M7/M7aFourierCutoffClaim.lean#L41) | [`M7aFourierCutoffClaim`](../QD/Proofs/M7aFourierCutoffClaim.lean#L17) |
| Proof of Lemma 11.2 | [`M7aExpConjClaim`](../QD/Statements/M7/M7aExpConjClaim.lean#L38) | [`M7aExpConjClaim`](../QD/Proofs/M7aExpConjClaim.lean#L14) |
| Proof of Lemma 11.2 | [`M7aBlockNetsClaim`](../QD/Statements/M7/M7aBlockNetsClaim.lean#L41) | [`M7aBlockNetsClaim`](../QD/Proofs/M7aBlockNetsClaim.lean#L285) |
| Proof of Lemma 11.3 | [`M7aInversesClaim`](../QD/Statements/M7/M7aInversesClaim.lean#L50) | [`M7aInversesClaim`](../QD/Proofs/M7aInversesClaim.lean#L364) |

## Section 12 Changes of data and the initial estimate at every length

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 12.1** · Change of the spectral parameter | [`Paramchange`](../QD/Statements/M7/Paramchange.lean#L59) | [`Paramchange`](../QD/Proofs/Paramchange.lean#L56) |
| **Corollary 12.2** · Two imaginary parts | [`Twoheights`](../QD/Statements/M7/Twoheights.lean#L41) | [`Twoheights`](../QD/Proofs/Twoheights.lean#L29) |
| **Proposition 12.3** · Change of the input | [`Inputchange`](../QD/Statements/M7/Inputchange.lean#L50) | [`Inputchange`](../QD/Proofs/Inputchange.lean#L225) |
| **Proposition 12.4** · The initial estimate at every length | [`Everylength`](../QD/Statements/M7/Everylength.lean#L48) | [`Everylength`](../QD/Proofs/Everylength.lean#L47) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| Proof of Proposition 12.1 | [`M7bTraceEndsClaim`](../QD/Statements/M7/M7bTraceEndsClaim.lean#L32) | [`M7bTraceEndsClaim`](../QD/Proofs/M7bTraceEndsClaim.lean#L124) |
| §12.3 | [`M7bEveryJ0Claim`](../QD/Statements/M7/M7bEveryJ0Claim.lean#L32) | [`M7bEveryJ0Claim`](../QD/Proofs/M7bEveryJ0Claim.lean#L69) |

## Section 13 The spectral count

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 13.2** · Starting estimate of the count | [`Box`](../QD/Statements/M8/Box.lean#L44) | [`Box`](../QD/Proofs/Box.lean#L76) |
| **Proposition 13.3** · Spectral count at prescribed sites | [`Count`](../QD/Statements/M8/Count.lean#L46) | [`Count`](../QD/Proofs/Count.lean#L84) |
| **Lemma 13.4** | [`M8Init`](../QD/Statements/M8/M8Init.lean#L67) | [`M8Init`](../QD/Proofs/M8Init.lean#L93) |
| **Lemma 13.5** | [`M8Weight`](../QD/Statements/M8/M8Weight.lean#L67) | [`M8Weight`](../QD/Proofs/M8Weight.lean#L332) |
| **Lemma 13.6** · Truncation of the drift integral | [`M8Insert`](../QD/Statements/M8/M8Insert.lean#L75) | [`M8Insert`](../QD/Proofs/M8Insert.lean#L62) |
| **Lemma 13.7** · Change at a correction | [`M8Jump`](../QD/Statements/M8/M8Jump.lean#L74) | [`M8Jump`](../QD/Proofs/M8Jump.lean#L40) |
| **Lemma 13.8** | [`M8Distances`](../QD/Statements/M8/M8Distances.lean#L80) | [`M8Distances`](../QD/Proofs/M8Distances.lean#L97) |
| **Lemma 13.9** | [`M8Tail`](../QD/Statements/M8/M8Tail.lean#L74) | [`M8Tail`](../QD/Proofs/M8Tail.lean#L32) |
| **Lemma 13.10** | [`M8Square`](../QD/Statements/M8/M8Square.lean#L84) | [`M8Square`](../QD/Proofs/M8Square.lean#L67) |
| **Lemma 13.11** | [`M8Minors`](../QD/Statements/M8/M8Minors.lean#L49) | [`M8Minors`](../QD/Proofs/M8Minors.lean#L75) |
| **Lemma 13.12** | [`M8Jacobian`](../QD/Statements/M8/M8Jacobian.lean#L47) | [`M8Jacobian`](../QD/Proofs/M8Jacobian.lean#L25) |
| **Lemma 13.13** | [`M8Transport`](../QD/Statements/M8/M8Transport.lean#L47) | [`M8Transport`](../QD/Proofs/M8Transport.lean#L404) |
| **Lemma 13.14** | [`M8Corner`](../QD/Statements/M8/M8Corner.lean#L44) | [`M8Corner`](../QD/Proofs/M8Corner.lean#L29) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §13.2 | [`M8LawClaim`](../QD/Statements/M8/M8LawClaim.lean#L46) | [`M8LawClaim`](../QD/Proofs/M8LawClaim.lean#L193) |
| §13.2 | [`M8CorrectionRuleClaim`](../QD/Statements/Exist/M8CorrectionRuleClaim.lean#L59) | [`M8CorrectionRuleClaim`](../QD/Proofs/M8CorrectionRuleClaim.lean#L261) |
| §13.2 | [`AugmentBrownian`](../QD/Statements/Exist/AugmentBrownian.lean#L46) | [`AugmentBrownian`](../QD/Proofs/AugmentBrownian.lean#L61) |
| §13.2 | [`M8InitlawClaim`](../QD/Statements/M8/M8InitlawClaim.lean#L39) | [`M8InitlawClaim`](../QD/Proofs/M8InitlawClaim.lean#L42) |
| §13.2 | [`M8BasicClaim`](../QD/Statements/M8/M8BasicClaim.lean#L67) | [`M8BasicClaim`](../QD/Proofs/M8BasicClaim.lean#L128) |
| §13.3 | [`M8AverageClaim`](../QD/Statements/M8/M8AverageClaim.lean#L38) | [`M8AverageClaim`](../QD/Proofs/M8AverageClaim.lean#L400) |
| §13.3 | [`M8RankClaim`](../QD/Statements/M8/M8RankClaim.lean#L78) | [`M8RankClaim`](../QD/Proofs/M8RankClaim.lean#L55) |
| §13.3 | [`M8XjumpClaim`](../QD/Statements/M8/M8XjumpClaim.lean#L75) | [`M8XjumpClaim`](../QD/Proofs/M8XjumpClaim.lean#L177) |
| Proof of Lemma 13.8 | [`PolyinverseClaim`](../QD/Statements/M8/PolyinverseClaim.lean#L35) | [`PolyinverseClaim`](../QD/Proofs/PolyinverseClaim.lean#L23) |
| Proof of Lemma 13.8 | [`M8DampingClaim`](../QD/Statements/M8/M8DampingClaim.lean#L83) | [`M8DampingClaim`](../QD/Proofs/M8DampingClaim.lean#L32) |
| §13.4 | [`M8DetdampingClaim`](../QD/Statements/M8/M8DetdampingClaim.lean#L54) | [`M8DetdampingClaim`](../QD/Proofs/M8DetdampingClaim.lean#L44) |
| Proof of Lemma 13.9 | [`M8DualClaim`](../QD/Statements/M8/M8DualClaim.lean#L41) | [`M8DualClaim`](../QD/Proofs/M8DualClaim.lean#L64) |
| §13.5 | [`M8O11Claim`](../QD/Statements/M8/M8O11Claim.lean#L78) | [`M8O11Claim`](../QD/Proofs/M8O11Claim.lean#L207) |
| §13.5 | [`M8PersistClaim`](../QD/Statements/M8/M8PersistClaim.lean#L81) | [`M8PersistClaim`](../QD/Proofs/M8PersistClaim.lean#L38) |
| Proof of Lemma 13.11 | [`M8MaxminorClaim`](../QD/Statements/M8/M8MaxminorClaim.lean#L38) | [`M8MaxminorClaim`](../QD/Proofs/M8MaxminorClaim.lean#L78) |
| §13.7 | [`M8InterpClaim`](../QD/Statements/M8/M8InterpClaim.lean#L37) | [`M8InterpClaim`](../QD/Proofs/M8InterpClaim.lean#L136) |

## Section 14 The length induction

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 14.1** · Count at every positive level | [`Levelcount`](../QD/Statements/M9/Levelcount.lean#L61) | [`Levelcount`](../QD/Proofs/Levelcount.lean#L31) |
| **Lemma 14.2** · End-norm bound | [`Endnorm`](../QD/Statements/M9/Endnorm.lean#L47) | [`Endnorm`](../QD/Proofs/Endnorm.lean#L175) |
| **Lemma 14.3** | [`M9Earlier`](../QD/Statements/M9/M9Earlier.lean#L45) | [`M9Earlier`](../QD/Proofs/M9Earlier.lean#L242) |
| **Lemma 14.4** | [`M9Start`](../QD/Statements/M9/M9Start.lean#L46) | [`M9Start`](../QD/Proofs/M9Start.lean#L68) |
| **Lemma 14.5** | [`M9Cells`](../QD/Statements/M9/M9Cells.lean#L44) | [`M9Cells`](../QD/Proofs/M9Cells.lean#L38) |
| **Lemma 14.6** | [`M9Selection`](../QD/Statements/M9/M9Selection.lean#L62) | [`M9Selection`](../QD/Proofs/M9Selection.lean#L90) |
| **Lemma 14.7** | [`M9Imaginary`](../QD/Statements/M9/M9Imaginary.lean#L50) | [`M9Imaginary`](../QD/Proofs/M9Imaginary.lean#L94) |
| **Lemma 14.8** | [`M9Transport`](../QD/Statements/M9/M9Transport.lean#L47) | [`M9Transport`](../QD/Proofs/M9Transport.lean#L42) |
| **Lemma 14.9** | [`M9Directions`](../QD/Statements/M9/M9Directions.lean#L45) | [`M9Directions`](../QD/Proofs/M9Directions.lean#L59) |
| **Lemma 14.10** | [`M9Locality`](../QD/Statements/M9/M9Locality.lean#L49) | [`M9Locality`](../QD/Proofs/M9Locality.lean#L47) |
| **Lemma 14.11** | [`M9Energy`](../QD/Statements/M9/M9Energy.lean#L40) | [`M9Energy`](../QD/Proofs/M9Energy.lean#L197) |
| **Lemma 14.12** | [`M9Smoothing`](../QD/Statements/M9/M9Smoothing.lean#L51) | [`M9Smoothing`](../QD/Proofs/M9Smoothing.lean#L99) |
| **Lemma 14.13** | [`M9Relative`](../QD/Statements/M9/M9Relative.lean#L41) | [`M9Relative`](../QD/Proofs/M9Relative.lean#L232) |
| **Lemma 14.14** | [`M9Symmetric`](../QD/Statements/M9/M9Symmetric.lean#L44) | [`M9Symmetric`](../QD/Proofs/M9Symmetric.lean#L41) |
| **Lemma 14.15** | [`M9Slopes`](../QD/Statements/M9/M9Slopes.lean#L44) | [`M9Slopes`](../QD/Proofs/M9Slopes.lean#L191) |
| **Lemma 14.16** | [`M9Corrected`](../QD/Statements/M9/M9Corrected.lean#L45) | [`M9Corrected`](../QD/Proofs/M9Corrected.lean#L341) |
| **Lemma 14.17** | [`M9Removal`](../QD/Statements/M9/M9Removal.lean#L43) | [`M9Removal`](../QD/Proofs/M9Removal.lean#L29) |
| **Lemma 14.18** | [`M9Tails`](../QD/Statements/M9/M9Tails.lean#L45) | [`M9Tails`](../QD/Proofs/M9Tails.lean#L40) |
| **Lemma 14.19** | [`M9Change`](../QD/Statements/M9/M9Change.lean#L47) | [`M9Change`](../QD/Proofs/M9Change.lean#L167) |
| **Lemma 14.20** | [`M9Full`](../QD/Statements/M9/M9Full.lean#L45) | [`M9Full`](../QD/Proofs/M9Full.lean#L66) |
| **Lemma 14.21** | [`M9Base`](../QD/Statements/M9/M9Base.lean#L44) | [`M9Base`](../QD/Proofs/M9Base.lean#L65) |
| **Lemma 14.22** | [`M9Realrelative`](../QD/Statements/M9/M9Realrelative.lean#L54) | [`M9Realrelative`](../QD/Proofs/M9Realrelative.lean#L556) |
| **Lemma 14.23** | [`M9Mixed`](../QD/Statements/M9/M9Mixed.lean#L46) | [`M9Mixed`](../QD/Proofs/M9Mixed.lean#L220) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §14.3 | [`M9NormalizedClaim`](../QD/Statements/M9/M9NormalizedClaim.lean#L26) | [`M9NormalizedClaim`](../QD/Proofs/M9NormalizedClaim.lean#L149) |
| §14.3 | [`M9PrecedingClaim`](../QD/Statements/M9/M9PrecedingClaim.lean#L25) | [`M9PrecedingClaim`](../QD/Proofs/M9PrecedingClaim.lean#L105) |
| §14.3 | [`M9ProfilefactorClaim`](../QD/Statements/M9/M9ProfilefactorClaim.lean#L23) | [`M9ProfilefactorClaim`](../QD/Proofs/M9ProfilefactorClaim.lean#L43) |
| §14.4 | [`M9SelectionremarkClaim`](../QD/Statements/M9/M9SelectionremarkClaim.lean#L23) | [`M9SelectionremarkClaim`](../QD/Proofs/M9SelectionremarkClaim.lean#L25) |
| Proof of Proposition 14.1 | [`M9CountstepClaim`](../QD/Statements/M9/M9CountstepClaim.lean#L44) | [`M9CountstepClaim`](../QD/Proofs/M9CountstepClaim.lean#L33) |
| §14.10 | [`ExistAuxPartitions`](../QD/Statements/Exist/ExistAuxPartitions.lean#L30) | [`ExistAuxPartitions`](../QD/Proofs/ExistAuxPartitions.lean#L88) |
| §14.10 | [`ExistSquareCutoff`](../QD/Statements/Exist/ExistSquareCutoff.lean#L33) | [`ExistSquareCutoff`](../QD/Proofs/ExistSquareCutoff.lean#L164) |
| §14.10 | [`ExistMollifier`](../QD/Statements/Exist/ExistMollifier.lean#L28) | [`ExistMollifier`](../QD/Proofs/ExistMollifier.lean#L20) |
| Proof of Lemma 14.17 | [`M9ProfileproductClaim`](../QD/Statements/M9/M9ProfileproductClaim.lean#L20) | [`M9ProfileproductClaim`](../QD/Proofs/M9ProfileproductClaim.lean#L57) |
| §14.13 | [`M9MultiplierClaim`](../QD/Statements/M9/M9MultiplierClaim.lean#L30) | [`M9MultiplierClaim`](../QD/Proofs/M9MultiplierClaim.lean#L19) |
| §14.13 | [`M9WalkClaim`](../QD/Statements/M9/M9WalkClaim.lean#L25) | [`M9WalkClaim`](../QD/Proofs/M9WalkClaim.lean#L162) |
| §14.13 | [`M9ChangeformsClaim`](../QD/Statements/M9/M9ChangeformsClaim.lean#L36) | [`M9ChangeformsClaim`](../QD/Proofs/M9ChangeformsClaim.lean#L127) |
| Proof of Lemma 14.20 | [`M9FullextraClaim`](../QD/Statements/M9/M9FullextraClaim.lean#L61) | [`M9FullextraClaim`](../QD/Proofs/M9FullextraClaim.lean#L51) |
| Proof of Lemma 14.21 | [`M9BaseextraClaim`](../QD/Statements/M9/M9BaseextraClaim.lean#L57) | [`M9BaseextraClaim`](../QD/Proofs/M9BaseextraClaim.lean#L32) |
| §14.15 | [`M9EventClaim`](../QD/Statements/M9/M9EventClaim.lean#L57) | [`M9EventClaim`](../QD/Proofs/M9EventClaim.lean#L234) |
| §14.16 | [`M9SumsClaim`](../QD/Statements/M9/M9SumsClaim.lean#L22) | [`M9SumsClaim`](../QD/Proofs/M9SumsClaim.lean#L27) |
| Proof of Theorem 3.3 | [`M9InductionstepClaim`](../QD/Statements/M9/M9InductionstepClaim.lean#L45) | [`M9InductionstepClaim`](../QD/Proofs/M9InductionstepClaim.lean#L44) |
| Proof of Theorem 3.3 | [`M9ErrorboundsClaim`](../QD/Statements/M9/M9ErrorboundsClaim.lean#L35) | [`M9ErrorboundsClaim`](../QD/Proofs/M9ErrorboundsClaim.lean#L186) |
| §14.17 | [`M9UsesClaim`](../QD/Statements/M9/M9UsesClaim.lean#L27) | [`M9UsesClaim`](../QD/Proofs/M9UsesClaim.lean#L22) |

## Section 15 Infinite-volume spectrum

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 15.1** · Self-adjointness and cutting a cube | [`PCut`](../QD/Statements/M10/PCut.lean#L59) | [`PCut`](../QD/Proofs/PCut.lean#L293) |
| **Proposition 15.2** · Boundary values | [`PBoundary`](../QD/Statements/M10/PBoundary.lean#L58) | [`PBoundary`](../QD/Proofs/PBoundary.lean#L150) |
| **Proposition 15.3** · Positivity and moments | [`PPositivity`](../QD/Statements/M10/PPositivity.lean#L59) | [`PPositivity`](../QD/Proofs/PPositivity.lean#L29) |
| **Lemma 15.4** · Comparison with the real energy | [`M10Finite`](../QD/Statements/M10/M10Finite.lean#L54) | [`M10Finite`](../QD/Proofs/M10Finite.lean#L103) |
| **Lemma 15.5** · One interval | [`M10Strip`](../QD/Statements/M10/M10Strip.lean#L55) | [`M10Strip`](../QD/Proofs/M10Strip.lean#L130) |
| **Lemma 15.6** · Spectral measures in the bulk | [`M10Density`](../QD/Statements/M10/M10Density.lean#L48) | [`M10Density`](../QD/Proofs/M10Density.lean#L298) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| Proof of Proposition 15.2 | [`BoundaryAsClaim`](../QD/Statements/M10/BoundaryAsClaim.lean#L49) | [`BoundaryAsClaim`](../QD/Proofs/BoundaryAsClaim.lean#L183) |
| §15.3 | [`ManycentersClaim`](../QD/Statements/M10/ManycentersClaim.lean#L42) | [`ManycentersClaim`](../QD/Proofs/ManycentersClaim.lean#L53) |
| §15.3 | [`CsImGClaim`](../QD/Statements/M10/CsImGClaim.lean#L35) | [`CsImGClaim`](../QD/Proofs/CsImGClaim.lean#L37) |

## Section 16 Homogenization of the response

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 16.1** · Homogenized coefficients at length J | [`PHomog`](../QD/Statements/M11/PHomog.lean#L55) | [`PHomog`](../QD/Proofs/PHomog.lean#L46) |
| **Proposition 16.2** · Decay of the continuum response | [`PDecay`](../QD/Statements/M11/PDecay.lean#L49) | [`PDecay`](../QD/Proofs/PDecay.lean#L399) |
| **Proposition 16.3** · Homogenized response | [`PHomresp`](../QD/Statements/M11/PHomresp.lean#L46) | [`PHomresp`](../QD/Proofs/PHomresp.lean#L112) |
| **Lemma 16.4** · Stationarity and independence | [`M11Inputs`](../QD/Statements/M11/M11Inputs.lean#L43) | [`M11Inputs`](../QD/Proofs/M11Inputs.lean#L50) |
| **Lemma 16.5** · The sliding averages | [`M11Form`](../QD/Statements/M11/M11Form.lean#L54) | [`M11Form`](../QD/Proofs/M11Form.lean#L116) |
| **Lemma 16.6** | [`M11Reconstruction`](../QD/Statements/M11/M11Reconstruction.lean#L39) | [`M11Reconstruction`](../QD/Proofs/M11Reconstruction.lean#L212) |
| **Lemma 16.7** | [`M11Interior`](../QD/Statements/M11/M11Interior.lean#L48) | [`M11Interior`](../QD/Proofs/M11Interior.lean#L32) |
| **Lemma 16.8** | [`M11Projection`](../QD/Statements/M11/M11Projection.lean#L40) | [`M11Projection`](../QD/Proofs/M11Projection.lean#L202) |
| **Lemma 16.9** · Approximate correctors and fluxes | [`M11Correctors`](../QD/Statements/M11/M11Correctors.lean#L51) | [`M11Correctors`](../QD/Proofs/M11Correctors.lean#L31) |
| **Lemma 16.10** | [`M11Averages`](../QD/Statements/M11/M11Averages.lean#L52) | [`M11Averages`](../QD/Proofs/M11Averages.lean#L33) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §16.1 | [`ExistStatEnergy`](../QD/Statements/Exist/ExistStatEnergy.lean#L46) | [`ExistStatEnergy`](../QD/Proofs/ExistStatEnergy.lean#L72) |
| Proof of Lemma 16.5 | [`EnergySplitClaim`](../QD/Statements/M11/EnergySplitClaim.lean#L37) | [`EnergySplitClaim`](../QD/Proofs/EnergySplitClaim.lean#L97) |
| §16.3 | [`MeansClaim`](../QD/Statements/M11/MeansClaim.lean#L36) | [`MeansClaim`](../QD/Proofs/MeansClaim.lean#L273) |
| §16.3 | [`WeakClaim`](../QD/Statements/M11/WeakClaim.lean#L50) | [`WeakClaim`](../QD/Proofs/WeakClaim.lean#L75) |
| §16.3 | [`EllipticClaim`](../QD/Statements/M11/EllipticClaim.lean#L47) | [`EllipticClaim`](../QD/Proofs/EllipticClaim.lean#L23) |
| §16.6 | [`ExistPhiRPoly`](../QD/Statements/Exist/ExistPhiRPoly.lean#L37) | [`ExistPhiRPoly`](../QD/Proofs/ExistPhiRPoly.lean#L123) |
| §16.7 | [`CommutatorClaim`](../QD/Statements/M11/CommutatorClaim.lean#L38) | [`CommutatorClaim`](../QD/Proofs/CommutatorClaim.lean#L210) |

## Section 17 The diffusion matrix

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 17.1** · Resolvent averages at time one | [`PResponse`](../QD/Statements/M12/PResponse.lean#L54) | [`PResponse`](../QD/Proofs/PResponse.lean#L40) |
| **Proposition 17.2** · The limit matrix | [`PLimit`](../QD/Statements/M12/PLimit.lean#L55) | [`PLimit`](../QD/Proofs/PLimit.lean#L108) |
| **Lemma 17.3** · Change of averages | [`M12Averages`](../QD/Statements/M12/M12Averages.lean#L44) | [`M12Averages`](../QD/Proofs/M12Averages.lean#L111) |
| **Lemma 17.4** | [`M12Recovery`](../QD/Statements/M12/M12Recovery.lean#L36) | [`M12Recovery`](../QD/Proofs/M12Recovery.lean#L541) |
| **Lemma 17.5** | [`M12Mass`](../QD/Statements/M12/M12Mass.lean#L40) | [`M12Mass`](../QD/Proofs/M12Mass.lean#L39) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| Proof of Lemma 17.3 | [`RealgridClaim`](../QD/Statements/M12/RealgridClaim.lean#L37) | [`RealgridClaim`](../QD/Proofs/RealgridClaim.lean#L68) |
| §17.2 | [`M12rangeClaim`](../QD/Statements/M12/M12rangeClaim.lean#L34) | [`M12rangeClaim`](../QD/Proofs/M12rangeClaim.lean#L48) |
| Proof of Proposition 17.1 | [`DX1Claim`](../QD/Statements/M12/DX1Claim.lean#L34) | [`DX1Claim`](../QD/Proofs/DX1Claim.lean#L68) |
| Proof of Proposition 17.2 | [`DMIdentifyClaim`](../QD/Statements/M12/DMIdentifyClaim.lean#L50) | [`DMIdentifyClaim`](../QD/Proofs/DMIdentifyClaim.lean#L95) |

## Section 18 Rows for a vector

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 18.2** · Rows for two sites | [`Rowslattice`](../QD/Statements/M13/Rowslattice.lean#L72) | [`Rowslattice`](../QD/Proofs/Rowslattice.lean#L27) |
| **Lemma 18.3** · Comparison of blocks | [`RowsInitial`](../QD/Statements/M13/RowsInitial.lean#L53) | [`RowsInitial`](../QD/Proofs/RowsInitial.lean#L194) |
| **Lemma 18.4** · Moments of the row | [`RowsRow`](../QD/Statements/M13/RowsRow.lean#L48) | [`RowsRow`](../QD/Proofs/RowsRow.lean#L32) |
| **Lemma 18.5** · Evolution of the row | [`RowsEvolution`](../QD/Statements/M13/RowsEvolution.lean#L58) | [`RowsEvolution`](../QD/Proofs/RowsEvolution.lean#L112) |
| **Lemma 18.6** · Testing the row | [`RowsTestConfClaim`](../QD/Statements/M13/RowsTestConfClaim.lean#L58) | [`RowsTestConfClaim`](../QD/Proofs/RowsTestConfClaim.lean#L106) |
| **Lemma 18.7** · The coefficient at the start of the last interval | [`RowsLeading`](../QD/Statements/M13/RowsLeading.lean#L59) | [`RowsLeading`](../QD/Proofs/RowsLeading.lean#L44) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| Definition 18.1 | [`ExistLevel`](../QD/Statements/Exist/ExistLevel.lean#L32) | [`ExistLevel`](../QD/Proofs/ExistLevel.lean#L33) |
| §18 | [`LagGeneralClaim`](../QD/Statements/M13/LagGeneralClaim.lean#L63) | [`LagGeneralClaim`](../QD/Proofs/LagGeneralClaim.lean#L289) |
| §18.1 | [`RowsEventClaim`](../QD/Statements/M13/RowsEventClaim.lean#L58) | [`RowsEventClaim`](../QD/Proofs/RowsEventClaim.lean#L339) |
| §18.1 | [`RowsEventConfClaim`](../QD/Statements/M13/RowsEventConfClaim.lean#L60) | [`RowsEventConfClaim`](../QD/Proofs/RowsEventConfClaim.lean#L78) |
| §18.1 | [`RowsWalkClaim`](../QD/Statements/M13/RowsWalkClaim.lean#L35) | [`RowsWalkClaim`](../QD/Proofs/RowsWalkClaim.lean#L20) |
| §18.1 | [`RowsRankClaim`](../QD/Statements/M13/RowsRankClaim.lean#L35) | [`RowsRankClaim`](../QD/Proofs/RowsRankClaim.lean#L75) |
| §18.3 | [`RowsLastIntervalClaim`](../QD/Statements/M13/RowsLastIntervalClaim.lean#L43) | [`RowsLastIntervalClaim`](../QD/Proofs/RowsLastIntervalClaim.lean#L105) |
| Lemma 18.6 | [`RowsTest`](../QD/Statements/M13/RowsTest.lean#L54) | [`RowsTest`](../QD/Proofs/RowsTest.lean#L46) |
| §18.4 | [`RowsContinuumClaim`](../QD/Statements/M13/RowsContinuumClaim.lean#L56) | [`RowsContinuumClaim`](../QD/Proofs/RowsContinuumClaim.lean#L211) |
| §18.5 | [`ExistLag`](../QD/Statements/Exist/ExistLag.lean#L28) | [`ExistLag`](../QD/Proofs/ExistLag.lean#L18) |
| §18.5 | [`LagEventClaim`](../QD/Statements/M13/LagEventClaim.lean#L70) | [`LagEventClaim`](../QD/Proofs/LagEventClaim.lean#L180) |

## Section 19 Shells and retained mass

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 19.3** · Shell identity and retained mass | [`Shells`](../QD/Statements/M14/Shells.lean#L55) | [`Shells`](../QD/Proofs/Shells.lean#L561) |
| **Proposition 19.4** · Shell bounds at one length | [`Shellbounds`](../QD/Statements/M14/Shellbounds.lean#L51) | [`Shellbounds`](../QD/Proofs/Shellbounds.lean#L49) |
| **Corollary 19.5** · Retained mass at all widths | [`Mass`](../QD/Statements/M14/Mass.lean#L64) | [`Mass`](../QD/Proofs/Mass.lean#L98) |
| **Lemma 19.6** · Exterior count | [`M14Exterior`](../QD/Statements/M14/M14Exterior.lean#L51) | [`M14Exterior`](../QD/Proofs/M14Exterior.lean#L75) |
| **Lemma 19.7** · Outward hopping | [`M14Hopping`](../QD/Statements/M14/M14Hopping.lean#L41) | [`M14Hopping`](../QD/Proofs/M14Hopping.lean#L114) |
| **Lemma 19.8** | [`M14Elimination`](../QD/Statements/M14/M14Elimination.lean#L44) | [`M14Elimination`](../QD/Proofs/M14Elimination.lean#L401) |
| **Lemma 19.9** · Comparison on a fixed support | [`M14Transfer`](../QD/Statements/M14/M14Transfer.lean#L54) | [`M14Transfer`](../QD/Proofs/M14Transfer.lean#L41) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| §19.1 | [`M14SplitClaim`](../QD/Statements/M14/M14SplitClaim.lean#L35) | [`M14SplitClaim`](../QD/Proofs/M14SplitClaim.lean#L101) |
| Proof of Lemma 19.6 | [`OutwardRaysClaim`](../QD/Statements/M14/OutwardRaysClaim.lean#L41) | [`OutwardRaysClaim`](../QD/Proofs/OutwardRaysClaim.lean#L136) |
| Proof of Lemma 19.6 | [`GaussBallClaim`](../QD/Statements/M14/GaussBallClaim.lean#L39) | [`GaussBallClaim`](../QD/Proofs/GaussBallClaim.lean#L254) |

## Section 20 Increments and tails

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 20.1** · Time increments and spatial tails | [`Tails`](../QD/Statements/M15/Tails.lean#L51) | [`Tails`](../QD/Proofs/Tails.lean#L39) |
| **Proposition 20.2** · Two profile factors before normalization | [`Freeze`](../QD/Statements/M15/Freeze.lean#L48) | [`Freeze`](../QD/Proofs/Freeze.lean#L24) |
| **Lemma 20.3** · Spatial moments of columns | [`IncrementsColumns`](../QD/Statements/M15/IncrementsColumns.lean#L58) | [`IncrementsColumns`](../QD/Proofs/IncrementsColumns.lean#L28) |
| **Lemma 20.4** · Spatial tails at a prescribed time | [`IncrementsTime`](../QD/Statements/M15/IncrementsTime.lean#L50) | [`IncrementsTime`](../QD/Proofs/IncrementsTime.lean#L530) |
| **Lemma 20.5** | [`IncrementsCharacter`](../QD/Statements/M15/IncrementsCharacter.lean#L49) | [`IncrementsCharacter`](../QD/Proofs/IncrementsCharacter.lean#L124) |

Facts without a number:

| Place | Statement in Lean | Proof in Lean |
|---|---|---|
| Proof of Lemma 20.4 | [`AvNormClaim`](../QD/Statements/M15/AvNormClaim.lean#L50) | [`AvNormClaim`](../QD/Proofs/AvNormClaim.lean#L323) |

## Section 21 Filters at two sites

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 21.1** · Wide filters at two sites | [`Blocks`](../QD/Statements/M17/Blocks.lean#L73) | [`Blocks`](../QD/Proofs/Blocks.lean#L46) |
| **Lemma 21.2** · Time inversion | [`M16Inversion`](../QD/Statements/M17/M16Inversion.lean#L55) | [`M16Inversion`](../QD/Proofs/M16Inversion.lean#L383) |
| **Lemma 21.3** · Comparison of Gaussian laws | [`M16Gaussian`](../QD/Statements/M17/M16Gaussian.lean#L38) | [`M16Gaussian`](../QD/Proofs/M16Gaussian.lean#L341) |
| **Proposition 21.4** · Narrow filters at two sites | [`Narrow`](../QD/Statements/M17/Narrow.lean#L85) | [`Narrow`](../QD/Proofs/Narrow.lean#L47) |

## Section 22 Filtered local preparations

| Result | Statement in Lean | Proof in Lean |
|---|---|---|
| **Proposition 22.2** · Critical widths | [`Critical`](../QD/Statements/M16/Critical.lean#L76) | [`Critical`](../QD/Proofs/Critical.lean#L36) |
| **Proposition 22.3** · Wide widths | [`Wide`](../QD/Statements/M16/Wide.lean#L76) | [`Wide`](../QD/Proofs/Wide.lean#L59) |
| **Lemma 22.4** · The time spread | [`M16Spread`](../QD/Statements/M16/M16Spread.lean#L59) | [`M16Spread`](../QD/Proofs/M16Spread.lean#L126) |
| **Lemma 22.5** · Approximation by a partition | [`M16Partition`](../QD/Statements/M16/M16Partition.lean#L44) | [`M16Partition`](../QD/Proofs/M16Partition.lean#L280) |
| **Lemma 22.6** · Tails of the position law | [`M16Tails`](../QD/Statements/M16/M16Tails.lean#L65) | [`M16Tails`](../QD/Proofs/M16Tails.lean#L162) |

## Theorems from the literature

The paper cites these theorems or takes them for granted. They are proved in Lean as well. The page on the [differences](differences.md#theorems-from-the-literature) describes them.

| Statement in Lean | Proof in Lean |
|---|---|
| [`UnboundedSpectral.BorelCalculusAlgebra`](../UnboundedSpectral/Statements/BorelCalculusAlgebra.lean#L32) | [`UnboundedSpectral/Proofs/BorelCalculusAlgebra`](../UnboundedSpectral/Proofs/BorelCalculusAlgebra.lean#L148) |
| [`UnboundedSpectral.BorelCalculusConvergence`](../UnboundedSpectral/Statements/BorelCalculusConvergence.lean#L29) | [`UnboundedSpectral/Proofs/BorelCalculusConvergence`](../UnboundedSpectral/Proofs/BorelCalculusConvergence.lean#L135) |
| [`UnboundedSpectral.BorelCalculusExists`](../UnboundedSpectral/Statements/BorelCalculusExists.lean#L29) | [`UnboundedSpectral/Proofs/BorelCalculusExists`](../UnboundedSpectral/Proofs/BorelCalculusExists.lean#L161) |
| [`UnboundedSpectral.BorelCalculusFourier`](../UnboundedSpectral/Statements/BorelCalculusFourier.lean#L32) | [`UnboundedSpectral/Proofs/BorelCalculusFourier`](../UnboundedSpectral/Proofs/BorelCalculusFourier.lean#L170) |
| [`UnboundedSpectral.BorelCalculusMeasures`](../UnboundedSpectral/Statements/BorelCalculusMeasures.lean#L39) | [`UnboundedSpectral/Proofs/BorelCalculusMeasures`](../UnboundedSpectral/Proofs/BorelCalculusMeasures.lean#L119) |
| [`UnboundedSpectral.BorelCalculusUnique`](../UnboundedSpectral/Statements/BorelCalculusUnique.lean#L31) | [`UnboundedSpectral/Proofs/BorelCalculusUnique`](../UnboundedSpectral/Proofs/BorelCalculusUnique.lean#L22) |
| [`UnboundedSpectral.EssSelfAdjointCriterion`](../UnboundedSpectral/Statements/EssSelfAdjointCriterion.lean#L35) | [`UnboundedSpectral/Proofs/EssSelfAdjointCriterion`](../UnboundedSpectral/Proofs/EssSelfAdjointCriterion.lean#L139) |
| [`UnboundedSpectral.MultiplicityEquivalence`](../UnboundedSpectral/Statements/MultiplicityEquivalence.lean#L52) | [`UnboundedSpectral/Proofs/MultiplicityEquivalence`](../UnboundedSpectral/Proofs/MultiplicityEquivalence.lean#L41) |
| [`UnboundedSpectral.PurelyACCriterion`](../UnboundedSpectral/Statements/PurelyACCriterion.lean#L34) | [`UnboundedSpectral/Proofs/PurelyACCriterion`](../UnboundedSpectral/Proofs/PurelyACCriterion.lean#L19) |
| [`UnboundedSpectral.PurelyACOfBoundedResolvent`](../UnboundedSpectral/Statements/PurelyACOfBoundedResolvent.lean#L35) | [`UnboundedSpectral/Proofs/PurelyACOfBoundedResolvent`](../UnboundedSpectral/Proofs/PurelyACOfBoundedResolvent.lean#L97) |
| [`UnboundedSpectral.SelfAdjointResolvent`](../UnboundedSpectral/Statements/SelfAdjointResolvent.lean#L41) | [`UnboundedSpectral/Proofs/SelfAdjointResolvent`](../UnboundedSpectral/Proofs/SelfAdjointResolvent.lean#L140) |
| [`UnboundedSpectral.SpectralMeasureExists`](../UnboundedSpectral/Statements/SpectralMeasureExists.lean#L38) | [`UnboundedSpectral/Proofs/SpectralMeasureExists`](../UnboundedSpectral/Proofs/SpectralMeasureExists.lean#L21) |
| [`UnboundedSpectral.SpectralMeasureUnique`](../UnboundedSpectral/Statements/SpectralMeasureUnique.lean#L35) | [`UnboundedSpectral/Proofs/SpectralMeasureUnique`](../UnboundedSpectral/Proofs/SpectralMeasureUnique.lean#L20) |
| [`UnboundedSpectral.SpectralSupport`](../UnboundedSpectral/Statements/SpectralSupport.lean#L28) | [`UnboundedSpectral/Proofs/SpectralSupport`](../UnboundedSpectral/Proofs/SpectralSupport.lean#L91) |
| [`UnboundedSpectral.StieltjesInversion`](../UnboundedSpectral/Statements/StieltjesInversion.lean#L40) | [`UnboundedSpectral/Proofs/StieltjesInversion`](../UnboundedSpectral/Proofs/StieltjesInversion.lean#L138) |
| [`UnboundedSpectral.StoneFormula`](../UnboundedSpectral/Statements/StoneFormula.lean#L47) | [`UnboundedSpectral/Proofs/StoneFormula`](../UnboundedSpectral/Proofs/StoneFormula.lean#L39) |
| [`UnboundedSpectral.SymmetricClosure`](../UnboundedSpectral/Statements/SymmetricClosure.lean#L31) | [`UnboundedSpectral/Proofs/SymmetricClosure`](../UnboundedSpectral/Proofs/SymmetricClosure.lean#L33) |
| [`UnboundedSpectral.UnitaryGroup`](../UnboundedSpectral/Statements/UnitaryGroup.lean#L36) | [`UnboundedSpectral/Proofs/UnitaryGroup`](../UnboundedSpectral/Proofs/UnitaryGroup.lean#L266) |
| [`AhomExists`](../QD/Statements/Background/AhomExists.lean#L46) | [`AhomExists`](../QD/Proofs/AhomExists.lean#L86) |
| [`DelmotteHeatKernel`](../QD/Statements/Background/DelmotteHeatKernel.lean#L55) | [`DelmotteHeatKernel`](../QD/Proofs/DelmotteHeatKernel.lean#L104) |
| [`DelmotteOscillation`](../QD/Statements/Background/DelmotteOscillation.lean#L55) | [`DelmotteOscillation`](../QD/Proofs/DelmotteOscillation.lean#L42) |
| [`CarberyWright`](../QD/Statements/Background/CarberyWright.lean#L46) | [`CarberyWright`](../QD/Proofs/CarberyWright.lean#L31) |
| [`GaussianIsoperimetry`](../QD/Statements/Background/GaussianIsoperimetry.lean#L57) | [`GaussianIsoperimetry`](../QD/Proofs/GaussianIsoperimetry.lean#L163) |
| [`Menger`](../QD/Statements/Background/Menger.lean#L46) | [`Menger`](../QD/Proofs/Menger.lean#L372) |
| [`ExteriorPowerFormula`](../QD/Statements/Background/ExteriorPowerFormula.lean#L61) | [`ExteriorPowerFormula`](../QD/Proofs/ExteriorPowerFormula.lean#L24) |
| [`CauchyBinet`](../QD/Statements/Background/CauchyBinet.lean#L45) | [`CauchyBinet`](../QD/Proofs/CauchyBinet.lean#L58) |
| [`CauchyInterlacing`](../QD/Statements/Background/CauchyInterlacing.lean#L47) | [`CauchyInterlacing`](../QD/Proofs/CauchyInterlacing.lean#L144) |
| [`SchattenInequalities`](../QD/Statements/Background/SchattenInequalities.lean#L58) | [`SchattenInequalities`](../QD/Proofs/SchattenInequalities.lean#L26) |
| [`HermiteOrthogonality`](../QD/Statements/Background/HermiteOrthogonality.lean#L45) | [`HermiteOrthogonality`](../QD/Proofs/HermiteOrthogonality.lean#L112) |
| [`BrownianFamilyExists`](../QD/Statements/Background/BrownianFamilyExists.lean#L43) | [`BrownianFamilyExists`](../QD/Proofs/BrownianFamilyExists.lean#L126) |
| [`ItoIntegralExists`](../QD/Statements/Background/ItoIntegralExists.lean#L45) | [`ItoIntegralExists`](../QD/Proofs/ItoIntegralExists.lean#L24) |
| [`ItoIsometry`](../QD/Statements/Background/ItoIsometry.lean#L42) | [`ItoIsometry`](../QD/Proofs/ItoIsometry.lean#L284) |
| [`ItoFormula`](../QD/Statements/Background/ItoFormula.lean#L54) | [`ItoFormula`](../QD/Proofs/ItoFormula.lean#L20) |
| [`SupermartingaleMaximal`](../QD/Statements/Background/SupermartingaleMaximal.lean#L45) | [`SupermartingaleMaximal`](../QD/Proofs/SupermartingaleMaximal.lean#L245) |
| [`FollmerDrift`](../QD/Statements/Background/FollmerDrift.lean#L51) | [`FollmerDrift`](../QD/Proofs/FollmerDrift.lean#L24) |
| [`BrownianRightCont`](../QD/Statements/Background/BrownianRightCont.lean#L32) | [`BrownianRightCont`](../QD/Proofs/BrownianRightCont.lean#L132) |
| [`WeakMomentConvergence`](../QD/Statements/Background/WeakMomentConvergence.lean#L37) | [`WeakMomentConvergence`](../QD/Proofs/WeakMomentConvergence.lean#L137) |
