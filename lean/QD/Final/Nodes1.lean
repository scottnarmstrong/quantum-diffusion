module

public import QD.Proofs.AugmentBrownian
public import QD.Proofs.Block
public import QD.Proofs.BrownianRightCont
public import QD.Proofs.CarberyWright
public import QD.Proofs.CauchyInterlacing
public import QD.Proofs.Column
public import QD.Proofs.Continuation
public import QD.Proofs.ContinuationCoefficients
public import QD.Proofs.ContinuationInitial
public import QD.Proofs.ContinuationLocal
public import QD.Proofs.DelmotteHeatKernel
public import QD.Proofs.DelmotteOscillation
public import QD.Proofs.Endnorm
public import QD.Proofs.EnergyFormClaim
public import QD.Proofs.ExistDampedMoment
public import QD.Proofs.ExistNNRange
public import QD.Proofs.ExistResidualDrift
public import QD.Proofs.ExitStopping
public import QD.Proofs.FContinuation
public import QD.Proofs.FormsCompareClaim
public import QD.Proofs.FormsFactsClaim
public import QD.Proofs.Fourth
public import QD.Proofs.HermiteOrthogonality
public import QD.Proofs.Increments
public import QD.Proofs.ItoFormula
public import QD.Proofs.ItoIntegralExists
public import QD.Proofs.ItoIsometry
public import QD.Proofs.Longprofile
public import QD.Proofs.M1ContinuationClaim
public import QD.Proofs.M1Exit
public import QD.Proofs.M1Grid
public import QD.Proofs.M1Inverse
public import QD.Proofs.M1Majorization
public import QD.Proofs.M1Oscillation
public import QD.Proofs.M1Path
public import QD.Proofs.M1RealChain
public import QD.Proofs.M1Recover
public import QD.Proofs.M1Segment
public import QD.Proofs.M1Sums
public import QD.Proofs.M1Two
public import QD.Proofs.M1Variational
public import QD.Proofs.M1Walk
public import QD.Proofs.M1Ward
public import QD.Proofs.M2AnchorFactsClaim
public import QD.Proofs.M2Boxes
public import QD.Proofs.M2Bracket
public import QD.Proofs.M2Continuation
public import QD.Proofs.M2CovarianceClaim
public import QD.Proofs.M2DampingClaim
public import QD.Proofs.M2DilationClaim
public import QD.Proofs.M2FloorClaim
public import QD.Proofs.M2GapClaim
public import QD.Proofs.M2Interp
public import QD.Proofs.M2InverseClaim
public import QD.Proofs.M2Inverses
public import QD.Proofs.M2Ito
public import QD.Proofs.M2Localization
public import QD.Proofs.M2Maximal
public import QD.Proofs.M2NetsClaim
public import QD.Proofs.M2Schatten
public import QD.Proofs.M2VarianceClaim
public import QD.Proofs.M3DistanceboundClaim
public import QD.Proofs.M3Drift
public import QD.Proofs.M3HdruleClaim
public import QD.Proofs.M3Moment
public import QD.Proofs.M3MomentconsClaim
public import QD.Proofs.M3Noise
public import QD.Proofs.M3Products
public import QD.Proofs.M3Residual
public import QD.Proofs.M3Separated
public import QD.Proofs.M3Trace
public import QD.Proofs.M3Ward
public import QD.Proofs.M4BasicconsClaim
public import QD.Proofs.M4Coefficients
public import QD.Proofs.M4Columns
public import QD.Proofs.M4DriftClaim
public import QD.Proofs.M4FamiliesClaim
public import QD.Proofs.M4FourthparamClaim
public import QD.Proofs.M4InputsClaim
public import QD.Proofs.M4PsiClaim
public import QD.Proofs.M4RankClaim
public import QD.Proofs.M4RatesClaim
public import QD.Proofs.M4SeparatedClaim
public import QD.Proofs.M4WjClaim
public import QD.Proofs.M5Deletion
public import QD.Proofs.M5Groups
public import QD.Proofs.M5Polynomial
public import QD.Proofs.M6Bracket
public import QD.Proofs.M6EntriesClaim
public import QD.Proofs.M6FfChClaim
public import QD.Proofs.M6Group
public import QD.Proofs.M6MaximumClaim
public import QD.Proofs.M6Moment
public import QD.Proofs.M6MonotoneClaim
public import QD.Proofs.M6NearClaim
public import QD.Proofs.M6Pole
public import QD.Proofs.M6PoleLevelClaim
public import QD.Proofs.M6Profiles
public import QD.Proofs.M6RefboundClaim
public import QD.Proofs.M6Repeated
public import QD.Proofs.M6Rows
public import QD.Proofs.M6ToStopClaim
public import QD.Proofs.M6TraceClaim
public import QD.Proofs.M7aBlockNetsClaim
public import QD.Proofs.M7aExpConjClaim
public import QD.Proofs.M7aFourierCutoffClaim
public import QD.Proofs.M7aInversesClaim
public import QD.Proofs.M7bTraceEndsClaim
public import QD.Proofs.M9Energy
public import QD.Proofs.M9ErrorboundsClaim
public import QD.Proofs.M9Locality
public import QD.Proofs.M9Smoothing
public import QD.Proofs.MixedReferenceClaim
public import QD.Proofs.MscEquationClaim
public import QD.Proofs.Operator
public import QD.Proofs.Orbitalbounds
public import QD.Proofs.Paramchange
public import QD.Proofs.Persist
public import QD.Proofs.PolyinverseClaim
public import QD.Proofs.Propagation
public import QD.Proofs.ResidualClaim
public import QD.Proofs.SPsdClaim
public import QD.Proofs.Schatten
public import QD.Proofs.SchattenInequalities
public import QD.Proofs.Stability
public import QD.Proofs.SupermartingaleMaximal
public import QD.Proofs.WalkScalarClaim
public import QD.Proofs.Ward
public import QD.Proofs.WardPairClaim
public import QD.Proofs.Weighted

/-!
# The composition of the proofs of the statements, part 1 of 3

Generated, in topological order: 130 statements, from Lemma 5.2 to Lemma 9.7.
Each theorem applies the proof of its statement to the theorems of its inputs: `X.proof` to
every declared input; for the six nodes whose unused input closes an induction cycle,
`X.proof_core` to the inputs it uses. See `QD.Final`.
-/

public section

/-- Lemma 5.2. -/
theorem QD.Final.M1Ward : QD.M1Ward.Stmt :=
  QD.M1Ward.proof

/-- Proposition 5.1. -/
theorem QD.Final.Stability : QD.Stability.Stmt :=
  QD.Stability.proof QD.Final.M1Ward

/-- Lemma 5.4. -/
theorem QD.Final.M1Inverse : QD.M1Inverse.Stmt :=
  QD.M1Inverse.proof QD.Final.M1Ward QD.Final.Stability

/-- Lemma 14.2. -/
theorem QD.Final.Endnorm : QD.Endnorm.Stmt :=
  QD.Endnorm.proof QD.Final.M1Inverse

/-- Lemma 5.3. -/
theorem QD.Final.M1Path : QD.M1Path.Stmt :=
  QD.M1Path.proof QD.Final.Stability

/-- `M2FloorClaim`. -/
theorem QD.Final.M2FloorClaim : QD.M2FloorClaim.Stmt :=
  QD.M2FloorClaim.proof

/-- Lemma 6.8. -/
theorem QD.Final.M2Boxes : QD.M2Boxes.Stmt :=
  QD.M2Boxes.proof QD.Final.M2FloorClaim

/-- `M2CovarianceClaim`. -/
theorem QD.Final.M2CovarianceClaim : QD.M2CovarianceClaim.Stmt :=
  QD.M2CovarianceClaim.proof

/-- `ItoIntegralExists`. -/
theorem QD.Final.ItoIntegralExists : QD.ItoIntegralExists.Stmt :=
  QD.ItoIntegralExists.proof

/-- `ItoFormula`. -/
theorem QD.Final.ItoFormula : QD.ItoFormula.Stmt :=
  QD.ItoFormula.proof QD.Final.ItoIntegralExists

/-- `M2InverseClaim`. -/
theorem QD.Final.M2InverseClaim : QD.M2InverseClaim.Stmt :=
  QD.M2InverseClaim.proof QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- Lemma 6.1. -/
theorem QD.Final.M2Ito : QD.M2Ito.Stmt :=
  QD.M2Ito.proof QD.Final.Stability QD.Final.M2CovarianceClaim QD.Final.M2InverseClaim
    QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- `M1ContinuationClaim`. -/
theorem QD.Final.M1ContinuationClaim : QD.M1ContinuationClaim.Stmt :=
  QD.M1ContinuationClaim.proof

/-- `ExistResidualDrift`. -/
theorem QD.Final.ExistResidualDrift : QD.ExistResidualDrift.Stmt :=
  QD.ExistResidualDrift.proof

/-- Lemma 6.2. -/
theorem QD.Final.M2Continuation : QD.M2Continuation.Stmt :=
  QD.M2Continuation.proof QD.Final.M2Ito QD.Final.M1ContinuationClaim QD.Final.M2CovarianceClaim
    QD.Final.ExistResidualDrift QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- `M2DilationClaim`. -/
theorem QD.Final.M2DilationClaim : QD.M2DilationClaim.Stmt :=
  QD.M2DilationClaim.proof

/-- `SchattenInequalities`. -/
theorem QD.Final.SchattenInequalities : QD.SchattenInequalities.Stmt :=
  QD.SchattenInequalities.proof

/-- Lemma 6.4. -/
theorem QD.Final.M2Interp : QD.M2Interp.Stmt :=
  QD.M2Interp.proof QD.Final.SchattenInequalities

/-- `M2VarianceClaim`. -/
theorem QD.Final.M2VarianceClaim : QD.M2VarianceClaim.Stmt :=
  QD.M2VarianceClaim.proof QD.Final.M2Interp

/-- `SupermartingaleMaximal`. -/
theorem QD.Final.SupermartingaleMaximal : QD.SupermartingaleMaximal.Stmt :=
  QD.SupermartingaleMaximal.proof QD.Final.ItoIntegralExists

/-- Lemma 6.6. -/
theorem QD.Final.M2Maximal : QD.M2Maximal.Stmt :=
  QD.M2Maximal.proof QD.Final.M2DilationClaim QD.Final.M2VarianceClaim QD.Final.ItoFormula
    QD.Final.ItoIntegralExists QD.Final.SupermartingaleMaximal

/-- `MscEquationClaim`. -/
theorem QD.Final.MscEquationClaim : QD.MscEquationClaim.Stmt :=
  QD.MscEquationClaim.proof

/-- `M2GapClaim`. -/
theorem QD.Final.M2GapClaim : QD.M2GapClaim.Stmt :=
  QD.M2GapClaim.proof QD.Final.MscEquationClaim

/-- `SPsdClaim`. -/
theorem QD.Final.SPsdClaim : QD.SPsdClaim.Stmt :=
  QD.SPsdClaim.proof

/-- Lemma 6.5. -/
theorem QD.Final.M2Bracket : QD.M2Bracket.Stmt :=
  QD.M2Bracket.proof QD.Final.M2CovarianceClaim QD.Final.M2GapClaim QD.Final.SPsdClaim
    QD.Final.MscEquationClaim

/-- `WalkScalarClaim`. -/
theorem QD.Final.WalkScalarClaim : QD.WalkScalarClaim.Stmt :=
  QD.WalkScalarClaim.proof QD.Final.MscEquationClaim

/-- Lemma 7.2. -/
theorem QD.Final.M3Ward : QD.M3Ward.Stmt :=
  QD.M3Ward.proof QD.Final.M1Inverse QD.Final.M1Ward QD.Final.Stability QD.Final.WalkScalarClaim

/-- Lemma 7.3. -/
theorem QD.Final.M3Trace : QD.M3Trace.Stmt :=
  QD.M3Trace.proof QD.Final.M2Bracket QD.Final.M2Ito QD.Final.M3Ward QD.Final.M2CovarianceClaim

/-- Lemma 7.5. -/
theorem QD.Final.M3Drift : QD.M3Drift.Stmt :=
  QD.M3Drift.proof QD.Final.M2Ito QD.Final.M3Trace QD.Final.M3Ward

/-- `M3HdruleClaim`. -/
theorem QD.Final.M3HdruleClaim : QD.M3HdruleClaim.Stmt :=
  QD.M3HdruleClaim.proof

/-- `M4BasicconsClaim`. -/
theorem QD.Final.M4BasicconsClaim : QD.M4BasicconsClaim.Stmt :=
  QD.M4BasicconsClaim.proof

/-- Lemma 8.12. -/
theorem QD.Final.Ward : QD.Ward.Stmt :=
  QD.Ward.proof QD.Final.M3HdruleClaim QD.Final.M4BasicconsClaim

/-- `M4FamiliesClaim`. -/
theorem QD.Final.M4FamiliesClaim : QD.M4FamiliesClaim.Stmt :=
  QD.M4FamiliesClaim.proof

/-- `M4FourthparamClaim`. -/
theorem QD.Final.M4FourthparamClaim : QD.M4FourthparamClaim.Stmt :=
  QD.M4FourthparamClaim.proof

/-- Lemma 8.13. -/
theorem QD.Final.M4Columns : QD.M4Columns.Stmt :=
  QD.M4Columns.proof QD.Final.Ward QD.Final.M3HdruleClaim QD.Final.M4BasicconsClaim
    QD.Final.M4FamiliesClaim QD.Final.M4FourthparamClaim

/-- `ExistNNRange`. -/
theorem QD.Final.ExistNNRange : QD.ExistNNRange.Stmt :=
  QD.ExistNNRange.proof

/-- Lemma 6.14. -/
theorem QD.Final.M2Inverses : QD.M2Inverses.Stmt :=
  QD.M2Inverses.proof QD.Final.ExistNNRange

/-- `M4RankClaim`. -/
theorem QD.Final.M4RankClaim : QD.M4RankClaim.Stmt :=
  QD.M4RankClaim.proof

/-- Lemma 8.15. -/
theorem QD.Final.Operator : QD.Operator.Stmt :=
  QD.Operator.proof QD.Final.M2Interp QD.Final.M2Inverses QD.Final.Ward QD.Final.M3HdruleClaim
    QD.Final.M4BasicconsClaim QD.Final.M4FamiliesClaim QD.Final.M4RankClaim
    QD.Final.SchattenInequalities

/-- Lemma 8.14. -/
theorem QD.Final.Weighted : QD.Weighted.Stmt :=
  QD.Weighted.proof QD.Final.M4Columns QD.Final.Ward QD.Final.M4FamiliesClaim

/-- Proposition 8.8. -/
theorem QD.Final.Orbitalbounds : QD.Orbitalbounds.Stmt :=
  QD.Orbitalbounds.proof QD.Final.M4Columns QD.Final.Operator QD.Final.Ward QD.Final.Weighted
    QD.Final.M4BasicconsClaim QD.Final.M4FourthparamClaim

/-- `M4DriftClaim`. -/
theorem QD.Final.M4DriftClaim : QD.M4DriftClaim.Stmt :=
  QD.M4DriftClaim.proof QD.Final.M3Drift

/-- Lemma 11.4. -/
theorem QD.Final.ContinuationCoefficients : QD.ContinuationCoefficients.Stmt :=
  QD.ContinuationCoefficients.proof QD.Final.M1Inverse QD.Final.M2Bracket QD.Final.M2Ito
    QD.Final.M3Drift QD.Final.M3Ward QD.Final.Orbitalbounds QD.Final.M4DriftClaim
    QD.Final.ExistResidualDrift

/-- `ResidualClaim`. -/
theorem QD.Final.ResidualClaim : QD.ResidualClaim.Stmt :=
  QD.ResidualClaim.proof

/-- `WardPairClaim`. -/
theorem QD.Final.WardPairClaim : QD.WardPairClaim.Stmt :=
  QD.WardPairClaim.proof QD.Final.MscEquationClaim

/-- Lemma 5.8. -/
theorem QD.Final.M1Sums : QD.M1Sums.Stmt :=
  QD.M1Sums.proof QD.Final.ResidualClaim QD.Final.WalkScalarClaim QD.Final.WardPairClaim

/-- `M7aExpConjClaim`. -/
theorem QD.Final.M7aExpConjClaim : QD.M7aExpConjClaim.Stmt :=
  QD.M7aExpConjClaim.proof

/-- `M7aInversesClaim`. -/
theorem QD.Final.M7aInversesClaim : QD.M7aInversesClaim.Stmt :=
  QD.M7aInversesClaim.proof

/-- Lemma 11.3. -/
theorem QD.Final.ContinuationLocal : QD.ContinuationLocal.Stmt :=
  QD.ContinuationLocal.proof QD.Final.M1Sums QD.Final.M2Ito QD.Final.Stability
    QD.Final.M7aExpConjClaim QD.Final.M7aInversesClaim QD.Final.ExistResidualDrift
    QD.Final.ResidualClaim

/-- `M2AnchorFactsClaim`. -/
theorem QD.Final.M2AnchorFactsClaim : QD.M2AnchorFactsClaim.Stmt :=
  QD.M2AnchorFactsClaim.proof

/-- Proposition 6.10. -/
theorem QD.Final.M2Localization : QD.M2Localization.Stmt :=
  QD.M2Localization.proof QD.Final.M2Boxes QD.Final.M2AnchorFactsClaim

/-- `FormsFactsClaim`. -/
theorem QD.Final.FormsFactsClaim : QD.FormsFactsClaim.Stmt :=
  QD.FormsFactsClaim.proof

/-- Lemma 5.11. -/
theorem QD.Final.M1Variational : QD.M1Variational.Stmt :=
  QD.M1Variational.proof QD.Final.FormsFactsClaim

/-- Lemma 5.13. -/
theorem QD.Final.M1Recover : QD.M1Recover.Stmt :=
  QD.M1Recover.proof QD.Final.M1Variational

/-- Lemma 7.6. -/
theorem QD.Final.M3Products : QD.M3Products.Stmt :=
  QD.M3Products.proof QD.Final.M3Ward

/-- Lemma 7.7. -/
theorem QD.Final.M3Noise : QD.M3Noise.Stmt :=
  QD.M3Noise.proof QD.Final.M2Bracket QD.Final.M2Continuation QD.Final.M3Products
    QD.Final.M2CovarianceClaim

/-- Lemma 7.8. -/
theorem QD.Final.M3Residual : QD.M3Residual.Stmt :=
  QD.M3Residual.proof QD.Final.M2Continuation QD.Final.M2Ito QD.Final.M3Drift QD.Final.M3Noise
    QD.Final.M3Products QD.Final.M3Trace QD.Final.M3Ward QD.Final.ExistResidualDrift

/-- `M2NetsClaim`. -/
theorem QD.Final.M2NetsClaim : QD.M2NetsClaim.Stmt :=
  QD.M2NetsClaim.proof

/-- Proposition 7.1. -/
theorem QD.Final.Increments : QD.Increments.Stmt :=
  QD.Increments.proof QD.Final.M1Recover QD.Final.M2Continuation QD.Final.M2Ito QD.Final.M2Maximal
    QD.Final.M3Drift QD.Final.M3Noise QD.Final.M3Residual QD.Final.M3Trace QD.Final.M3Ward
    QD.Final.Stability QD.Final.M2NetsClaim QD.Final.ItoIntegralExists

/-- `M3DistanceboundClaim`. -/
theorem QD.Final.M3DistanceboundClaim : QD.M3DistanceboundClaim.Stmt :=
  QD.M3DistanceboundClaim.proof

/-- `M7aFourierCutoffClaim`. -/
theorem QD.Final.M7aFourierCutoffClaim : QD.M7aFourierCutoffClaim.Stmt :=
  QD.M7aFourierCutoffClaim.proof

/-- `AugmentBrownian`. -/
theorem QD.Final.AugmentBrownian : QD.AugmentBrownian.Stmt :=
  QD.AugmentBrownian.proof

/-- `ExitStopping`. -/
theorem QD.Final.ExitStopping : QD.ExitStopping.Stmt :=
  QD.ExitStopping.proof

/-- `BrownianRightCont`. -/
theorem QD.Final.BrownianRightCont : QD.BrownianRightCont.Stmt :=
  QD.BrownianRightCont.proof

/-- Proposition 11.5. -/
theorem QD.Final.FContinuation : QD.FContinuation.Stmt :=
  QD.FContinuation.proof QD.Final.M1Path QD.Final.M2Boxes QD.Final.M2Continuation QD.Final.M2Ito
    QD.Final.M2Maximal QD.Final.ContinuationCoefficients QD.Final.ContinuationLocal
    QD.Final.M2Localization QD.Final.Increments QD.Final.Orbitalbounds QD.Final.Stability
    QD.Final.M3DistanceboundClaim QD.Final.M7aFourierCutoffClaim QD.Final.M7aInversesClaim
    QD.Final.AugmentBrownian QD.Final.ExitStopping QD.Final.WardPairClaim QD.Final.BrownianRightCont
    QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- Lemma 5.10. -/
theorem QD.Final.M1Segment : QD.M1Segment.Stmt :=
  QD.M1Segment.proof QD.Final.WalkScalarClaim

/-- `EnergyFormClaim`. -/
theorem QD.Final.EnergyFormClaim : QD.EnergyFormClaim.Stmt :=
  QD.EnergyFormClaim.proof

/-- `ExistDampedMoment`. -/
theorem QD.Final.ExistDampedMoment : QD.ExistDampedMoment.Stmt :=
  QD.ExistDampedMoment.proof QD.Final.ItoIntegralExists

/-- Proposition 5.9. -/
theorem QD.Final.Continuation : QD.Continuation.Stmt :=
  QD.Continuation.proof QD.Final.M1Segment QD.Final.M1ContinuationClaim QD.Final.EnergyFormClaim
    QD.Final.ExistDampedMoment QD.Final.ExitStopping QD.Final.MscEquationClaim
    QD.Final.WalkScalarClaim QD.Final.WardPairClaim

/-- `FormsCompareClaim`. -/
theorem QD.Final.FormsCompareClaim : QD.FormsCompareClaim.Stmt :=
  QD.FormsCompareClaim.proof

/-- Corollary 5.12. -/
theorem QD.Final.M1RealChain : QD.M1RealChain.Stmt :=
  QD.M1RealChain.proof QD.Final.M1Variational QD.Final.Continuation QD.Final.M1ContinuationClaim
    QD.Final.FormsCompareClaim

/-- `MixedReferenceClaim`. -/
theorem QD.Final.MixedReferenceClaim : QD.MixedReferenceClaim.Stmt :=
  QD.MixedReferenceClaim.proof

/-- Lemma 5.17. -/
theorem QD.Final.M1Exit : QD.M1Exit.Stmt :=
  QD.M1Exit.proof QD.Final.M1Recover QD.Final.MixedReferenceClaim QD.Final.WalkScalarClaim
    QD.Final.WardPairClaim

/-- Lemma 5.14. -/
theorem QD.Final.M1Two : QD.M1Two.Stmt :=
  QD.M1Two.proof QD.Final.M1Recover QD.Final.M1Segment QD.Final.M1Variational
    QD.Final.Continuation QD.Final.FormsCompareClaim

/-- `DelmotteHeatKernel`. -/
theorem QD.Final.DelmotteHeatKernel : QD.DelmotteHeatKernel.Stmt :=
  QD.DelmotteHeatKernel.proof

/-- Lemma 5.5. -/
theorem QD.Final.M1Walk : QD.M1Walk.Stmt :=
  QD.M1Walk.proof QD.Final.SPsdClaim QD.Final.MscEquationClaim QD.Final.WalkScalarClaim
    QD.Final.DelmotteHeatKernel

/-- Lemma 7.11. -/
theorem QD.Final.M3Separated : QD.M3Separated.Stmt :=
  QD.M3Separated.proof QD.Final.M1Walk QD.Final.M2Interp

/-- `M2DampingClaim`. -/
theorem QD.Final.M2DampingClaim : QD.M2DampingClaim.Stmt :=
  QD.M2DampingClaim.proof QD.Final.ItoFormula

/-- Lemma 7.12. -/
theorem QD.Final.M3Moment : QD.M3Moment.Stmt :=
  QD.M3Moment.proof QD.Final.M2Continuation QD.Final.M2Interp QD.Final.M3Separated
    QD.Final.M2DampingClaim QD.Final.ExistDampedMoment QD.Final.ExitStopping
    QD.Final.WalkScalarClaim QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- `M7aBlockNetsClaim`. -/
theorem QD.Final.M7aBlockNetsClaim : QD.M7aBlockNetsClaim.Stmt :=
  QD.M7aBlockNetsClaim.proof

/-- Lemma 11.2. -/
theorem QD.Final.ContinuationInitial : QD.ContinuationInitial.Stmt :=
  QD.ContinuationInitial.proof QD.Final.Stability QD.Final.M4RankClaim QD.Final.M7aBlockNetsClaim
    QD.Final.M7aExpConjClaim QD.Final.M7aFourierCutoffClaim

/-- `ItoIsometry`. -/
theorem QD.Final.ItoIsometry : QD.ItoIsometry.Stmt :=
  QD.ItoIsometry.proof QD.Final.ItoIntegralExists

/-- Lemma 6.7. -/
theorem QD.Final.M2Schatten : QD.M2Schatten.Stmt :=
  QD.M2Schatten.proof QD.Final.M2DilationClaim QD.Final.SchattenInequalities QD.Final.ItoFormula
    QD.Final.ItoIntegralExists QD.Final.ItoIsometry

/-- Lemma 8.16. -/
theorem QD.Final.M4Coefficients : QD.M4Coefficients.Stmt :=
  QD.M4Coefficients.proof QD.Final.M3HdruleClaim QD.Final.M4FamiliesClaim

/-- `M4InputsClaim`. -/
theorem QD.Final.M4InputsClaim : QD.M4InputsClaim.Stmt :=
  QD.M4InputsClaim.proof QD.Final.M1Walk QD.Final.M2GapClaim QD.Final.ItoFormula

/-- `M4RatesClaim`. -/
theorem QD.Final.M4RatesClaim : QD.M4RatesClaim.Stmt :=
  QD.M4RatesClaim.proof QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- Lemma 8.20. -/
theorem QD.Final.Block : QD.Block.Stmt :=
  QD.Block.proof QD.Final.M2Bracket QD.Final.M2Ito QD.Final.M3Drift QD.Final.M4Coefficients
    QD.Final.M4Columns QD.Final.Orbitalbounds QD.Final.M4DriftClaim QD.Final.M4FourthparamClaim
    QD.Final.M4InputsClaim QD.Final.M4RatesClaim

/-- Lemma 8.17. -/
theorem QD.Final.Fourth : QD.Fourth.Stmt :=
  QD.Fourth.proof QD.Final.M1Walk QD.Final.M2Bracket QD.Final.M2Ito QD.Final.M3Drift
    QD.Final.M4Coefficients QD.Final.Operator QD.Final.Ward QD.Final.Orbitalbounds
    QD.Final.M4BasicconsClaim QD.Final.M4DriftClaim QD.Final.M4FourthparamClaim
    QD.Final.M4InputsClaim QD.Final.M4RatesClaim QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- `M4WjClaim`. -/
theorem QD.Final.M4WjClaim : QD.M4WjClaim.Stmt :=
  QD.M4WjClaim.proof QD.Final.M4Columns QD.Final.Weighted

/-- `M4PsiClaim`. -/
theorem QD.Final.M4PsiClaim : QD.M4PsiClaim.Stmt :=
  QD.M4PsiClaim.proof QD.Final.Orbitalbounds QD.Final.M4WjClaim

/-- `M4SeparatedClaim`. -/
theorem QD.Final.M4SeparatedClaim : QD.M4SeparatedClaim.Stmt :=
  QD.M4SeparatedClaim.proof QD.Final.M3Separated

/-- Lemma 8.19. -/
theorem QD.Final.Column : QD.Column.Stmt :=
  QD.Column.proof QD.Final.M2Bracket QD.Final.M3Drift QD.Final.M3Separated QD.Final.M4Coefficients
    QD.Final.M4Columns QD.Final.Fourth QD.Final.Ward QD.Final.Weighted QD.Final.Orbitalbounds
    QD.Final.M4PsiClaim QD.Final.M4BasicconsClaim QD.Final.M4DriftClaim QD.Final.M4FourthparamClaim
    QD.Final.M4InputsClaim QD.Final.M4RatesClaim QD.Final.M4SeparatedClaim QD.Final.M4WjClaim
    QD.Final.ItoFormula

/-- Lemma 8.18. -/
theorem QD.Final.Schatten : QD.Schatten.Stmt :=
  QD.Schatten.proof QD.Final.M2Bracket QD.Final.M2Ito QD.Final.M2Schatten QD.Final.M3Drift
    QD.Final.M4Coefficients QD.Final.M4Columns QD.Final.Operator QD.Final.Weighted
    QD.Final.Orbitalbounds QD.Final.M4DriftClaim QD.Final.M4InputsClaim QD.Final.M4RankClaim
    QD.Final.M4RatesClaim QD.Final.M4WjClaim QD.Final.SchattenInequalities QD.Final.ItoFormula

/-- Proposition 8.11. -/
theorem QD.Final.Persist : QD.Persist.Stmt :=
  QD.Persist.proof QD.Final.M2Ito QD.Final.M2Maximal QD.Final.M2Schatten QD.Final.Block
    QD.Final.Column QD.Final.Fourth QD.Final.Schatten QD.Final.Stability QD.Final.M2DampingClaim
    QD.Final.M2NetsClaim QD.Final.M4InputsClaim QD.Final.M4RatesClaim QD.Final.ExitStopping
    QD.Final.SchattenInequalities QD.Final.BrownianRightCont QD.Final.ItoFormula
    QD.Final.ItoIntegralExists QD.Final.SupermartingaleMaximal

/-- `M3MomentconsClaim`. -/
theorem QD.Final.M3MomentconsClaim : QD.M3MomentconsClaim.Stmt :=
  QD.M3MomentconsClaim.proof QD.Final.M2Interp QD.Final.M3Moment QD.Final.M3Separated
    QD.Final.ExistDampedMoment QD.Final.ExitStopping QD.Final.WalkScalarClaim

/-- Proposition 11.1. -/
theorem QD.Final.Propagation : QD.Propagation.Stmt :=
  QD.Propagation.proof QD.Final.M1RealChain QD.Final.M1Exit QD.Final.M1Inverse QD.Final.M1Recover
    QD.Final.M1Two QD.Final.M2Continuation QD.Final.M2Ito QD.Final.M3Moment
    QD.Final.ContinuationInitial QD.Final.FContinuation QD.Final.Continuation QD.Final.Persist
    QD.Final.Stability QD.Final.M1ContinuationClaim QD.Final.M3MomentconsClaim
    QD.Final.AugmentBrownian QD.Final.ExistDampedMoment QD.Final.ExitStopping QD.Final.WardPairClaim
    QD.Final.BrownianRightCont QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- Proposition 11.6. -/
theorem QD.Final.Longprofile : QD.Longprofile.Stmt :=
  QD.Longprofile.proof QD.Final.FContinuation QD.Final.Propagation

/-- `M7bTraceEndsClaim`. -/
theorem QD.Final.M7bTraceEndsClaim : QD.M7bTraceEndsClaim.Stmt :=
  QD.M7bTraceEndsClaim.proof

/-- Proposition 12.1. -/
theorem QD.Final.Paramchange : QD.Paramchange.Stmt :=
  QD.Paramchange.proof QD.Final.Stability QD.Final.M7bTraceEndsClaim

/-- `M9ErrorboundsClaim`. -/
theorem QD.Final.M9ErrorboundsClaim : QD.M9ErrorboundsClaim.Stmt :=
  QD.M9ErrorboundsClaim.proof

/-- `PolyinverseClaim`. -/
theorem QD.Final.PolyinverseClaim : QD.PolyinverseClaim.Stmt :=
  QD.PolyinverseClaim.proof

/-- Lemma 14.10. -/
theorem QD.Final.M9Locality : QD.M9Locality.Stmt :=
  QD.M9Locality.proof QD.Final.Stability QD.Final.M7aExpConjClaim QD.Final.PolyinverseClaim

/-- Lemma 5.7. -/
theorem QD.Final.M1Majorization : QD.M1Majorization.Stmt :=
  QD.M1Majorization.proof QD.Final.M1Ward QD.Final.Stability QD.Final.M1ContinuationClaim
    QD.Final.WardPairClaim

/-- Lemma 14.11. -/
theorem QD.Final.M9Energy : QD.M9Energy.Stmt :=
  QD.M9Energy.proof QD.Final.M1Variational QD.Final.M9Locality

/-- Lemma 14.12. -/
theorem QD.Final.M9Smoothing : QD.M9Smoothing.Stmt :=
  QD.M9Smoothing.proof QD.Final.M1Majorization QD.Final.M1Variational QD.Final.M9Energy
    QD.Final.M9Locality QD.Final.Stability

/-- Lemma 5.15. -/
theorem QD.Final.M1Grid : QD.M1Grid.Stmt :=
  QD.M1Grid.proof QD.Final.M1Walk

/-- `M6FfChClaim`. -/
theorem QD.Final.M6FfChClaim : QD.M6FfChClaim.Stmt :=
  QD.M6FfChClaim.proof

/-- Lemma 10.4. -/
theorem QD.Final.M6Profiles : QD.M6Profiles.Stmt :=
  QD.M6Profiles.proof QD.Final.M6FfChClaim

/-- `M6MonotoneClaim`. -/
theorem QD.Final.M6MonotoneClaim : QD.M6MonotoneClaim.Stmt :=
  QD.M6MonotoneClaim.proof

/-- `M6PoleLevelClaim`. -/
theorem QD.Final.M6PoleLevelClaim : QD.M6PoleLevelClaim.Stmt :=
  QD.M6PoleLevelClaim.proof

/-- `M6ToStopClaim`. -/
theorem QD.Final.M6ToStopClaim : QD.M6ToStopClaim.Stmt :=
  QD.M6ToStopClaim.proof QD.Final.M6Profiles QD.Final.Stability QD.Final.BrownianRightCont

/-- Lemma 10.5. -/
theorem QD.Final.M6Group : QD.M6Group.Stmt :=
  QD.M6Group.proof QD.Final.M2Ito QD.Final.M6Profiles QD.Final.Stability QD.Final.M6MonotoneClaim
    QD.Final.M6PoleLevelClaim QD.Final.M6ToStopClaim QD.Final.ItoFormula

/-- Lemma 10.8. -/
theorem QD.Final.M6Bracket : QD.M6Bracket.Stmt :=
  QD.M6Bracket.proof QD.Final.M2Bracket QD.Final.M2Ito QD.Final.M6Group QD.Final.M6Profiles
    QD.Final.Stability QD.Final.M6MonotoneClaim QD.Final.M6PoleLevelClaim QD.Final.M6ToStopClaim
    QD.Final.SchattenInequalities

/-- `M6MaximumClaim`. -/
theorem QD.Final.M6MaximumClaim : QD.M6MaximumClaim.Stmt :=
  QD.M6MaximumClaim.proof QD.Final.M2Maximal

/-- `M6NearClaim`. -/
theorem QD.Final.M6NearClaim : QD.M6NearClaim.Stmt :=
  QD.M6NearClaim.proof

/-- Lemma 10.9. -/
theorem QD.Final.M6Moment : QD.M6Moment.Stmt :=
  QD.M6Moment.proof QD.Final.M2Ito QD.Final.M2Maximal QD.Final.M2Schatten QD.Final.M6Bracket
    QD.Final.M6Profiles QD.Final.M6MaximumClaim QD.Final.M6NearClaim QD.Final.M6ToStopClaim
    QD.Final.ExitStopping QD.Final.SchattenInequalities QD.Final.BrownianRightCont
    QD.Final.ItoFormula

/-- Lemma 10.10. -/
theorem QD.Final.M6Pole : QD.M6Pole.Stmt :=
  QD.M6Pole.proof QD.Final.M2Ito QD.Final.M2Maximal QD.Final.M6Bracket QD.Final.M6Profiles
    QD.Final.M6FfChClaim QD.Final.M6MaximumClaim QD.Final.M6NearClaim QD.Final.M6PoleLevelClaim
    QD.Final.M6ToStopClaim QD.Final.ExitStopping QD.Final.BrownianRightCont QD.Final.ItoFormula

/-- `M6EntriesClaim`. -/
theorem QD.Final.M6EntriesClaim : QD.M6EntriesClaim.Stmt :=
  QD.M6EntriesClaim.proof QD.Final.M6Group QD.Final.M6Profiles

/-- `M6TraceClaim`. -/
theorem QD.Final.M6TraceClaim : QD.M6TraceClaim.Stmt :=
  QD.M6TraceClaim.proof QD.Final.M2Ito QD.Final.M6EntriesClaim QD.Final.M6MaximumClaim
    QD.Final.M6ToStopClaim QD.Final.ExitStopping QD.Final.BrownianRightCont

/-- Lemma 10.6. -/
theorem QD.Final.M6Repeated : QD.M6Repeated.Stmt :=
  QD.M6Repeated.proof QD.Final.M2Continuation QD.Final.M2Ito QD.Final.M2Maximal QD.Final.M6Group
    QD.Final.M6Profiles QD.Final.M6EntriesClaim QD.Final.M6MaximumClaim QD.Final.M6ToStopClaim
    QD.Final.M6TraceClaim QD.Final.ExitStopping QD.Final.BrownianRightCont QD.Final.ItoFormula

/-- `DelmotteOscillation`. -/
theorem QD.Final.DelmotteOscillation : QD.DelmotteOscillation.Stmt :=
  QD.DelmotteOscillation.proof

/-- Lemma 5.6. -/
theorem QD.Final.M1Oscillation : QD.M1Oscillation.Stmt :=
  QD.M1Oscillation.proof QD.Final.M1Walk QD.Final.DelmotteHeatKernel QD.Final.DelmotteOscillation

/-- `M6RefboundClaim`. -/
theorem QD.Final.M6RefboundClaim : QD.M6RefboundClaim.Stmt :=
  QD.M6RefboundClaim.proof QD.Final.M1Walk QD.Final.WalkScalarClaim

/-- Lemma 10.11. -/
theorem QD.Final.M6Rows : QD.M6Rows.Stmt :=
  QD.M6Rows.proof QD.Final.M1Oscillation QD.Final.M6Profiles QD.Final.M6Repeated
    QD.Final.Continuation QD.Final.Stability QD.Final.M6RefboundClaim QD.Final.M6ToStopClaim
    QD.Final.ResidualClaim

/-- `CauchyInterlacing`. -/
theorem QD.Final.CauchyInterlacing : QD.CauchyInterlacing.Stmt :=
  QD.CauchyInterlacing.proof

/-- Lemma 9.11. -/
theorem QD.Final.M5Deletion : QD.M5Deletion.Stmt :=
  QD.M5Deletion.proof QD.Final.CauchyInterlacing

/-- `CarberyWright`. -/
theorem QD.Final.CarberyWright : QD.CarberyWright.Stmt :=
  QD.CarberyWright.proof

/-- Lemma 9.6. -/
theorem QD.Final.M5Groups : QD.M5Groups.Stmt :=
  QD.M5Groups.proof QD.Final.CarberyWright

/-- `HermiteOrthogonality`. -/
theorem QD.Final.HermiteOrthogonality : QD.HermiteOrthogonality.Stmt :=
  QD.HermiteOrthogonality.proof

/-- Lemma 9.7. -/
theorem QD.Final.M5Polynomial : QD.M5Polynomial.Stmt :=
  QD.M5Polynomial.proof QD.Final.M5Groups QD.Final.HermiteOrthogonality
