module

public import QD.Final.Nodes1
public import QD.Proofs.BoundaryAsClaim
public import QD.Proofs.Box
public import QD.Proofs.BrownianFamilyExists
public import QD.Proofs.CauchyBinet
public import QD.Proofs.Count
public import QD.Proofs.Everylength
public import QD.Proofs.ExistAuxPartitions
public import QD.Proofs.ExistHamLaw
public import QD.Proofs.ExistMollifier
public import QD.Proofs.ExistSquareCutoff
public import QD.Proofs.ExteriorPowerFormula
public import QD.Proofs.FollmerDrift
public import QD.Proofs.GPairs
public import QD.Proofs.GaussianIsoperimetry
public import QD.Proofs.Induction
public import QD.Proofs.Initial
public import QD.Proofs.Inputchange
public import QD.Proofs.M10Finite
public import QD.Proofs.M10Strip
public import QD.Proofs.M1FloorClaim
public import QD.Proofs.M1NormsClaim
public import QD.Proofs.M1TransfersumsClaim
public import QD.Proofs.M2Agreement
public import QD.Proofs.M2Cancellation
public import QD.Proofs.M2Cells
public import QD.Proofs.M2Derivatives
public import QD.Proofs.M2Entries
public import QD.Proofs.M2Locality
public import QD.Proofs.M2Mesh
public import QD.Proofs.M2Range
public import QD.Proofs.M2SplitClaim
public import QD.Proofs.M3BoxaltClaim
public import QD.Proofs.M3Cutoff
public import QD.Proofs.M3LocderivClaim
public import QD.Proofs.M3RelincrementClaim
public import QD.Proofs.M5BallClaim
public import QD.Proofs.M5Block
public import QD.Proofs.M5ChoicesClaim
public import QD.Proofs.M5Clipping
public import QD.Proofs.M5Directions
public import QD.Proofs.M5FreshClaim
public import QD.Proofs.M5GaussianClaim
public import QD.Proofs.M5ImaginaryClaim
public import QD.Proofs.M5MatchingClaim
public import QD.Proofs.M5Minors
public import QD.Proofs.M5PositiveClaim
public import QD.Proofs.M5Prescribed
public import QD.Proofs.M5SumClaim
public import QD.Proofs.M5Triples
public import QD.Proofs.M6DistanceClaim
public import QD.Proofs.M6Relative
public import QD.Proofs.M7bEveryJ0Claim
public import QD.Proofs.M8AverageClaim
public import QD.Proofs.M8BasicClaim
public import QD.Proofs.M8Corner
public import QD.Proofs.M8CorrectionRuleClaim
public import QD.Proofs.M8DampingClaim
public import QD.Proofs.M8DetdampingClaim
public import QD.Proofs.M8Distances
public import QD.Proofs.M8DualClaim
public import QD.Proofs.M8Init
public import QD.Proofs.M8InitlawClaim
public import QD.Proofs.M8Insert
public import QD.Proofs.M8InterpClaim
public import QD.Proofs.M8Jacobian
public import QD.Proofs.M8Jump
public import QD.Proofs.M8LawClaim
public import QD.Proofs.M8MaxminorClaim
public import QD.Proofs.M8Minors
public import QD.Proofs.M8O11Claim
public import QD.Proofs.M8PersistClaim
public import QD.Proofs.M8RankClaim
public import QD.Proofs.M8Square
public import QD.Proofs.M8Tail
public import QD.Proofs.M8Transport
public import QD.Proofs.M8Weight
public import QD.Proofs.M8XjumpClaim
public import QD.Proofs.M9Base
public import QD.Proofs.M9BaseextraClaim
public import QD.Proofs.M9Cells
public import QD.Proofs.M9Change
public import QD.Proofs.M9ChangeformsClaim
public import QD.Proofs.M9Corrected
public import QD.Proofs.M9CountstepClaim
public import QD.Proofs.M9Directions
public import QD.Proofs.M9Earlier
public import QD.Proofs.M9EventClaim
public import QD.Proofs.M9Full
public import QD.Proofs.M9FullextraClaim
public import QD.Proofs.M9Imaginary
public import QD.Proofs.M9InductionstepClaim
public import QD.Proofs.M9Mixed
public import QD.Proofs.M9MultiplierClaim
public import QD.Proofs.M9NormalizedClaim
public import QD.Proofs.M9PrecedingClaim
public import QD.Proofs.M9ProfilefactorClaim
public import QD.Proofs.M9ProfileproductClaim
public import QD.Proofs.M9Realrelative
public import QD.Proofs.M9Relative
public import QD.Proofs.M9Removal
public import QD.Proofs.M9Selection
public import QD.Proofs.M9SelectionremarkClaim
public import QD.Proofs.M9Slopes
public import QD.Proofs.M9Start
public import QD.Proofs.M9SumsClaim
public import QD.Proofs.M9Symmetric
public import QD.Proofs.M9Tails
public import QD.Proofs.M9Transport
public import QD.Proofs.M9WalkClaim
public import QD.Proofs.Menger
public import QD.Proofs.Multiaffine
public import QD.Proofs.PBoundary
public import QD.Proofs.PCut
public import QD.Proofs.Paths
public import QD.Proofs.Products
public import QD.Proofs.Short
public import QD.Proofs.Twoheights
public import UnboundedSpectral.Proofs.BorelCalculusExists
public import UnboundedSpectral.Proofs.EssSelfAdjointCriterion
public import UnboundedSpectral.Proofs.SelfAdjointResolvent
public import UnboundedSpectral.Proofs.SymmetricClosure

/-!
# The composition of the proofs of the statements, part 2 of 3

Generated, in topological order: 121 statements, from `M5ImaginaryClaim` to
`UnboundedSpectral.BorelCalculusExists`.
Each theorem applies the proof of its statement to the theorems of its inputs: `X.proof` to
every declared input; for the six nodes whose unused input closes an induction cycle,
`X.proof_core` to the inputs it uses. See `QD.Final`.
-/

public section

/-- `M5ImaginaryClaim`. -/
theorem QD.Final.M5ImaginaryClaim : QD.M5ImaginaryClaim.Stmt :=
  QD.M5ImaginaryClaim.proof

/-- `CauchyBinet`. -/
theorem QD.Final.CauchyBinet : QD.CauchyBinet.Stmt :=
  QD.CauchyBinet.proof

/-- `ExteriorPowerFormula`. -/
theorem QD.Final.ExteriorPowerFormula : QD.ExteriorPowerFormula.Stmt :=
  QD.ExteriorPowerFormula.proof QD.Final.CauchyBinet

/-- Proposition 9.3. -/
theorem QD.Final.Products : QD.Products.Stmt :=
  QD.Products.proof QD.Final.M5ImaginaryClaim QD.Final.ExteriorPowerFormula

/-- `M5GaussianClaim`. -/
theorem QD.Final.M5GaussianClaim : QD.M5GaussianClaim.Stmt :=
  QD.M5GaussianClaim.proof

/-- `M5SumClaim`. -/
theorem QD.Final.M5SumClaim : QD.M5SumClaim.Stmt :=
  QD.M5SumClaim.proof QD.Final.ExteriorPowerFormula

/-- Lemma 9.8. -/
theorem QD.Final.M5Block : QD.M5Block.Stmt :=
  QD.M5Block.proof QD.Final.M5Groups QD.Final.M5Polynomial QD.Final.Products
    QD.Final.M5GaussianClaim QD.Final.M5SumClaim QD.Final.CauchyBinet

/-- Proposition 9.5. -/
theorem QD.Final.Multiaffine : QD.Multiaffine.Stmt :=
  QD.Multiaffine.proof

/-- `M5ChoicesClaim`. -/
theorem QD.Final.M5ChoicesClaim : QD.M5ChoicesClaim.Stmt :=
  QD.M5ChoicesClaim.proof QD.Final.CauchyBinet

/-- `M5MatchingClaim`. -/
theorem QD.Final.M5MatchingClaim : QD.M5MatchingClaim.Stmt :=
  QD.M5MatchingClaim.proof

/-- Proposition 9.1. -/
theorem QD.Final.M5Minors : QD.M5Minors.Stmt :=
  QD.M5Minors.proof QD.Final.M5Block QD.Final.M5Groups QD.Final.M5Polynomial QD.Final.Multiaffine
    QD.Final.Products QD.Final.M5ChoicesClaim QD.Final.M5GaussianClaim QD.Final.M5ImaginaryClaim
    QD.Final.M5MatchingClaim QD.Final.M5SumClaim

/-- `Menger`. -/
theorem QD.Final.Menger : QD.Menger.Stmt :=
  QD.Menger.proof

/-- Proposition 9.4. -/
theorem QD.Final.Paths : QD.Paths.Stmt :=
  QD.Paths.proof QD.Final.Menger

/-- `M5PositiveClaim`. -/
theorem QD.Final.M5PositiveClaim : QD.M5PositiveClaim.Stmt :=
  QD.M5PositiveClaim.proof QD.Final.Products QD.Final.M5ImaginaryClaim

/-- Lemma 9.10. -/
theorem QD.Final.M5Triples : QD.M5Triples.Stmt :=
  QD.M5Triples.proof QD.Final.M5Minors QD.Final.Paths QD.Final.Products QD.Final.M5PositiveClaim
    QD.Final.CauchyInterlacing

/-- `M5BallClaim`. -/
theorem QD.Final.M5BallClaim : QD.M5BallClaim.Stmt :=
  QD.M5BallClaim.proof

/-- Proposition 9.2. -/
theorem QD.Final.M5Directions : QD.M5Directions.Stmt :=
  QD.M5Directions.proof QD.Final.M5Deletion QD.Final.M5Triples QD.Final.M2NetsClaim
    QD.Final.M5BallClaim QD.Final.CauchyInterlacing

/-- Corollary 6.11. -/
theorem QD.Final.M2Entries : QD.M2Entries.Stmt :=
  QD.M2Entries.proof QD.Final.M2Localization QD.Final.M2AnchorFactsClaim QD.Final.M2FloorClaim
    QD.Final.EnergyFormClaim

/-- `M1TransfersumsClaim`. -/
theorem QD.Final.M1TransfersumsClaim : QD.M1TransfersumsClaim.Stmt :=
  QD.M1TransfersumsClaim.proof QD.Final.M1Sums

/-- Lemma 6.3. -/
theorem QD.Final.M2Cancellation : QD.M2Cancellation.Stmt :=
  QD.M2Cancellation.proof QD.Final.M1Sums QD.Final.M2Continuation QD.Final.M2Ito
    QD.Final.Stability QD.Final.M1TransfersumsClaim QD.Final.M2InverseClaim QD.Final.ResidualClaim
    QD.Final.ItoFormula

/-- Lemma 6.16. -/
theorem QD.Final.M2Derivatives : QD.M2Derivatives.Stmt :=
  QD.M2Derivatives.proof QD.Final.M1ContinuationClaim QD.Final.WardPairClaim

/-- Lemma 7.10. -/
theorem QD.Final.M2Locality : QD.M2Locality.Stmt :=
  QD.M2Locality.proof QD.Final.M2Continuation QD.Final.M2Inverses QD.Final.M2Ito
    QD.Final.ExistResidualDrift

/-- `M1NormsClaim`. -/
theorem QD.Final.M1NormsClaim : QD.M1NormsClaim.Stmt :=
  QD.M1NormsClaim.proof QD.Final.M1Walk QD.Final.WalkScalarClaim

/-- Lemma 6.15. -/
theorem QD.Final.M2Mesh : QD.M2Mesh.Stmt :=
  QD.M2Mesh.proof QD.Final.M1NormsClaim QD.Final.EnergyFormClaim

/-- `M1FloorClaim`. -/
theorem QD.Final.M1FloorClaim : QD.M1FloorClaim.Stmt :=
  QD.M1FloorClaim.proof QD.Final.WalkScalarClaim

/-- Lemma 10.7. -/
theorem QD.Final.M6Relative : QD.M6Relative.Stmt :=
  QD.M6Relative.proof QD.Final.M2Entries QD.Final.M1Sums QD.Final.M2Cancellation
    QD.Final.M2Continuation QD.Final.M2Derivatives QD.Final.M2Ito QD.Final.M2Locality
    QD.Final.M2Maximal QD.Final.M2Mesh QD.Final.M6Group QD.Final.M6Profiles QD.Final.Stability
    QD.Final.M1FloorClaim QD.Final.M1NormsClaim QD.Final.M6EntriesClaim QD.Final.M6MaximumClaim
    QD.Final.M6ToStopClaim QD.Final.M6TraceClaim QD.Final.M7aExpConjClaim QD.Final.ExitStopping
    QD.Final.WardPairClaim QD.Final.BrownianRightCont QD.Final.ItoFormula QD.Final.ItoIntegralExists

/-- `M6DistanceClaim`. -/
theorem QD.Final.M6DistanceClaim : QD.M6DistanceClaim.Stmt :=
  QD.M6DistanceClaim.proof QD.Final.M1RealChain QD.Final.M1Walk QD.Final.M2Interp
    QD.Final.M6Relative QD.Final.Continuation QD.Final.M6ToStopClaim QD.Final.M6TraceClaim

/-- Proposition 10.3 (`proof_core`: the inputs it uses). -/
theorem QD.Final.Initial : QD.Initial.Stmt :=
  QD.Initial.proof_core QD.Final.M6Moment QD.Final.M6Pole QD.Final.M6Profiles QD.Final.M6Repeated
    QD.Final.M6Rows QD.Final.M5Directions QD.Final.Stability QD.Final.M2NetsClaim
    QD.Final.M6DistanceClaim QD.Final.M6MaximumClaim QD.Final.M6MonotoneClaim
    QD.Final.M6PoleLevelClaim QD.Final.M6RefboundClaim QD.Final.M6ToStopClaim QD.Final.M6TraceClaim

/-- Proposition 10.1. -/
theorem QD.Final.Short : QD.Short.Stmt :=
  QD.Short.proof QD.Final.M1RealChain QD.Final.M1Walk QD.Final.M2Interp QD.Final.M2Ito
    QD.Final.M2Maximal QD.Final.M6Moment QD.Final.M6Pole QD.Final.M6Profiles QD.Final.M6Relative
    QD.Final.M6Repeated QD.Final.M6Rows QD.Final.M5Directions QD.Final.Continuation QD.Final.Initial
    QD.Final.Stability QD.Final.M6DistanceClaim QD.Final.M6MaximumClaim QD.Final.M6MonotoneClaim
    QD.Final.M6RefboundClaim QD.Final.M6ToStopClaim QD.Final.M6TraceClaim

/-- Proposition 12.4. -/
theorem QD.Final.Everylength : QD.Everylength.Stmt :=
  QD.Everylength.proof QD.Final.M1Exit QD.Final.M1Grid QD.Final.Initial QD.Final.Longprofile
    QD.Final.Propagation QD.Final.Short QD.Final.M7aBlockNetsClaim

/-- `M7bEveryJ0Claim`. -/
theorem QD.Final.M7bEveryJ0Claim : QD.M7bEveryJ0Claim.Stmt :=
  QD.M7bEveryJ0Claim.proof QD.Final.Everylength

/-- Lemma 14.21. -/
theorem QD.Final.M9Base : QD.M9Base.Stmt :=
  QD.M9Base.proof QD.Final.M1Recover QD.Final.M9Locality QD.Final.M9Smoothing QD.Final.Everylength
    QD.Final.Initial QD.Final.Longprofile QD.Final.Propagation QD.Final.M7bEveryJ0Claim

/-- `M9MultiplierClaim`. -/
theorem QD.Final.M9MultiplierClaim : QD.M9MultiplierClaim.Stmt :=
  QD.M9MultiplierClaim.proof

/-- `M9ProfileproductClaim`. -/
theorem QD.Final.M9ProfileproductClaim : QD.M9ProfileproductClaim.Stmt :=
  QD.M9ProfileproductClaim.proof

/-- `M9WalkClaim`. -/
theorem QD.Final.M9WalkClaim : QD.M9WalkClaim.Stmt :=
  QD.M9WalkClaim.proof QD.Final.M1Walk QD.Final.MscEquationClaim

/-- Lemma 14.19. -/
theorem QD.Final.M9Change : QD.M9Change.Stmt :=
  QD.M9Change.proof QD.Final.Endnorm QD.Final.M1Walk QD.Final.Paramchange QD.Final.Stability
    QD.Final.M9MultiplierClaim QD.Final.M9ProfileproductClaim QD.Final.M9WalkClaim

/-- Lemma 6.17. -/
theorem QD.Final.M2Agreement : QD.M2Agreement.Stmt :=
  QD.M2Agreement.proof QD.Final.M1Ward QD.Final.M2Inverses QD.Final.Stability

/-- Proposition 12.3. -/
theorem QD.Final.Inputchange : QD.Inputchange.Stmt :=
  QD.Inputchange.proof QD.Final.M1Recover QD.Final.M1Sums QD.Final.M1Two QD.Final.M2Boxes
    QD.Final.Stability QD.Final.M1TransfersumsClaim QD.Final.M2AnchorFactsClaim
    QD.Final.M7aFourierCutoffClaim QD.Final.M7bTraceEndsClaim QD.Final.FormsCompareClaim

/-- `GaussianIsoperimetry`. -/
theorem QD.Final.GaussianIsoperimetry : QD.GaussianIsoperimetry.Stmt :=
  QD.GaussianIsoperimetry.proof

/-- Lemma 14.6. -/
theorem QD.Final.M9Selection : QD.M9Selection.Stmt :=
  QD.M9Selection.proof QD.Final.Inputchange QD.Final.Propagation QD.Final.Stability
    QD.Final.GaussianIsoperimetry

/-- Lemma 14.16 (`proof_core`: the inputs it uses). -/
theorem QD.Final.M9Corrected : QD.M9Corrected.Stmt :=
  QD.M9Corrected.proof_core QD.Final.M1Grid QD.Final.M1Recover QD.Final.M9Selection
    QD.Final.M9Smoothing QD.Final.Longprofile QD.Final.Propagation

/-- Lemma 9.13. -/
theorem QD.Final.GPairs : QD.GPairs.Stmt :=
  QD.GPairs.proof QD.Final.M1Walk

/-- Lemma 14.3 (`proof_core`: the inputs it uses). -/
theorem QD.Final.M9Earlier : QD.M9Earlier.Stmt :=
  QD.M9Earlier.proof_core QD.Final.Endnorm QD.Final.Longprofile QD.Final.Paramchange

/-- `M9NormalizedClaim`. -/
theorem QD.Final.M9NormalizedClaim : QD.M9NormalizedClaim.Stmt :=
  QD.M9NormalizedClaim.proof QD.Final.WalkScalarClaim

/-- `M9PrecedingClaim`. -/
theorem QD.Final.M9PrecedingClaim : QD.M9PrecedingClaim.Stmt :=
  QD.M9PrecedingClaim.proof

/-- Lemma 14.5. -/
theorem QD.Final.M9Cells : QD.M9Cells.Stmt :=
  QD.M9Cells.proof QD.Final.GPairs QD.Final.M9Earlier QD.Final.Initial QD.Final.Longprofile
    QD.Final.Short QD.Final.M7aBlockNetsClaim QD.Final.M9NormalizedClaim QD.Final.M9PrecedingClaim

/-- Lemma 9.12. -/
theorem QD.Final.M5Clipping : QD.M5Clipping.Stmt :=
  QD.M5Clipping.proof

/-- Corollary 12.2. -/
theorem QD.Final.Twoheights : QD.Twoheights.Stmt :=
  QD.Twoheights.proof QD.Final.ContinuationCoefficients QD.Final.Longprofile QD.Final.Paramchange
    QD.Final.Propagation QD.Final.Stability

/-- `M5FreshClaim`. -/
theorem QD.Final.M5FreshClaim : QD.M5FreshClaim.Stmt :=
  QD.M5FreshClaim.proof QD.Final.M5ImaginaryClaim

/-- `M9SelectionremarkClaim`. -/
theorem QD.Final.M9SelectionremarkClaim : QD.M9SelectionremarkClaim.Stmt :=
  QD.M9SelectionremarkClaim.proof

/-- Lemma 14.7. -/
theorem QD.Final.M9Imaginary : QD.M9Imaginary.Stmt :=
  QD.M9Imaginary.proof QD.Final.Twoheights QD.Final.M9Selection QD.Final.Longprofile
    QD.Final.Multiaffine QD.Final.Propagation QD.Final.M5FreshClaim QD.Final.M9SelectionremarkClaim
    QD.Final.ExteriorPowerFormula

/-- Lemma 7.13. -/
theorem QD.Final.M3Cutoff : QD.M3Cutoff.Stmt :=
  QD.M3Cutoff.proof QD.Final.M2Interp QD.Final.M2Maximal QD.Final.M3Noise QD.Final.M3Residual
    QD.Final.M3Ward QD.Final.M7aFourierCutoffClaim QD.Final.ExistDampedMoment QD.Final.ExitStopping
    QD.Final.ExistResidualDrift QD.Final.ItoIntegralExists

/-- (13.21). -/
theorem QD.Final.M8DampingClaim : QD.M8DampingClaim.Stmt :=
  QD.M8DampingClaim.proof QD.Final.M2Interp QD.Final.M2Ito QD.Final.M3Cutoff QD.Final.M3Moment
    QD.Final.M3Separated QD.Final.M2Localization QD.Final.Increments QD.Final.Orbitalbounds
    QD.Final.Stability QD.Final.AugmentBrownian QD.Final.ExistDampedMoment QD.Final.ExitStopping
    QD.Final.BrownianRightCont QD.Final.ItoFormula QD.Final.ItoIntegralExists
    QD.Final.SupermartingaleMaximal

/-- `M2SplitClaim`. -/
theorem QD.Final.M2SplitClaim : QD.M2SplitClaim.Stmt :=
  QD.M2SplitClaim.proof

/-- `M8AverageClaim`. -/
theorem QD.Final.M8AverageClaim : QD.M8AverageClaim.Stmt :=
  QD.M8AverageClaim.proof

/-- Lemma 13.6. -/
theorem QD.Final.M8Insert : QD.M8Insert.Stmt :=
  QD.M8Insert.proof QD.Final.M4Coefficients QD.Final.Orbitalbounds QD.Final.M2SplitClaim
    QD.Final.M8AverageClaim

/-- `M8BasicClaim`. -/
theorem QD.Final.M8BasicClaim : QD.M8BasicClaim.Stmt :=
  QD.M8BasicClaim.proof QD.Final.M1Walk QD.Final.MscEquationClaim

/-- Lemma 13.5. -/
theorem QD.Final.M8Weight : QD.M8Weight.Stmt :=
  QD.M8Weight.proof QD.Final.M4Coefficients QD.Final.Orbitalbounds QD.Final.M2SplitClaim
    QD.Final.M8BasicClaim

/-- Lemma 13.7. -/
theorem QD.Final.M8Jump : QD.M8Jump.Stmt :=
  QD.M8Jump.proof QD.Final.M1Inverse QD.Final.M8Insert QD.Final.M8Weight QD.Final.M4Coefficients
    QD.Final.Orbitalbounds QD.Final.Stability QD.Final.M2SplitClaim QD.Final.M8BasicClaim

/-- `M3LocderivClaim`. -/
theorem QD.Final.M3LocderivClaim : QD.M3LocderivClaim.Stmt :=
  QD.M3LocderivClaim.proof QD.Final.M2Continuation QD.Final.M2Inverses QD.Final.M2Ito
    QD.Final.M2Locality

/-- `M3RelincrementClaim`. -/
theorem QD.Final.M3RelincrementClaim : QD.M3RelincrementClaim.Stmt :=
  QD.M3RelincrementClaim.proof QD.Final.M1Recover QD.Final.M2Cancellation QD.Final.M3Ward

/-- `M8XjumpClaim`. -/
theorem QD.Final.M8XjumpClaim : QD.M8XjumpClaim.Stmt :=
  QD.M8XjumpClaim.proof QD.Final.M8Jump

/-- `BrownianFamilyExists`. -/
theorem QD.Final.BrownianFamilyExists : QD.BrownianFamilyExists.Stmt :=
  QD.BrownianFamilyExists.proof

/-- `FollmerDrift`. -/
theorem QD.Final.FollmerDrift : QD.FollmerDrift.Stmt :=
  QD.FollmerDrift.proof QD.Final.BrownianFamilyExists

/-- `M8LawClaim`. -/
theorem QD.Final.M8LawClaim : QD.M8LawClaim.Stmt :=
  QD.M8LawClaim.proof QD.Final.FollmerDrift

/-- Lemma 13.8. -/
theorem QD.Final.M8Distances : QD.M8Distances.Stmt :=
  QD.M8Distances.proof QD.Final.M2Entries QD.Final.M8DampingClaim QD.Final.M1Sums
    QD.Final.M2Continuation QD.Final.M2Ito QD.Final.M2Locality QD.Final.M3Moment QD.Final.M8Jump
    QD.Final.M2Localization QD.Final.Continuation QD.Final.Increments QD.Final.Stability
    QD.Final.M1ContinuationClaim QD.Final.M1FloorClaim QD.Final.M3DistanceboundClaim
    QD.Final.M3LocderivClaim QD.Final.M3RelincrementClaim QD.Final.M7aFourierCutoffClaim
    QD.Final.M8XjumpClaim QD.Final.M8LawClaim QD.Final.AugmentBrownian QD.Final.ExitStopping
    QD.Final.PolyinverseClaim QD.Final.WardPairClaim QD.Final.BrownianRightCont
    QD.Final.FollmerDrift QD.Final.ItoFormula QD.Final.ItoIntegralExists
    QD.Final.SupermartingaleMaximal

/-- Lemma 13.4. -/
theorem QD.Final.M8Init : QD.M8Init.Stmt :=
  QD.M8Init.proof QD.Final.Ward QD.Final.M4RankClaim

/-- (13.23). -/
theorem QD.Final.M8DualClaim : QD.M8DualClaim.Stmt :=
  QD.M8DualClaim.proof

/-- `M3BoxaltClaim`. -/
theorem QD.Final.M3BoxaltClaim : QD.M3BoxaltClaim.Stmt :=
  QD.M3BoxaltClaim.proof QD.Final.M2Bracket QD.Final.M3Noise QD.Final.M3Products
    QD.Final.M3Residual QD.Final.M3Ward QD.Final.M2CovarianceClaim QD.Final.ExistResidualDrift

/-- Lemma 13.10. -/
theorem QD.Final.M8Square : QD.M8Square.Stmt :=
  QD.M8Square.proof QD.Final.M8DualClaim QD.Final.M1Walk QD.Final.M2Bracket QD.Final.M2Ito
    QD.Final.M3Drift QD.Final.M3Noise QD.Final.M3Residual QD.Final.M8Jump QD.Final.M8Weight
    QD.Final.Ward QD.Final.Orbitalbounds QD.Final.Stability QD.Final.M3BoxaltClaim
    QD.Final.M4DriftClaim QD.Final.M4InputsClaim QD.Final.M8BasicClaim QD.Final.AugmentBrownian
    QD.Final.ExitStopping QD.Final.SchattenInequalities QD.Final.BrownianRightCont
    QD.Final.ItoFormula QD.Final.ItoIntegralExists QD.Final.ItoIsometry

/-- `M8DetdampingClaim`. -/
theorem QD.Final.M8DetdampingClaim : QD.M8DetdampingClaim.Stmt :=
  QD.M8DetdampingClaim.proof QD.Final.M2Interp QD.Final.M3Moment QD.Final.M3Separated
    QD.Final.Continuation

/-- Lemma 13.9. -/
theorem QD.Final.M8Tail : QD.M8Tail.Stmt :=
  QD.M8Tail.proof QD.Final.M8DampingClaim QD.Final.M8DualClaim QD.Final.M1Walk QD.Final.M2Ito
    QD.Final.M3Noise QD.Final.M3Residual QD.Final.M3Separated QD.Final.M8Distances QD.Final.Ward
    QD.Final.Continuation QD.Final.M4SeparatedClaim QD.Final.M8XjumpClaim QD.Final.M8DetdampingClaim
    QD.Final.ExitStopping QD.Final.BrownianRightCont QD.Final.ItoFormula QD.Final.ItoIntegralExists
    QD.Final.SupermartingaleMaximal

/-- `M8O11Claim`. -/
theorem QD.Final.M8O11Claim : QD.M8O11Claim.Stmt :=
  QD.M8O11Claim.proof QD.Final.M8Init QD.Final.M8Jump QD.Final.M8Tail QD.Final.Ward
    QD.Final.M8BasicClaim

/-- `M8CorrectionRuleClaim`. -/
theorem QD.Final.M8CorrectionRuleClaim : QD.M8CorrectionRuleClaim.Stmt :=
  QD.M8CorrectionRuleClaim.proof QD.Final.Stability

/-- `M8InitlawClaim`. -/
theorem QD.Final.M8InitlawClaim : QD.M8InitlawClaim.Stmt :=
  QD.M8InitlawClaim.proof QD.Final.FollmerDrift

/-- `M8PersistClaim`. -/
theorem QD.Final.M8PersistClaim : QD.M8PersistClaim.Stmt :=
  QD.M8PersistClaim.proof QD.Final.M8Distances QD.Final.M8Init QD.Final.M8Jump QD.Final.M8Tail
    QD.Final.Persist QD.Final.Stability QD.Final.M4RankClaim QD.Final.M8O11Claim
    QD.Final.M8BasicClaim QD.Final.M8LawClaim

/-- `M8RankClaim`. -/
theorem QD.Final.M8RankClaim : QD.M8RankClaim.Stmt :=
  QD.M8RankClaim.proof QD.Final.M8Insert QD.Final.M8LawClaim

/-- Proposition 13.2. -/
theorem QD.Final.Box : QD.Box.Stmt :=
  QD.Box.proof QD.Final.M1Walk QD.Final.M5Clipping QD.Final.M8Distances QD.Final.M8Init
    QD.Final.M8Insert QD.Final.M8Jump QD.Final.M8Square QD.Final.M8Tail QD.Final.M4Coefficients
    QD.Final.Ward QD.Final.Continuation QD.Final.Initial QD.Final.Orbitalbounds QD.Final.Persist
    QD.Final.Short QD.Final.Stability QD.Final.M4DriftClaim QD.Final.M4RankClaim QD.Final.M8O11Claim
    QD.Final.M8XjumpClaim QD.Final.M8CorrectionRuleClaim QD.Final.M8InitlawClaim QD.Final.M8LawClaim
    QD.Final.M8PersistClaim QD.Final.M8RankClaim QD.Final.AugmentBrownian QD.Final.ExitStopping
    QD.Final.BrownianRightCont

/-- `M9ProfilefactorClaim`. -/
theorem QD.Final.M9ProfilefactorClaim : QD.M9ProfilefactorClaim.Stmt :=
  QD.M9ProfilefactorClaim.proof

/-- Lemma 14.4. -/
theorem QD.Final.M9Start : QD.M9Start.Stmt :=
  QD.M9Start.proof QD.Final.M9Earlier QD.Final.Box QD.Final.Initial QD.Final.Longprofile
    QD.Final.Short QD.Final.M9NormalizedClaim QD.Final.M9PrecedingClaim
    QD.Final.M9ProfilefactorClaim

/-- Lemma 14.8 (`proof_core`: the inputs it uses). -/
theorem QD.Final.M9Transport : QD.M9Transport.Stmt :=
  QD.M9Transport.proof_core QD.Final.M1Grid QD.Final.M5Clipping QD.Final.M9Imaginary
    QD.Final.M9Start QD.Final.Box QD.Final.Everylength QD.Final.Initial QD.Final.Longprofile
    QD.Final.M7aBlockNetsClaim QD.Final.M7aExpConjClaim QD.Final.M9NormalizedClaim

/-- `M8InterpClaim`. -/
theorem QD.Final.M8InterpClaim : QD.M8InterpClaim.Stmt :=
  QD.M8InterpClaim.proof

/-- Lemma 13.12. -/
theorem QD.Final.M8Jacobian : QD.M8Jacobian.Stmt :=
  QD.M8Jacobian.proof QD.Final.M8InterpClaim

/-- `M8MaxminorClaim`. -/
theorem QD.Final.M8MaxminorClaim : QD.M8MaxminorClaim.Stmt :=
  QD.M8MaxminorClaim.proof

/-- Lemma 13.11. -/
theorem QD.Final.M8Minors : QD.M8Minors.Stmt :=
  QD.M8Minors.proof QD.Final.Multiaffine QD.Final.M5FreshClaim QD.Final.M8MaxminorClaim

/-- Lemma 13.13. -/
theorem QD.Final.M8Transport : QD.M8Transport.Stmt :=
  QD.M8Transport.proof QD.Final.M8Jacobian QD.Final.M8Minors QD.Final.M8InterpClaim
    QD.Final.ExteriorPowerFormula

/-- Lemma 13.14. -/
theorem QD.Final.M8Corner : QD.M8Corner.Stmt :=
  QD.M8Corner.proof QD.Final.M5Clipping QD.Final.M8Jacobian QD.Final.M8Transport
    QD.Final.M8InterpClaim QD.Final.M8MaxminorClaim

/-- Proposition 9.9. -/
theorem QD.Final.M5Prescribed : QD.M5Prescribed.Stmt :=
  QD.M5Prescribed.proof QD.Final.M5Polynomial QD.Final.M5ChoicesClaim QD.Final.M5ImaginaryClaim
    QD.Final.M5MatchingClaim QD.Final.CauchyBinet

/-- Proposition 13.3. -/
theorem QD.Final.Count : QD.Count.Stmt :=
  QD.Count.proof QD.Final.M8Corner QD.Final.M5Minors QD.Final.M5Prescribed QD.Final.Paths
    QD.Final.Products QD.Final.M5PositiveClaim QD.Final.CauchyInterlacing
    QD.Final.ExteriorPowerFormula

/-- `M9CountstepClaim`. -/
theorem QD.Final.M9CountstepClaim : QD.M9CountstepClaim.Stmt :=
  QD.M9CountstepClaim.proof QD.Final.M9Cells QD.Final.M9Transport QD.Final.Count

/-- Lemma 14.9 (`proof_core`: the inputs it uses). -/
theorem QD.Final.M9Directions : QD.M9Directions.Stmt :=
  QD.M9Directions.proof_core QD.Final.M5Directions QD.Final.M9CountstepClaim
    QD.Final.CauchyInterlacing

/-- Lemma 14.17. -/
theorem QD.Final.M9Removal : QD.M9Removal.Stmt :=
  QD.M9Removal.proof QD.Final.M1Ward QD.Final.M9Corrected QD.Final.M9Directions
    QD.Final.M9Selection QD.Final.Stability QD.Final.M9ProfilefactorClaim
    QD.Final.M9ProfileproductClaim

/-- Lemma 14.18. -/
theorem QD.Final.M9Tails : QD.M9Tails.Stmt :=
  QD.M9Tails.proof QD.Final.M9Corrected QD.Final.M9Removal QD.Final.Longprofile
    QD.Final.M9MultiplierClaim QD.Final.M9ProfilefactorClaim

/-- `M9ChangeformsClaim`. -/
theorem QD.Final.M9ChangeformsClaim : QD.M9ChangeformsClaim.Stmt :=
  QD.M9ChangeformsClaim.proof QD.Final.MscEquationClaim QD.Final.WalkScalarClaim

/-- Lemma 14.20. -/
theorem QD.Final.M9Full : QD.M9Full.Stmt :=
  QD.M9Full.proof QD.Final.Endnorm QD.Final.M1Variational QD.Final.M1Walk QD.Final.M2Agreement
    QD.Final.M2Boxes QD.Final.M9Change QD.Final.M9Corrected QD.Final.M9Directions
    QD.Final.M9Removal QD.Final.M9Tails QD.Final.Paramchange QD.Final.M7aBlockNetsClaim
    QD.Final.M9ChangeformsClaim QD.Final.M9WalkClaim QD.Final.PolyinverseClaim

/-- Lemma 6.12. -/
theorem QD.Final.M2Range : QD.M2Range.Stmt :=
  QD.M2Range.proof QD.Final.M2Boxes

/-- Lemma 14.13. -/
theorem QD.Final.M9Relative : QD.M9Relative.Stmt :=
  QD.M9Relative.proof QD.Final.M2Entries QD.Final.M2Boxes QD.Final.M2Range QD.Final.M1NormsClaim
    QD.Final.EnergyFormClaim

/-- Lemma 6.13. -/
theorem QD.Final.M2Cells : QD.M2Cells.Stmt :=
  QD.M2Cells.proof

/-- `ExistAuxPartitions`. -/
theorem QD.Final.ExistAuxPartitions : QD.ExistAuxPartitions.Stmt :=
  QD.ExistAuxPartitions.proof

/-- `ExistMollifier`. -/
theorem QD.Final.ExistMollifier : QD.ExistMollifier.Stmt :=
  QD.ExistMollifier.proof

/-- `ExistSquareCutoff`. -/
theorem QD.Final.ExistSquareCutoff : QD.ExistSquareCutoff.Stmt :=
  QD.ExistSquareCutoff.proof

/-- Lemma 14.15. -/
theorem QD.Final.M9Slopes : QD.M9Slopes.Stmt :=
  QD.M9Slopes.proof QD.Final.ExistAuxPartitions QD.Final.ExistMollifier QD.Final.ExistSquareCutoff

/-- Lemma 14.14. -/
theorem QD.Final.M9Symmetric : QD.M9Symmetric.Stmt :=
  QD.M9Symmetric.proof QD.Final.M1Variational QD.Final.M2Cells QD.Final.M9Slopes
    QD.Final.ExistAuxPartitions QD.Final.ExistMollifier QD.Final.ExistSquareCutoff

/-- `M9BaseextraClaim`. -/
theorem QD.Final.M9BaseextraClaim : QD.M9BaseextraClaim.Stmt :=
  QD.M9BaseextraClaim.proof QD.Final.M1Recover QD.Final.M9Locality QD.Final.M9Smoothing
    QD.Final.Everylength QD.Final.Initial QD.Final.Longprofile QD.Final.Propagation
    QD.Final.M7bEveryJ0Claim

/-- `M9FullextraClaim`. -/
theorem QD.Final.M9FullextraClaim : QD.M9FullextraClaim.Stmt :=
  QD.M9FullextraClaim.proof QD.Final.Endnorm QD.Final.M1Variational QD.Final.M1Walk
    QD.Final.M2Agreement QD.Final.M2Boxes QD.Final.M9Change QD.Final.M9Corrected
    QD.Final.M9Directions QD.Final.M9Removal QD.Final.M9Tails QD.Final.Paramchange
    QD.Final.M7aBlockNetsClaim QD.Final.M9ChangeformsClaim QD.Final.M9WalkClaim
    QD.Final.PolyinverseClaim

/-- `M9EventClaim`. -/
theorem QD.Final.M9EventClaim : QD.M9EventClaim.Stmt :=
  QD.M9EventClaim.proof QD.Final.Endnorm QD.Final.M1Recover QD.Final.M9Base QD.Final.M9Change
    QD.Final.M9Full QD.Final.Paramchange QD.Final.M9BaseextraClaim QD.Final.M9ChangeformsClaim
    QD.Final.M9FullextraClaim

/-- `M9SumsClaim`. -/
theorem QD.Final.M9SumsClaim : QD.M9SumsClaim.Stmt :=
  QD.M9SumsClaim.proof QD.Final.M1Variational QD.Final.M1TransfersumsClaim QD.Final.WardPairClaim

/-- Lemma 14.22. -/
theorem QD.Final.M9Realrelative : QD.M9Realrelative.Stmt :=
  QD.M9Realrelative.proof QD.Final.M1Sums QD.Final.M1Variational QD.Final.M1Walk QD.Final.M9Base
    QD.Final.M9Full QD.Final.M9Locality QD.Final.M9Relative QD.Final.M9Symmetric
    QD.Final.M1TransfersumsClaim QD.Final.M9EventClaim QD.Final.M9MultiplierClaim
    QD.Final.M9SumsClaim QD.Final.M9WalkClaim

/-- Lemma 14.23. -/
theorem QD.Final.M9Mixed : QD.M9Mixed.Stmt :=
  QD.M9Mixed.proof QD.Final.M1Exit QD.Final.M1Variational QD.Final.M9Change
    QD.Final.M9Realrelative QD.Final.Paramchange

/-- `M9InductionstepClaim`. -/
theorem QD.Final.M9InductionstepClaim : QD.M9InductionstepClaim.Stmt :=
  QD.M9InductionstepClaim.proof QD.Final.M9Base QD.Final.M9Mixed QD.Final.M9Realrelative
    QD.Final.M9EventClaim

/-- Theorem 3.3 (`proof_core`: the inputs it uses). -/
theorem QD.Final.Induction : QD.Induction.Stmt :=
  QD.Induction.proof_core QD.Final.M9ErrorboundsClaim QD.Final.M9InductionstepClaim

/-- Lemma 15.4. -/
theorem QD.Final.M10Finite : QD.M10Finite.Stmt :=
  QD.M10Finite.proof QD.Final.Endnorm QD.Final.Longprofile QD.Final.Paramchange
    QD.Final.Propagation QD.Final.Stability QD.Final.Induction

/-- `ExistHamLaw`. -/
theorem QD.Final.ExistHamLaw : QD.ExistHamLaw.Stmt :=
  QD.ExistHamLaw.proof

/-- `UnboundedSpectral.SymmetricClosure`. -/
theorem QD.Final.Spectral.SymmetricClosure : UnboundedSpectral.SymmetricClosure.Stmt :=
  UnboundedSpectral.SymmetricClosure.proof

/-- `UnboundedSpectral.EssSelfAdjointCriterion`. -/
theorem QD.Final.Spectral.EssSelfAdjointCriterion :
    UnboundedSpectral.EssSelfAdjointCriterion.Stmt :=
  UnboundedSpectral.EssSelfAdjointCriterion.proof QD.Final.Spectral.SymmetricClosure

/-- `UnboundedSpectral.SelfAdjointResolvent`. -/
theorem QD.Final.Spectral.SelfAdjointResolvent : UnboundedSpectral.SelfAdjointResolvent.Stmt :=
  UnboundedSpectral.SelfAdjointResolvent.proof

/-- Proposition 15.1. -/
theorem QD.Final.PCut : QD.PCut.Stmt :=
  QD.PCut.proof QD.Final.M2Inverses QD.Final.ExistHamLaw QD.Final.Spectral.EssSelfAdjointCriterion
    QD.Final.Spectral.SelfAdjointResolvent QD.Final.Spectral.SymmetricClosure

/-- Lemma 15.5. -/
theorem QD.Final.M10Strip : QD.M10Strip.Stmt :=
  QD.M10Strip.proof QD.Final.M10Finite QD.Final.PCut QD.Final.Everylength QD.Final.Initial
    QD.Final.Longprofile QD.Final.Propagation QD.Final.Short QD.Final.Stability QD.Final.Induction
    QD.Final.M7bEveryJ0Claim QD.Final.Spectral.SelfAdjointResolvent

/-- Proposition 15.2. -/
theorem QD.Final.PBoundary : QD.PBoundary.Stmt :=
  QD.PBoundary.proof QD.Final.M10Strip QD.Final.PCut QD.Final.Spectral.SelfAdjointResolvent


theorem QD.Final.BoundaryAsClaim : QD.BoundaryAsClaim.Stmt :=
  QD.BoundaryAsClaim.proof QD.Final.M10Strip QD.Final.PCut

/-- `UnboundedSpectral.BorelCalculusExists`. -/
theorem QD.Final.Spectral.BorelCalculusExists : UnboundedSpectral.BorelCalculusExists.Stmt :=
  UnboundedSpectral.BorelCalculusExists.proof
