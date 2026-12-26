module

public import QD.Final.Nodes2
public import QD.Proofs.AhomConstantClaim
public import QD.Proofs.AhomExists
public import QD.Proofs.AvNormClaim
public import QD.Proofs.Blocks
public import QD.Proofs.Boundaryvalues
public import QD.Proofs.Coefficients
public import QD.Proofs.Columns
public import QD.Proofs.CommutatorClaim
public import QD.Proofs.Critical
public import QD.Proofs.CsImGClaim
public import QD.Proofs.DMIdentifyClaim
public import QD.Proofs.DMIndepClaim
public import QD.Proofs.DMScalarClaim
public import QD.Proofs.DX1Claim
public import QD.Proofs.EllipticClaim
public import QD.Proofs.EnergySplitClaim
public import QD.Proofs.Evolution
public import QD.Proofs.ExistLag
public import QD.Proofs.ExistLevel
public import QD.Proofs.ExistPhiRPoly
public import QD.Proofs.ExistStatEnergy
public import QD.Proofs.Freeze
public import QD.Proofs.GaussBallClaim
public import QD.Proofs.IncrementsCharacter
public import QD.Proofs.IncrementsColumns
public import QD.Proofs.IncrementsTime
public import QD.Proofs.LagEventClaim
public import QD.Proofs.LagGeneralClaim
public import QD.Proofs.Levelcount
public import QD.Proofs.M10Density
public import QD.Proofs.M11Averages
public import QD.Proofs.M11Correctors
public import QD.Proofs.M11Form
public import QD.Proofs.M11Inputs
public import QD.Proofs.M11Interior
public import QD.Proofs.M11Projection
public import QD.Proofs.M11Reconstruction
public import QD.Proofs.M12Averages
public import QD.Proofs.M12Mass
public import QD.Proofs.M12Recovery
public import QD.Proofs.M12rangeClaim
public import QD.Proofs.M14Elimination
public import QD.Proofs.M14Exterior
public import QD.Proofs.M14Hopping
public import QD.Proofs.M14SplitClaim
public import QD.Proofs.M14Transfer
public import QD.Proofs.M16Gaussian
public import QD.Proofs.M16Inversion
public import QD.Proofs.M16Partition
public import QD.Proofs.M16Spread
public import QD.Proofs.M16Tails
public import QD.Proofs.M1Average
public import QD.Proofs.M2HermitianLawClaim
public import QD.Proofs.M7aListboundClaim
public import QD.Proofs.M9UsesClaim
public import QD.Proofs.Main
public import QD.Proofs.ManycentersClaim
public import QD.Proofs.Mass
public import QD.Proofs.MeansClaim
public import QD.Proofs.Moments
public import QD.Proofs.Narrow
public import QD.Proofs.Onelength
public import QD.Proofs.OutwardRaysClaim
public import QD.Proofs.PDecay
public import QD.Proofs.PHomog
public import QD.Proofs.PHomresp
public import QD.Proofs.PLimit
public import QD.Proofs.PPositivity
public import QD.Proofs.PResponse
public import QD.Proofs.Preparations
public import QD.Proofs.RandomLocal
public import QD.Proofs.RealgridClaim
public import QD.Proofs.RowsContinuumClaim
public import QD.Proofs.RowsEventClaim
public import QD.Proofs.RowsEventConfClaim
public import QD.Proofs.RowsEvolution
public import QD.Proofs.RowsInitial
public import QD.Proofs.RowsLastIntervalClaim
public import QD.Proofs.RowsLeading
public import QD.Proofs.RowsRankClaim
public import QD.Proofs.RowsRow
public import QD.Proofs.RowsTest
public import QD.Proofs.RowsTestConfClaim
public import QD.Proofs.RowsWalkClaim
public import QD.Proofs.Rowslattice
public import QD.Proofs.Shellbounds
public import QD.Proofs.Shells
public import QD.Proofs.Tails
public import QD.Proofs.WeakClaim
public import QD.Proofs.WeakMomentConvergence
public import QD.Proofs.Wide
public import UnboundedSpectral.Proofs.BorelCalculusAlgebra
public import UnboundedSpectral.Proofs.BorelCalculusConvergence
public import UnboundedSpectral.Proofs.BorelCalculusFourier
public import UnboundedSpectral.Proofs.BorelCalculusMeasures
public import UnboundedSpectral.Proofs.BorelCalculusUnique
public import UnboundedSpectral.Proofs.MultiplicityEquivalence
public import UnboundedSpectral.Proofs.PurelyACCriterion
public import UnboundedSpectral.Proofs.PurelyACOfBoundedResolvent
public import UnboundedSpectral.Proofs.SpectralMeasureExists
public import UnboundedSpectral.Proofs.SpectralMeasureUnique
public import UnboundedSpectral.Proofs.SpectralSupport
public import UnboundedSpectral.Proofs.StieltjesInversion
public import UnboundedSpectral.Proofs.StoneFormula
public import UnboundedSpectral.Proofs.UnitaryGroup

/-!
# The composition of the proofs of the statements, part 3 of 3

Generated, in topological order: 105 statements, from `UnboundedSpectral.SpectralMeasureUnique` to
Theorem 1.
Each theorem applies the proof of its statement to the theorems of its inputs: `X.proof` to
every declared input; for the six nodes whose unused input closes an induction cycle,
`X.proof_core` to the inputs it uses. See `QD.Final`.
-/

public section

/-- `UnboundedSpectral.SpectralMeasureUnique`. -/
theorem QD.Final.Spectral.SpectralMeasureUnique : UnboundedSpectral.SpectralMeasureUnique.Stmt :=
  UnboundedSpectral.SpectralMeasureUnique.proof QD.Final.Spectral.SelfAdjointResolvent

/-- `UnboundedSpectral.BorelCalculusUnique`. -/
theorem QD.Final.Spectral.BorelCalculusUnique : UnboundedSpectral.BorelCalculusUnique.Stmt :=
  UnboundedSpectral.BorelCalculusUnique.proof QD.Final.Spectral.SpectralMeasureUnique

/-- `UnboundedSpectral.BorelCalculusAlgebra`. -/
theorem QD.Final.Spectral.BorelCalculusAlgebra : UnboundedSpectral.BorelCalculusAlgebra.Stmt :=
  UnboundedSpectral.BorelCalculusAlgebra.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusUnique

/-- `UnboundedSpectral.BorelCalculusConvergence`. -/
theorem QD.Final.Spectral.BorelCalculusConvergence :
    UnboundedSpectral.BorelCalculusConvergence.Stmt :=
  UnboundedSpectral.BorelCalculusConvergence.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusUnique

/-- `UnboundedSpectral.BorelCalculusMeasures`. -/
theorem QD.Final.Spectral.BorelCalculusMeasures : UnboundedSpectral.BorelCalculusMeasures.Stmt :=
  UnboundedSpectral.BorelCalculusMeasures.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusUnique QD.Final.Spectral.BorelCalculusAlgebra
    QD.Final.Spectral.SpectralMeasureUnique

/-- `UnboundedSpectral.PurelyACCriterion`. -/
theorem QD.Final.Spectral.PurelyACCriterion : UnboundedSpectral.PurelyACCriterion.Stmt :=
  UnboundedSpectral.PurelyACCriterion.proof QD.Final.Spectral.BorelCalculusMeasures

/-- `UnboundedSpectral.SpectralMeasureExists`. -/
theorem QD.Final.Spectral.SpectralMeasureExists : UnboundedSpectral.SpectralMeasureExists.Stmt :=
  UnboundedSpectral.SpectralMeasureExists.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusAlgebra

/-- `UnboundedSpectral.StieltjesInversion`. -/
theorem QD.Final.Spectral.StieltjesInversion : UnboundedSpectral.StieltjesInversion.Stmt :=
  UnboundedSpectral.StieltjesInversion.proof

/-- `UnboundedSpectral.StoneFormula`. -/
theorem QD.Final.Spectral.StoneFormula : UnboundedSpectral.StoneFormula.Stmt :=
  UnboundedSpectral.StoneFormula.proof QD.Final.Spectral.BorelCalculusMeasures
    QD.Final.Spectral.BorelCalculusConvergence

/-- Lemma 15.6. -/
theorem QD.Final.M10Density : QD.M10Density.Stmt :=
  QD.M10Density.proof QD.Final.PBoundary QD.Final.PCut QD.Final.BoundaryAsClaim
    QD.Final.Spectral.BorelCalculusAlgebra QD.Final.Spectral.BorelCalculusConvergence
    QD.Final.Spectral.BorelCalculusExists QD.Final.Spectral.BorelCalculusMeasures
    QD.Final.Spectral.BorelCalculusUnique QD.Final.Spectral.PurelyACCriterion
    QD.Final.Spectral.SelfAdjointResolvent QD.Final.Spectral.SpectralMeasureExists
    QD.Final.Spectral.SpectralMeasureUnique QD.Final.Spectral.StieltjesInversion
    QD.Final.Spectral.StoneFormula

/-- Proposition 15.3. -/
theorem QD.Final.PPositivity : QD.PPositivity.Stmt :=
  QD.PPositivity.proof QD.Final.M10Density QD.Final.M10Strip QD.Final.PBoundary QD.Final.PCut
    QD.Final.BoundaryAsClaim QD.Final.Spectral.SelfAdjointResolvent

/-- Proposition 3.4. -/
theorem QD.Final.Boundaryvalues : QD.Boundaryvalues.Stmt :=
  QD.Boundaryvalues.proof QD.Final.M10Density QD.Final.PBoundary QD.Final.PCut
    QD.Final.PPositivity QD.Final.BoundaryAsClaim QD.Final.ExistHamLaw QD.Final.BrownianFamilyExists
    QD.Final.Spectral.BorelCalculusMeasures QD.Final.Spectral.EssSelfAdjointCriterion
    QD.Final.Spectral.SelfAdjointResolvent QD.Final.Spectral.StieltjesInversion

/-- `M2HermitianLawClaim`. -/
theorem QD.Final.M2HermitianLawClaim : QD.M2HermitianLawClaim.Stmt :=
  QD.M2HermitianLawClaim.proof QD.Final.BrownianFamilyExists

/-- Lemma 16.4. -/
theorem QD.Final.M11Inputs : QD.M11Inputs.Stmt :=
  QD.M11Inputs.proof QD.Final.M2HermitianLawClaim QD.Final.ExistHamLaw

/-- `MeansClaim`. -/
theorem QD.Final.MeansClaim : QD.MeansClaim.Stmt :=
  QD.MeansClaim.proof

/-- Lemma 16.6. -/
theorem QD.Final.M11Reconstruction : QD.M11Reconstruction.Stmt :=
  QD.M11Reconstruction.proof QD.Final.MeansClaim

/-- Lemma 5.16. -/
theorem QD.Final.M1Average : QD.M1Average.Stmt :=
  QD.M1Average.proof QD.Final.M1Grid QD.Final.M1Walk

/-- Lemma 16.5. -/
theorem QD.Final.M11Form : QD.M11Form.Stmt :=
  QD.M11Form.proof QD.Final.M1Average QD.Final.M1Recover QD.Final.M1Variational QD.Final.M1Walk
    QD.Final.M1Ward QD.Final.M2Interp

/-- `EllipticClaim`. -/
theorem QD.Final.EllipticClaim : QD.EllipticClaim.Stmt :=
  QD.EllipticClaim.proof QD.Final.M11Form QD.Final.M11Reconstruction

/-- `ExistStatEnergy`. -/
theorem QD.Final.ExistStatEnergy : QD.ExistStatEnergy.Stmt :=
  QD.ExistStatEnergy.proof QD.Final.M11Inputs QD.Final.Stability QD.Final.EllipticClaim

/-- Proposition 16.1. -/
theorem QD.Final.PHomog : QD.PHomog.Stmt :=
  QD.PHomog.proof QD.Final.M11Inputs QD.Final.M11Reconstruction QD.Final.Stability
    QD.Final.EllipticClaim QD.Final.ExistStatEnergy QD.Final.MeansClaim

/-- `ManycentersClaim`. -/
theorem QD.Final.ManycentersClaim : QD.ManycentersClaim.Stmt :=
  QD.ManycentersClaim.proof QD.Final.PBoundary

/-- Lemma 17.5. -/
theorem QD.Final.M12Mass : QD.M12Mass.Stmt :=
  QD.M12Mass.proof QD.Final.Endnorm QD.Final.PBoundary QD.Final.PCut QD.Final.PHomog
    QD.Final.Longprofile QD.Final.Paramchange QD.Final.PPositivity QD.Final.Propagation
    QD.Final.Induction QD.Final.ManycentersClaim

/-- `AhomExists`. -/
theorem QD.Final.AhomExists : QD.AhomExists.Stmt :=
  QD.AhomExists.proof

/-- `M12rangeClaim`. -/
theorem QD.Final.M12rangeClaim : QD.M12rangeClaim.Stmt :=
  QD.M12rangeClaim.proof QD.Final.PHomog QD.Final.MscEquationClaim QD.Final.AhomExists

/-- Lemma 17.4. -/
theorem QD.Final.M12Recovery : QD.M12Recovery.Stmt :=
  QD.M12Recovery.proof QD.Final.M12rangeClaim

/-- Lemma 17.3. -/
theorem QD.Final.M12Averages : QD.M12Averages.Stmt :=
  QD.M12Averages.proof QD.Final.Endnorm QD.Final.M1Recover QD.Final.M1Sums
    QD.Final.M1Variational QD.Final.M1Ward QD.Final.M2Range QD.Final.Paramchange

/-- Proposition 16.2. -/
theorem QD.Final.PDecay : QD.PDecay.Stmt :=
  QD.PDecay.proof

/-- `ExistPhiRPoly`. -/
theorem QD.Final.ExistPhiRPoly : QD.ExistPhiRPoly.Stmt :=
  QD.ExistPhiRPoly.proof

/-- Lemma 16.8. -/
theorem QD.Final.M11Projection : QD.M11Projection.Stmt :=
  QD.M11Projection.proof QD.Final.M11Inputs QD.Final.ExistPhiRPoly

/-- Lemma 16.9. -/
theorem QD.Final.M11Correctors : QD.M11Correctors.Stmt :=
  QD.M11Correctors.proof QD.Final.M11Inputs QD.Final.M11Projection QD.Final.PHomog
    QD.Final.EllipticClaim QD.Final.ExistPhiRPoly QD.Final.ExistStatEnergy

/-- Lemma 16.10. -/
theorem QD.Final.M11Averages : QD.M11Averages.Stmt :=
  QD.M11Averages.proof QD.Final.M11Correctors QD.Final.M11Inputs QD.Final.M11Projection
    QD.Final.PHomog QD.Final.Stability QD.Final.EllipticClaim QD.Final.ExistPhiRPoly
    QD.Final.ExistStatEnergy

/-- Lemma 16.7. -/
theorem QD.Final.M11Interior : QD.M11Interior.Stmt :=
  QD.M11Interior.proof QD.Final.Endnorm QD.Final.M11Form QD.Final.M11Reconstruction
    QD.Final.M2Agreement QD.Final.M2Inverses QD.Final.PCut QD.Final.Paramchange QD.Final.Stability
    QD.Final.Induction

/-- `CommutatorClaim`. -/
theorem QD.Final.CommutatorClaim : QD.CommutatorClaim.Stmt :=
  QD.CommutatorClaim.proof QD.Final.EllipticClaim


theorem QD.Final.EnergySplitClaim : QD.EnergySplitClaim.Stmt :=
  QD.EnergySplitClaim.proof QD.Final.M1Variational

/-- `WeakClaim`. -/
theorem QD.Final.WeakClaim : QD.WeakClaim.Stmt :=
  QD.WeakClaim.proof QD.Final.M11Form QD.Final.M11Reconstruction QD.Final.EllipticClaim
    QD.Final.EnergySplitClaim QD.Final.MeansClaim

/-- Proposition 16.3. -/
theorem QD.Final.PHomresp : QD.PHomresp.Stmt :=
  QD.PHomresp.proof QD.Final.M11Averages QD.Final.M11Correctors QD.Final.M11Form
    QD.Final.M11Interior QD.Final.M11Reconstruction QD.Final.PDecay QD.Final.PHomog
    QD.Final.CommutatorClaim QD.Final.EllipticClaim QD.Final.EnergySplitClaim QD.Final.WeakClaim
    QD.Final.AhomExists

/-- `RealgridClaim`. -/
theorem QD.Final.RealgridClaim : QD.RealgridClaim.Stmt :=
  QD.RealgridClaim.proof QD.Final.M1Recover QD.Final.M1Variational

/-- Proposition 17.1. -/
theorem QD.Final.PResponse : QD.PResponse.Stmt :=
  QD.PResponse.proof QD.Final.M1Variational QD.Final.M11Form QD.Final.M12Averages QD.Final.M2Range
    QD.Final.Continuation QD.Final.PDecay QD.Final.PHomog QD.Final.PHomresp QD.Final.Propagation
    QD.Final.Stability QD.Final.Induction QD.Final.M12rangeClaim QD.Final.RealgridClaim

/-- `DX1Claim`. -/
theorem QD.Final.DX1Claim : QD.DX1Claim.Stmt :=
  QD.DX1Claim.proof

/-- Proposition 17.2. -/
theorem QD.Final.PLimit : QD.PLimit.Stmt :=
  QD.PLimit.proof QD.Final.M12Mass QD.Final.M12Recovery QD.Final.PCut QD.Final.PHomog
    QD.Final.PResponse QD.Final.M12rangeClaim QD.Final.BoundaryAsClaim QD.Final.DX1Claim

/-- Proposition 3.5. -/
theorem QD.Final.Onelength : QD.Onelength.Stmt :=
  QD.Onelength.proof QD.Final.PHomog QD.Final.PResponse QD.Final.BrownianFamilyExists

/-- `DMIdentifyClaim`. -/
theorem QD.Final.DMIdentifyClaim : QD.DMIdentifyClaim.Stmt :=
  QD.DMIdentifyClaim.proof QD.Final.PCut QD.Final.PDecay QD.Final.PResponse QD.Final.M12rangeClaim

/-- Proposition 3.6. -/
theorem QD.Final.Coefficients : QD.Coefficients.Stmt :=
  QD.Coefficients.proof QD.Final.M12Mass QD.Final.M12Recovery QD.Final.PCut QD.Final.PHomog
    QD.Final.PLimit QD.Final.Onelength QD.Final.PResponse QD.Final.DMIdentifyClaim
    QD.Final.M12rangeClaim QD.Final.BrownianFamilyExists

/-- `UnboundedSpectral.UnitaryGroup`. -/
theorem QD.Final.Spectral.UnitaryGroup : UnboundedSpectral.UnitaryGroup.Stmt :=
  UnboundedSpectral.UnitaryGroup.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusUnique QD.Final.Spectral.BorelCalculusAlgebra
    QD.Final.Spectral.BorelCalculusConvergence

/-- Proposition 20.2. -/
theorem QD.Final.Freeze : QD.Freeze.Stmt :=
  QD.Freeze.proof QD.Final.Spectral.BorelCalculusAlgebra QD.Final.Spectral.BorelCalculusMeasures
    QD.Final.Spectral.UnitaryGroup

/-- Proposition 1.1. -/
theorem QD.Final.Moments : QD.Moments.Stmt :=
  QD.Moments.proof QD.Final.PBoundary QD.Final.PCut QD.Final.PPositivity QD.Final.BoundaryAsClaim
    QD.Final.BrownianFamilyExists

/-- Lemma 21.3. -/
theorem QD.Final.M16Gaussian : QD.M16Gaussian.Stmt :=
  QD.M16Gaussian.proof

/-- Lemma 21.2. -/
theorem QD.Final.M16Inversion : QD.M16Inversion.Stmt :=
  QD.M16Inversion.proof QD.Final.PHomog

/-- `M7aListboundClaim`. -/
theorem QD.Final.M7aListboundClaim : QD.M7aListboundClaim.Stmt :=
  QD.M7aListboundClaim.proof QD.Final.Propagation

/-- `ExistLevel`. -/
theorem QD.Final.ExistLevel : QD.ExistLevel.Stmt :=
  QD.ExistLevel.proof

/-- Proposition 11.7. -/
theorem QD.Final.Columns : QD.Columns.Stmt :=
  QD.Columns.proof QD.Final.Propagation

/-- `M9UsesClaim`. -/
theorem QD.Final.M9UsesClaim : QD.M9UsesClaim.Stmt :=
  QD.M9UsesClaim.proof


theorem QD.Final.RowsEventClaim : QD.RowsEventClaim.Stmt :=
  QD.RowsEventClaim.proof QD.Final.Columns QD.Final.Longprofile QD.Final.Induction
    QD.Final.M9UsesClaim QD.Final.ExistLevel

/-- Lemma 18.3. -/
theorem QD.Final.RowsInitial : QD.RowsInitial.Stmt :=
  QD.RowsInitial.proof QD.Final.Endnorm QD.Final.Longprofile QD.Final.Paramchange
    QD.Final.Propagation QD.Final.Stability QD.Final.Induction QD.Final.M7aListboundClaim
    QD.Final.ExistLevel QD.Final.RowsEventClaim


theorem QD.Final.RowsWalkClaim : QD.RowsWalkClaim.Stmt :=
  QD.RowsWalkClaim.proof QD.Final.M1Walk

/-- Lemma 18.4. -/
theorem QD.Final.RowsRow : QD.RowsRow.Stmt :=
  QD.RowsRow.proof QD.Final.M1Walk QD.Final.RowsInitial QD.Final.Columns QD.Final.ExistLevel
    QD.Final.RowsWalkClaim


theorem QD.Final.RowsRankClaim : QD.RowsRankClaim.Stmt :=
  QD.RowsRankClaim.proof QD.Final.M2Bracket

/-- Lemma 18.5. -/
theorem QD.Final.RowsEvolution : QD.RowsEvolution.Stmt :=
  QD.RowsEvolution.proof QD.Final.M2Bracket QD.Final.M2Ito QD.Final.M3Drift QD.Final.RowsRow
    QD.Final.Columns QD.Final.Orbitalbounds QD.Final.Propagation QD.Final.M4DriftClaim
    QD.Final.ExistLevel QD.Final.RowsRankClaim QD.Final.RowsWalkClaim QD.Final.ItoFormula


theorem QD.Final.RowsLastIntervalClaim : QD.RowsLastIntervalClaim.Stmt :=
  QD.RowsLastIntervalClaim.proof QD.Final.M1ContinuationClaim QD.Final.ExistLevel

/-- Lemma 18.6. -/
theorem QD.Final.RowsTest : QD.RowsTest.Stmt :=
  QD.RowsTest.proof QD.Final.M1Majorization QD.Final.RowsEvolution QD.Final.RowsInitial
    QD.Final.RowsRow QD.Final.Columns QD.Final.Continuation QD.Final.Propagation QD.Final.Induction
    QD.Final.M7aListboundClaim QD.Final.ExistLevel QD.Final.RowsEventClaim
    QD.Final.RowsLastIntervalClaim QD.Final.ItoFormula QD.Final.SupermartingaleMaximal


theorem QD.Final.RowsContinuumClaim : QD.RowsContinuumClaim.Stmt :=
  QD.RowsContinuumClaim.proof QD.Final.PDecay QD.Final.PHomog

/-- Lemma 18.7. -/
theorem QD.Final.RowsLeading : QD.RowsLeading.Stmt :=
  QD.RowsLeading.proof QD.Final.RowsInitial QD.Final.RowsRow QD.Final.RowsTest QD.Final.PDecay
    QD.Final.PHomog QD.Final.Propagation QD.Final.PResponse QD.Final.ExistLevel
    QD.Final.RowsContinuumClaim QD.Final.RowsLastIntervalClaim

/-- `ExistLag`. -/
theorem QD.Final.ExistLag : QD.ExistLag.Stmt :=
  QD.ExistLag.proof


theorem QD.Final.LagEventClaim : QD.LagEventClaim.Stmt :=
  QD.LagEventClaim.proof QD.Final.PBoundary QD.Final.PCut QD.Final.ExistLag QD.Final.ExistLevel


theorem QD.Final.RowsEventConfClaim : QD.RowsEventConfClaim.Stmt :=
  QD.RowsEventConfClaim.proof QD.Final.Columns QD.Final.Longprofile QD.Final.Induction
    QD.Final.M9UsesClaim QD.Final.ExistLevel

/-- `RowsTestConfClaim`. -/
theorem QD.Final.RowsTestConfClaim : QD.RowsTestConfClaim.Stmt :=
  QD.RowsTestConfClaim.proof QD.Final.M1Majorization QD.Final.RowsEvolution QD.Final.RowsInitial
    QD.Final.RowsRow QD.Final.Columns QD.Final.Continuation QD.Final.Propagation QD.Final.Induction
    QD.Final.M7aListboundClaim QD.Final.ExistLevel QD.Final.RowsEventConfClaim
    QD.Final.RowsLastIntervalClaim QD.Final.ItoFormula QD.Final.SupermartingaleMaximal

/-- Proposition 18.2. -/
theorem QD.Final.Rowslattice : QD.Rowslattice.Stmt :=
  QD.Rowslattice.proof QD.Final.RowsInitial QD.Final.RowsLeading QD.Final.RowsTest
    QD.Final.PBoundary QD.Final.Columns QD.Final.PCut QD.Final.PDecay QD.Final.PHomog
    QD.Final.PLimit QD.Final.Longprofile QD.Final.Propagation QD.Final.PResponse QD.Final.Induction
    QD.Final.ExistLevel QD.Final.LagEventClaim QD.Final.ManycentersClaim QD.Final.RowsContinuumClaim
    QD.Final.RowsEventClaim QD.Final.RowsEventConfClaim QD.Final.RowsTestConfClaim


theorem QD.Final.CsImGClaim : QD.CsImGClaim.Stmt :=
  QD.CsImGClaim.proof QD.Final.M10Density QD.Final.BoundaryAsClaim

/-- Proposition 21.4. -/
theorem QD.Final.Narrow : QD.Narrow.Stmt :=
  QD.Narrow.proof QD.Final.M10Density QD.Final.M16Gaussian QD.Final.M16Inversion
    QD.Final.PBoundary QD.Final.PHomog QD.Final.PLimit QD.Final.Rowslattice QD.Final.CsImGClaim
    QD.Final.ExistLag QD.Final.ExistLevel QD.Final.LagEventClaim
    QD.Final.Spectral.BorelCalculusMeasures QD.Final.Spectral.SelfAdjointResolvent
    QD.Final.Spectral.StoneFormula

/-- Lemma 20.3. -/
theorem QD.Final.IncrementsColumns : QD.IncrementsColumns.Stmt :=
  QD.IncrementsColumns.proof QD.Final.PCut QD.Final.Longprofile QD.Final.Moments
    QD.Final.PPositivity QD.Final.Propagation QD.Final.Induction QD.Final.BrownianFamilyExists


theorem QD.Final.AvNormClaim : QD.AvNormClaim.Stmt :=
  QD.AvNormClaim.proof QD.Final.ExistHamLaw

/-- `UnboundedSpectral.BorelCalculusFourier`. -/
theorem QD.Final.Spectral.BorelCalculusFourier : UnboundedSpectral.BorelCalculusFourier.Stmt :=
  UnboundedSpectral.BorelCalculusFourier.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusUnique

/-- Lemma 20.4. -/
theorem QD.Final.IncrementsTime : QD.IncrementsTime.Stmt :=
  QD.IncrementsTime.proof QD.Final.IncrementsColumns QD.Final.PCut QD.Final.AvNormClaim
    QD.Final.Spectral.BorelCalculusAlgebra QD.Final.Spectral.BorelCalculusFourier
    QD.Final.Spectral.BorelCalculusUnique

/-- Lemma 20.5. -/
theorem QD.Final.IncrementsCharacter : QD.IncrementsCharacter.Stmt :=
  QD.IncrementsCharacter.proof QD.Final.IncrementsColumns QD.Final.IncrementsTime
    QD.Final.AvNormClaim QD.Final.Spectral.BorelCalculusAlgebra

/-- Proposition 20.1. -/
theorem QD.Final.Tails : QD.Tails.Stmt :=
  QD.Tails.proof QD.Final.M10Density QD.Final.IncrementsCharacter QD.Final.IncrementsColumns
    QD.Final.IncrementsTime QD.Final.Longprofile QD.Final.Moments QD.Final.PPositivity
    QD.Final.Induction QD.Final.Spectral.BorelCalculusAlgebra

/-- Proposition 21.1. -/
theorem QD.Final.Blocks : QD.Blocks.Stmt :=
  QD.Blocks.proof QD.Final.M10Density QD.Final.Freeze QD.Final.PHomog QD.Final.PLimit
    QD.Final.Moments QD.Final.Narrow QD.Final.PPositivity QD.Final.Tails
    QD.Final.Spectral.BorelCalculusAlgebra QD.Final.Spectral.BorelCalculusMeasures

/-- `DMIndepClaim`. -/
theorem QD.Final.DMIndepClaim : QD.DMIndepClaim.Stmt :=
  QD.DMIndepClaim.proof

/-- Proposition 3.7. -/
theorem QD.Final.Evolution : QD.Evolution.Stmt :=
  QD.Evolution.proof QD.Final.Blocks QD.Final.Boundaryvalues QD.Final.Coefficients QD.Final.PLimit
    QD.Final.DMIndepClaim

/-- Lemma 22.4. -/
theorem QD.Final.M16Spread : QD.M16Spread.Stmt :=
  QD.M16Spread.proof QD.Final.PHomog QD.Final.PLimit

/-- Proposition 14.1. -/
theorem QD.Final.Levelcount : QD.Levelcount.Stmt :=
  QD.Levelcount.proof QD.Final.M9Cells QD.Final.M9Transport QD.Final.Box QD.Final.Count
    QD.Final.Induction QD.Final.M9CountstepClaim


theorem QD.Final.GaussBallClaim : QD.GaussBallClaim.Stmt :=
  QD.GaussBallClaim.proof


theorem QD.Final.OutwardRaysClaim : QD.OutwardRaysClaim.Stmt :=
  QD.OutwardRaysClaim.proof

/-- Lemma 19.6. -/
theorem QD.Final.M14Exterior : QD.M14Exterior.Stmt :=
  QD.M14Exterior.proof QD.Final.M5Polynomial QD.Final.M5Minors QD.Final.Levelcount QD.Final.Paths
    QD.Final.Products QD.Final.M5MatchingClaim QD.Final.GaussBallClaim QD.Final.OutwardRaysClaim
    QD.Final.CauchyBinet QD.Final.CauchyInterlacing QD.Final.ExteriorPowerFormula

/-- Lemma 19.7. -/
theorem QD.Final.M14Hopping : QD.M14Hopping.Stmt :=
  QD.M14Hopping.proof QD.Final.M14Exterior QD.Final.PCut QD.Final.GaussBallClaim
    QD.Final.OutwardRaysClaim

/-- Lemma 19.8. -/
theorem QD.Final.M14Elimination : QD.M14Elimination.Stmt :=
  QD.M14Elimination.proof QD.Final.M14Exterior QD.Final.M14Hopping QD.Final.Levelcount

/-- Lemma 19.9. -/
theorem QD.Final.M14Transfer : QD.M14Transfer.Stmt :=
  QD.M14Transfer.proof QD.Final.Endnorm QD.Final.M14Elimination QD.Final.M14Exterior
    QD.Final.M14Hopping QD.Final.PCut QD.Final.Longprofile QD.Final.Paramchange QD.Final.Propagation
    QD.Final.Stability QD.Final.Induction QD.Final.M7aExpConjClaim

/-- Proposition 19.4. -/
theorem QD.Final.Shellbounds : QD.Shellbounds.Stmt :=
  QD.Shellbounds.proof QD.Final.M10Density QD.Final.M14Elimination QD.Final.M14Exterior
    QD.Final.M14Hopping QD.Final.M14Transfer QD.Final.PBoundary QD.Final.PCut QD.Final.Induction
    QD.Final.BoundaryAsClaim QD.Final.Spectral.SelfAdjointResolvent QD.Final.Spectral.StoneFormula

/-- The splitting identity (19.1). -/
theorem QD.Final.M14SplitClaim : QD.M14SplitClaim.Stmt :=
  QD.M14SplitClaim.proof

/-- Proposition 19.3. -/
theorem QD.Final.Shells : QD.Shells.Stmt :=
  QD.Shells.proof QD.Final.M14SplitClaim QD.Final.Spectral.BorelCalculusAlgebra

/-- Corollary 19.5. -/
theorem QD.Final.Mass : QD.Mass.Stmt :=
  QD.Mass.proof QD.Final.Shellbounds QD.Final.Shells

/-- Lemma 22.5. -/
theorem QD.Final.M16Partition : QD.M16Partition.Stmt :=
  QD.M16Partition.proof

/-- Lemma 22.6. -/
theorem QD.Final.M16Tails : QD.M16Tails.Stmt :=
  QD.M16Tails.proof QD.Final.Mass QD.Final.Tails


theorem QD.Final.LagGeneralClaim : QD.LagGeneralClaim.Stmt :=
  QD.LagGeneralClaim.proof QD.Final.PBoundary QD.Final.ExistLag QD.Final.ExistLevel
    QD.Final.ManycentersClaim

/-- Proposition 22.2. -/
theorem QD.Final.Critical : QD.Critical.Stmt :=
  QD.Critical.proof QD.Final.Mass QD.Final.M10Density QD.Final.M16Partition QD.Final.M16Spread
    QD.Final.M16Tails QD.Final.PBoundary QD.Final.PHomog QD.Final.PLimit QD.Final.Narrow
    QD.Final.Shells QD.Final.CsImGClaim QD.Final.ExistLevel QD.Final.LagEventClaim
    QD.Final.LagGeneralClaim QD.Final.Spectral.BorelCalculusAlgebra
    QD.Final.Spectral.BorelCalculusFourier QD.Final.Spectral.BorelCalculusMeasures

/-- Proposition 22.3. -/
theorem QD.Final.Wide : QD.Wide.Stmt :=
  QD.Wide.proof QD.Final.Mass QD.Final.M10Density QD.Final.M16Partition QD.Final.M16Tails
    QD.Final.Blocks QD.Final.PBoundary QD.Final.PHomog QD.Final.PLimit QD.Final.Shells
    QD.Final.CsImGClaim QD.Final.LagEventClaim QD.Final.LagGeneralClaim
    QD.Final.Spectral.BorelCalculusAlgebra QD.Final.Spectral.BorelCalculusFourier
    QD.Final.Spectral.BorelCalculusMeasures

/-- Proposition 3.8. -/
theorem QD.Final.Preparations : QD.Preparations.Stmt :=
  QD.Preparations.proof QD.Final.M16Gaussian QD.Final.M16Spread QD.Final.Critical QD.Final.PHomog
    QD.Final.PLimit QD.Final.Wide QD.Final.DMIdentifyClaim QD.Final.DMIndepClaim QD.Final.AhomExists
    QD.Final.Spectral.BorelCalculusMeasures

/-- `WeakMomentConvergence`. -/
theorem QD.Final.WeakMomentConvergence : QD.WeakMomentConvergence.Stmt :=
  QD.WeakMomentConvergence.proof

/-- `UnboundedSpectral.MultiplicityEquivalence`. -/
theorem QD.Final.Spectral.MultiplicityEquivalence :
    UnboundedSpectral.MultiplicityEquivalence.Stmt :=
  UnboundedSpectral.MultiplicityEquivalence.proof QD.Final.Spectral.BorelCalculusAlgebra
    QD.Final.Spectral.BorelCalculusMeasures QD.Final.Spectral.PurelyACCriterion

/-- `UnboundedSpectral.PurelyACOfBoundedResolvent`. -/
theorem QD.Final.Spectral.PurelyACOfBoundedResolvent :
    UnboundedSpectral.PurelyACOfBoundedResolvent.Stmt :=
  UnboundedSpectral.PurelyACOfBoundedResolvent.proof QD.Final.Spectral.BorelCalculusMeasures
    QD.Final.Spectral.PurelyACCriterion

/-- `UnboundedSpectral.SpectralSupport`. -/
theorem QD.Final.Spectral.SpectralSupport : UnboundedSpectral.SpectralSupport.Stmt :=
  UnboundedSpectral.SpectralSupport.proof QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusAlgebra QD.Final.Spectral.BorelCalculusMeasures

/-- Theorem 2. -/
theorem QD.Final.RandomLocal : QD.RandomLocal.Stmt :=
  QD.RandomLocal.proof QD.Final.Boundaryvalues QD.Final.Coefficients QD.Final.Evolution
    QD.Final.Onelength QD.Final.Preparations QD.Final.DMIndepClaim QD.Final.ExistHamLaw
    QD.Final.WeakMomentConvergence QD.Final.Spectral.BorelCalculusAlgebra
    QD.Final.Spectral.BorelCalculusConvergence QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusFourier QD.Final.Spectral.BorelCalculusMeasures
    QD.Final.Spectral.BorelCalculusUnique QD.Final.Spectral.EssSelfAdjointCriterion
    QD.Final.Spectral.MultiplicityEquivalence QD.Final.Spectral.PurelyACCriterion
    QD.Final.Spectral.PurelyACOfBoundedResolvent QD.Final.Spectral.SpectralMeasureExists
    QD.Final.Spectral.SpectralMeasureUnique QD.Final.Spectral.SpectralSupport
    QD.Final.Spectral.StieltjesInversion QD.Final.Spectral.StoneFormula
    QD.Final.Spectral.UnitaryGroup

/-- `DMScalarClaim`. -/
theorem QD.Final.DMScalarClaim : QD.DMScalarClaim.Stmt :=
  QD.DMScalarClaim.proof QD.Final.PDecay QD.Final.ExistHamLaw
    QD.Final.Spectral.BorelCalculusUnique

/-- `AhomConstantClaim`. -/
theorem QD.Final.AhomConstantClaim : QD.AhomConstantClaim.Stmt :=
  QD.AhomConstantClaim.proof QD.Final.AhomExists

/-- Theorem 1. -/
theorem QD.Final.Main : QD.Main.Stmt :=
  QD.Main.proof QD.Final.Boundaryvalues QD.Final.Coefficients QD.Final.Evolution
    QD.Final.Onelength QD.Final.Preparations QD.Final.RandomLocal QD.Final.DMIndepClaim
    QD.Final.DMScalarClaim QD.Final.AhomConstantClaim QD.Final.ExistHamLaw QD.Final.MscEquationClaim
    QD.Final.WeakMomentConvergence QD.Final.Spectral.BorelCalculusAlgebra
    QD.Final.Spectral.BorelCalculusConvergence QD.Final.Spectral.BorelCalculusExists
    QD.Final.Spectral.BorelCalculusFourier QD.Final.Spectral.BorelCalculusMeasures
    QD.Final.Spectral.BorelCalculusUnique QD.Final.Spectral.EssSelfAdjointCriterion
    QD.Final.Spectral.MultiplicityEquivalence QD.Final.Spectral.PurelyACCriterion
    QD.Final.Spectral.PurelyACOfBoundedResolvent QD.Final.Spectral.SpectralMeasureExists
    QD.Final.Spectral.SpectralMeasureUnique QD.Final.Spectral.SpectralSupport
    QD.Final.Spectral.StieltjesInversion QD.Final.Spectral.StoneFormula
    QD.Final.Spectral.UnitaryGroup
