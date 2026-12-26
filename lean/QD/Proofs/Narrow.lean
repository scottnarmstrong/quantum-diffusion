module

public import QD.Statements.M17.Narrow
public import QD.Statements.M10.M10Density
public import QD.Statements.M17.M16Gaussian
public import QD.Statements.M17.M16Inversion
public import QD.Statements.M10.PBoundary
public import QD.Statements.M11.PHomog
public import QD.Statements.M12.PLimit
public import QD.Statements.M13.Rowslattice
public import QD.Statements.M10.CsImGClaim
public import QD.Statements.Exist.ExistLag
public import QD.Statements.Exist.ExistLevel
public import QD.Statements.M13.LagEventClaim
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.SelfAdjointResolvent
public import UnboundedSpectral.Statements.StoneFormula
public import QD.Proofs.Narrow.Assembly

/-!
# Proof of Proposition 21.4 (narrow filters at two sites) 

Unused inputs: `QD.M10Density.Stmt`, `QD.CsImGClaim.Stmt`, `UnboundedSpectral.StoneFormula.Stmt` (Step 3 is done like Step 1, by
one Poisson average of `χ₁χ₂`, so no Stone formula and no Cauchy set are needed).

### Route (file → paper)
* Step 1: `Narrow/Lorentz`, `PoissonCalc`, `Pairing`, `Filter`, `Poisson` (Poisson average at `η = J^{-ν₁/2}/r²`,
  quadratic decay `norm_sub_poisson_le_sq`), `PoissonInput` (Lipschitz constants), `Numeric` (`poissonE`, `poisson_phased`,
  `poisson_prod`, `poissonE_le`).
* Step 2: `Rows` (four sign pairs from Rowslattice), `Inversion` (`step12`, M16Inversion), `Gauss` (M16Gaussian),
  `Swap` (drop the damping, `𝒟_{M,J} → 𝒟_M`), `Fourier`, `Bound` (`form12`, `integrable_target`).
* Step 3: `Constant` (`step3`), `Compare` (`norm_imRes_block_sub_le`, `lor_vecAt_le`), `Bound` (`form3`).
* Blocks: `Block`, `Tuple` (`block12`, `block3`), `Event` (`tuple_list`, `tuple_const`: each error `≤ δKJ^{-199σ}`, `Powers`),
  `Combine` (`chi_consts`, `tuple_full`).
* Events: `Good`, `GoodProb` (`HeightEv`, `holdsWHP_height` from PBoundary at `D = 1200B`), Rowslattice,
  LagEventClaim at `l = 0` (lag `j₀` from ExistLag), combined by `QD.Lib.HoldsWHPOps.holdsWHP_and`.
* Coefficients: `Coeff` (`loewner_diffusionOf`, `vmin`), `Matrices` (`dm_facts`: PHomog, PLimit's rate and uniqueness,
  M16Gaussian).
* `Assembly` (`narrow`): prefixes (min/max of Rowslattice, LagEventClaim, `holdsWHP_height`, PHomog, PLimit),
  `cD = min(cD_rows, cD_lag, c_limit)`, `Lf' M r = if M₁ ≤ M then Lf M r else []`, large `J` via
  `QD.Lib.LengthLarge.eventually_forall_lengthJ`.
-/

@[expose] public section

/-- **Proposition 21.4**. -/
theorem QD.Narrow.proof : QD.M10Density.Stmt → QD.M16Gaussian.Stmt → QD.M16Inversion.Stmt → QD.PBoundary.Stmt →
    QD.PHomog.Stmt → QD.PLimit.Stmt → QD.Rowslattice.Stmt → QD.CsImGClaim.Stmt → QD.ExistLag.Stmt →
    QD.ExistLevel.Stmt → QD.LagEventClaim.Stmt → UnboundedSpectral.BorelCalculusMeasures.Stmt →
    UnboundedSpectral.SelfAdjointResolvent.Stmt → UnboundedSpectral.StoneFormula.Stmt → QD.Narrow.Stmt :=
  fun _ hG hInv hPB hPH hPL hRows _ hExistLag hLev hLag hM hSA _ =>
    QD.Narrow.narrow hG hInv hPB hPH hPL hRows hExistLag hLev hLag hM hSA
