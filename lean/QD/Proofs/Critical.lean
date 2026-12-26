module

public import QD.Proofs.Critical.Main
public import QD.Statements.M10.M10Density
public import QD.Statements.M10.PBoundary
public import QD.Statements.M12.PLimit
public import QD.Statements.M10.CsImGClaim
public import QD.Statements.M13.LagEventClaim
public import QD.Statements.M13.LagGeneralClaim
public import UnboundedSpectral.Statements.BorelCalculusFourier
public import UnboundedSpectral.Statements.BorelCalculusMeasures

/-!
# Proof of Proposition 22.2 (Critical widths)  

Target (17 inputs) `QD.Critical.proof`, proved by `QD.Critical.main` (`Critical/Main.lean`) from Mass, M16Partition, M16Spread,
M16Tails, PHomog, Narrow, Shells, ExistLevel, BorelCalculusAlgebra. Unused: M10Density, PBoundary, PLimit, CsImGClaim,
LagEventClaim, LagGeneralClaim, BorelCalculusFourier, BorelCalculusMeasures (the bound on `Im G` comes from Mass's
`ShellBoundsWith`, `‖Y E‖ ≤ K`).

## Library modules (general steps

## Helper modules `QD/Proofs/Critical/`
`Tests`, `Levels` (the tests handed to Proposition 21.4), `Algebra`, `Prefix`, `Asymptotics`, `Scales` (widths, level growth,
the
diffusion matrix, moments of `ρ_t`, the final count), `Blocks`, `Core` (Steps 2–3), `Measures`, `Final` (Steps 5–6),
`Realization` (one realization), `Point` (shell facts), `Key` (`realization` at the level of `r`), `Pointwise` (one point),
`Main` (prefixes, constants, intersection of the events).
-/

@[expose] public section

namespace QD.Critical

/-- **Proposition 22.2**. -/
theorem proof : QD.Mass.Stmt → QD.M10Density.Stmt → QD.M16Partition.Stmt → QD.M16Spread.Stmt → QD.M16Tails.Stmt →
    QD.PBoundary.Stmt → QD.PHomog.Stmt → QD.PLimit.Stmt → QD.Narrow.Stmt → QD.Shells.Stmt → QD.CsImGClaim.Stmt →
    QD.ExistLevel.Stmt → QD.LagEventClaim.Stmt → QD.LagGeneralClaim.Stmt → UnboundedSpectral.BorelCalculusAlgebra.Stmt →
    UnboundedSpectral.BorelCalculusFourier.Stmt → UnboundedSpectral.BorelCalculusMeasures.Stmt → QD.Critical.Stmt :=
  fun hMass _ hPart hSpread hTails _ hHomog _ hNarrow hShells _ hLevel _ _ hAlg _ _ =>
    main hMass hPart hSpread hTails hHomog hNarrow hShells hLevel hAlg

end QD.Critical
