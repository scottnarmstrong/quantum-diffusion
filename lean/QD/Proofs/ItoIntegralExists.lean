module

public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.ItoIntegralExists.Vector

/-!
# Proof of `QD.ItoIntegralExists.Stmt`

`ItoIntegralExists`. Existence, uniqueness, invariance, linearity and stopping of the Itô integral against a finite
Brownian family.

Route (helpers under `QD/Proofs/ItoIntegralExists/`): elementary integrals on dyadic grids and their `L²` isometry and brackets
(`Cells`, `Simple`, `SimpleInt`); density of simple integrands in `H²` and a weak maximal inequality give the continuous `H²`
integral (`Density`, `Maximal`, `H2`, `H2b`), which commutes with stopping (`Stop`, by a continuous-time optional stopping theorem
in `OST`). For a locally square integrable integrand, the truncated energy `A_t` is right-continuous, so its level-crossing times
`θ n` are stopping times without usual conditions (`Trunc`); the `H²` integrals of the integrand stopped at `θ n` glue into a
progressive process satisfying the characterization (`Construct`, `Char`, normal forms of local martingales in `NF`). Uniqueness:
orthogonality against stopped simple integrals and `L²` limits (`Orth`, `Unique`, `UniqueChar`). The real clauses (`RealClauses`)
and the vector case through a basis (`Vector`) follow.
-/

@[expose] public section

theorem QD.ItoIntegralExists.proof : QD.ItoIntegralExists.Stmt := by
  intro Ω mΩ P ℱ κ _ W hW E _ _ _
  exact ⟨fun B hB hint ↦ QD.ItoIntegralExists.exists_ito hW hB hint,
    fun B I I' hI hI' ↦ QD.ItoIntegralExists.unique_ito hW hI hI',
    fun B B' I I' hae hI hI' ↦ QD.ItoIntegralExists.congr_ito hW hae hI hI',
    fun B B' I I' a a' hI hI' ↦ QD.ItoIntegralExists.lin_ito hW a a' hI hI',
    fun B I τ hτ hI ↦ QD.ItoIntegralExists.stop_ito hW hτ hI⟩
