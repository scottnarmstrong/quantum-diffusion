module

public import QD.Proofs.ItoFormula.Final

/-!
# Proof of `QD.ItoFormula.Stmt`

`ItoFormula`. Itô's formula for a `C²` function on an open set, up to a stopping time, from a deterministic
starting time, assuming the existence and calculus of the Itô integral (`QD.ItoIntegralExists.Stmt`).

Route (helpers under `QD/Proofs/ItoFormula/`): the integrand `1_{s₀ ≤ s ≤ τ} Dφ(X_s)σᵢ(s)` is progressive and square integrable,
so it has an Itô integral `Nφ`, which vanishes at `s₀`. For each coordinate `ℓ` of `F`, the coordinates of `N` and `ℓ ∘ Nφ`
form a joint Itô family; localization at exit times of compact subsets of `U` and the brackets, a `C²` cutoff, Taylor
expansion along dyadic grids and `L²` estimates on the martingale sums prove the real formula for `ℓ ∘ φ` at each fixed time,
then at all times of `[s₀, τ]` since both sides are continuous. The coordinates assemble to the vector formula.
-/

@[expose] public section

theorem QD.ItoFormula.proof : QD.ItoIntegralExists.Stmt → QD.ItoFormula.Stmt :=
  QD.ItoFormula.main
