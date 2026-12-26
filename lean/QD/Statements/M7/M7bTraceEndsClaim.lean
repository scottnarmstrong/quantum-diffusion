module

public import QD.Defs.M1.Matrices
public import QD.Defs.Model.Semicircle

/-!
# Claim `M7bTraceEndsClaim` ((12.4), the two-resolvent entries by the ends): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M7bTraceEndsClaim

/-- **Claim `M7bTraceEndsClaim`** ((12.4)), proof of Proposition 12.1 (inside the proof of Proposition 12.1).

Clause map (paper clause; Lean form; difference and reason):

* "For any two orbital matrices `Y, Y'`": any finite set of sites `σ` (the cube in the paper; the claim is algebraic), any
  `M`, `Y Y' : Matrix (σ × Fin M) (σ × Fin M) ℂ`.
* "`∑_y M^{-1}|Tr(Y_{xy}Y'_{yx})| ≤ M^{-1}‖P_xY‖_HS ‖Y'P_x‖_HS ≤ ‖P_xY‖ ‖Y'P_x‖`": `M^{-1} Tr(Y_{xy}Y'_{yx})` is
  `QD.twoRes Y Y' x y`; `P_x = QD.siteProj M x`; both inequalities, for every site `x`.
* "The column estimate interchanges the two ends": `∑_x ‖twoRes Y Y' x y‖ ≤ M^{-1}‖YP_y‖_HS ‖P_yY'‖_HS ≤ ‖YP_y‖ ‖P_yY'‖`.
  Written out because Proposition 12.1 and Proposition 12.3 use both (Schur's test needs rows and columns).
* At `M = 0` all sides are `0` (Lean's `(0 : ℂ)⁻¹ = 0` matches the empty sums), so no hypothesis `M ≥ 1` is needed.

Uses: Proposition 12.1 (75: rows and columns of `X⁺⁺(b) - X⁺⁺` and of `X' - X`), Proposition 12.3 (125:
band approximation of the two-resolvent matrices and Schur's test for `Ẋ`).

Words of the paper's proof: Cauchy–Schwarz in the trace and the sum over `y`; `rank P_x = M` gives `‖P_xY‖_HS² ≤ M‖P_xY‖²`. -/
def Stmt : Prop :=
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (M : ℕ) (Y Y' : Matrix (σ × Fin M) (σ × Fin M) ℂ),
    (∀ x : σ,
      ∑ y, ‖twoRes Y Y' x y‖ ≤ (M : ℝ)⁻¹ * hsNorm (siteProj M x * Y) * hsNorm (Y' * siteProj M x) ∧
      (M : ℝ)⁻¹ * hsNorm (siteProj M x * Y) * hsNorm (Y' * siteProj M x) ≤
        matOpNorm (siteProj M x * Y) * matOpNorm (Y' * siteProj M x)) ∧
    (∀ y : σ,
      ∑ x, ‖twoRes Y Y' x y‖ ≤ (M : ℝ)⁻¹ * hsNorm (Y * siteProj M y) * hsNorm (siteProj M y * Y') ∧
      (M : ℝ)⁻¹ * hsNorm (Y * siteProj M y) * hsNorm (siteProj M y * Y') ≤
        matOpNorm (Y * siteProj M y) * matOpNorm (siteProj M y * Y'))

end QD.M7bTraceEndsClaim
