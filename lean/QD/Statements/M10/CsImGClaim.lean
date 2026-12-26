module

public import QD.Defs.M10.Coupling
public import QD.Defs.Setting.Boundary
public import UnboundedSpectral.Defs.Calculus

/-!
# Claim `CsImGClaim` (§15.3, Cauchy–Schwarz for the boundary form): the exact statement
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped NNReal

namespace QD.CsImGClaim

/-- **Claim `CsImGClaim`**, §15.3 ("By Cauchy–Schwarz in this positive form, for all `x, y` and `E ∈
I`, `‖[Im G^∞]_xy(E+i0)‖² ≤ ‖[Im G^∞]_xx(E+i0)‖ ‖[Im G^∞]_yy(E+i0)‖`").

Clause map (paper clause; Lean form; difference and reason):

* "this positive form": the almost sure event of Lemma 15.6 (`QD.M10Density`), in its setting: `c_*`, `I' = [a,b]`, `I =
  [a',b']` in its interior, `∃ M₀, ∀ M ≥ M₀`, the realization `H = latticeBM cf W 1`, `∀ᵐ ω`, every calculus `Φ`.
* "for all `x, y` and `E ∈ I`": for all boundary blocks `G_xy, G_yx, G_xx, G_yy` at `E + i0` (`QD.IsBoundaryBlock`; they exist on
  this event by `BoundaryAsClaim`, and the claim asserts their existence for non-vacuity),
  `‖(2i)^{-1}(G_xy - G_yx^*)‖² ≤ ‖Im G_xx‖
  ‖Im G_yy‖` (`matOpNorm`, `QD.matImPart`).

Satisfiable: as for `QD.PBoundary`.

Uses: Proposition 22.2, Proposition 21.4, Proposition 22.3 (off-diagonal blocks of `Im G(E+i0)` bounded by the diagonal ones).

Words of the paper's justification: Cauchy–Schwarz in the positive form of Lemma 15.6. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a a' b' b : ℝ, -2 < a → a < a' → a' ≤ b' → b' < b → b < 2 →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
      ∀ x y : Site, ∀ E ∈ Set.Icc a' b',
        (∃ Bxy, IsBoundaryBlock Φ E x y Bxy) ∧
        ∀ Bxy Byx Bxx Byy, IsBoundaryBlock Φ E x y Bxy → IsBoundaryBlock Φ E y x Byx →
          IsBoundaryBlock Φ E x x Bxx → IsBoundaryBlock Φ E y y Byy →
          matOpNorm ((2 * Complex.I)⁻¹ • (Bxy - Byx.conjTranspose)) ^ 2 ≤
            matOpNorm (matImPart Bxx) * matOpNorm (matImPart Byy)

end QD.CsImGClaim
