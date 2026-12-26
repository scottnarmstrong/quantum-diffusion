module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Matrices
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import QD.Defs.Setting.Boundary

/-!
# The imaginary parts `η_J`, the boxes `𝒜_J(x)`, and the events `Ω_j(x)` of one interval (§15)

Sources: §15.2 ("For the passage to the boundary, let `η_J := J^{-12}`,
`𝒜_J(x) := {x' ∈ ℤ³ : |x' - x|_∞ ≤ J^{120}}`"), Lemma 15.5 ((15.6), (15.7), (15.8),
"The estimates hold also with the indices reversed. At `J = J_0` the two bounds in (15.7) can be replaced by fixed positive
constants, and (15.9)"), proof of Proposition 15.2 ("Let `Ω_j(x)` be the event that the bounds of Lemma 15.5 hold at `J_j` about
`x`,
including the improved bounds when `j = 0`").

The infinite-volume resolvent `G^∞(z)` enters through a Borel functional calculus `Φ` of the closure of `H` (asserted by the
statements), as in `QD/Defs/Setting/Boundary.lean`: its blocks are `QD.latticeResolventBlock Φ z y x`, read as `M × M` matrices,
with the operator norm `QD.matOpNorm` and the imaginary part `QD.matImPart`; the boundary blocks `G^∞_{xy}(E+i0)` of §15 are
`QD.IsBoundaryBlock Φ E x y` of the same file. The spectral parameter `E + iη` is `(E : ℂ) + (η : ℂ) * I`.
-/

@[expose] public section

open scoped ComplexOrder

namespace QD

variable {M : ℕ}

/-- `η_J = J^{-12}` (§15.2). -/
noncomputable def etaOf (J : ℝ) : ℝ :=
  J ^ (-12 : ℝ)

/-- The box `{x' ∈ ℤ³ : |x' - x|_∞ ≤ R}`; with `R = J^{120}` it is `𝒜_J(x)` (§15.2). -/
def boxAround (x : Site) (R : ℝ) : Set Site :=
  {x' | (supDist x' x : ℝ) ≤ R}

/-- The bounds of Lemma 15.5 at the length `J` about the source `x`, for the resolvent `G^∞` of the calculus
`Φ`, the bulk interval `I'`, the structural parameters `B`, `ν₀` and the constant `C` of (15.6): for `E ∈ I'`, `η_{J^B} ≤ η ≤ η_J`,
`x' ∈ 𝒜_J(x)` and `y ∈ ℤ³`, in both orientations of the blocks,
* (15.6) `‖G_{yx'}(E+iη) - G_{yx'}(E+iη_J)‖ ≤ C J^{-1/4}`;
* (15.7) `‖G_{yx'}(E+iη)‖ ≤ 2J^{ν₀}` and `[Im G]_{x'x'}(E+iη) ⪰ ½ J^{-ν₀} Id`;
* (15.8) for `|y - x'|_∞ ≥ J^{100}`, `‖G_{yx'}(E+iη_{J^B})‖ ≤ 2J^{-25}`.
At `J = J_j` this is the event `Ω_j(x)` of the proof of Proposition 15.2 for `j ≥ 1`; at `j = 0` add `QD.StripBoundsBase`. -/
def StripBounds (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (I' : Set ℝ) (B ν₀ C J : ℝ) (x : Site) : Prop :=
  ∀ E ∈ I', ∀ η : ℝ, etaOf (J ^ B) ≤ η → η ≤ etaOf J → ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), ∀ y : Site,
    matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x' -
        latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) y x') ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
    matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' y -
        latticeResolventBlock Φ ((E : ℂ) + (etaOf J : ℂ) * Complex.I) x' y) ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
    matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x') ≤ 2 * J ^ ν₀ ∧
    matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' y) ≤ 2 * J ^ ν₀ ∧
    Matrix.PosSemidef (matImPart (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x') -
      (((1 / 2 : ℝ) * J ^ (-ν₀) : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
    ((J ^ (100 : ℝ) ≤ (supDist y x' : ℝ)) →
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) y x') ≤ 2 * J ^ (-25 : ℝ) ∧
      matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (etaOf (J ^ B) : ℂ) * Complex.I) x' y) ≤ 2 * J ^ (-25 : ℝ))

/-- The improved bounds of Lemma 15.5 at `J = J₀`, with the fixed constants `C₀` (block bound), `c₀`
(lower bound of the imaginary diagonal blocks) and the constant `C` of (15.9): for `E ∈ I'`, `η_{J^B} ≤ η ≤ η_J`,
`x' ∈ 𝒜_J(x)` and `y ∈ ℤ³`, `‖G_{yx'}(E+iη)‖ ≤ C₀` in both orientations, `[Im G]_{x'x'}(E+iη) ⪰ c₀ Id` and
`|M⁻¹ Tr G_{x'x'}(E+iη) - msc(E+i0)| ≤ C M^{-0.46}`. -/
def StripBoundsBase (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (I' : Set ℝ) (B C₀ c₀ C J : ℝ) (x : Site) : Prop :=
  ∀ E ∈ I', ∀ η : ℝ, etaOf (J ^ B) ≤ η → η ≤ etaOf J → ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), ∀ y : Site,
    matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) y x') ≤ C₀ ∧
    matOpNorm (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' y) ≤ C₀ ∧
    Matrix.PosSemidef (matImPart (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x') -
      ((c₀ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) ∧
    ‖(M : ℂ)⁻¹ * (latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x' x').trace - mscBoundary E‖ ≤
      C * (M : ℝ) ^ (-(0.46 : ℝ))

end QD
