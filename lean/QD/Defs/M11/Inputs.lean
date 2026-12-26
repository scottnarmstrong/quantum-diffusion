module

public import QD.Defs.M10.Coupling
public import QD.Defs.M11.Cube
public import QD.Defs.Setting.Lengths
public import QD.Defs.M1.Semicircle
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure

/-!
# The inputs of §16, their law and translations, the cube matrices they determine, input radius, the masses `ϖ_J(x)`

Sources: §16.1 ("For every `x ∈ ℤ³`, compute `ϖ_x` at this latter parameter on the cube of side length
`⌈J^{100}⌉` centered at `x`, rounding the lower corner down in each coordinate. … Let `ϖ_J(x)` be the result clipped to the interval
`[1 - M^{-0.40} log(eM), 1 + M^{-0.40} log(eM)]`. The cubes use the same conductances and driving Brownian motions. These are our
inputs. A site carries only its Brownian motions. … A stationary field evaluated at `x` is a function of the inputs translated by
`x`."), §16.2 ("at time `s_J` the Gaussian inputs can be taken to be `W_ι(s_J)/√s_J` with the corresponding variance factors at
`s_J`") (input radius), §16.3 (the solution used for `ϖ_J` is the one of Proposition 5.1), proof of Proposition 16.1 ("One may use
only the
conductances and the standardized Brownian values at `s_J`").

* `QD.Input M = Cond × (LatticeDirection M → ℝ)`: the conductances and the standardized Gaussian values `w_ι = W_ι(s_J)/√s_J` of
  the lattice directions (`QD.LatticeDirection`). `QD.inputLaw μ = μ ⊗ N(0,1)^{⊗}`: the conductances have the law `μ` and
  are independent of the Brownian motions.
* `QD.inputShift z`: the translation by `z` (`(τ_z c)_{xy} = c_{x+z,y+z}`, and the same for the directions).
* `QD.cubeInputOf c w Λ s = √s ∑_ι w_ι V_ι`: the cube matrix `H^Λ_s` with `W_ι(s) = √s w_ι` (`QD.hermitianBM`).
* `QD.HasInputRadius R F`.
* The upper solutions on the auxiliary cubes are characterized, not chosen: `QD.IsUpperSolutionChoice s z sol` says that `sol`
  gives, on every cube and input, an upper solution at `(s, z)` whenever one exists; statements quantify over every such `sol`.
  By uniqueness (Proposition 5.1) all of them agree on Hermitian inputs, which is the paper's object.
* `QD.auxMass sol E J ω x = ϖ_J(x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD

variable {M : ℕ}

/-- The inputs of §16 (§16.1, §16.2, proof of Proposition 16.1): a conductance field and one real number `w_ι` for each
lattice direction (the
standardized Brownian value `W_ι(s_J)/√s_J`). -/
abbrev Input (M : ℕ) : Type :=
  Cond × (LatticeDirection M → ℝ)

/-- The law of the inputs (§16.2, "Let `W_ι` be independent standard real Brownian motions, independent also of `c`"): the law
`μ` of the conductances times independent standard Gaussians for the directions. -/
noncomputable def inputLaw (μ : Measure Cond) : Measure (Input M) :=
  μ.prod (Measure.infinitePi fun _ : LatticeDirection M => gaussianReal 0 1)

/-- The translation of a lattice direction by `z` (its site, or the initial site of its bond, moves by `z`). -/
def LatticeDirection.shift (z : Site) : LatticeDirection M → LatticeDirection M
  | .inl (x, a) => .inl (x + z, a)
  | .inr (.inl (p, r)) => .inr (.inl (⟨(p.1.1 + z, p.1.2.1, p.1.2.2), p.2⟩, r))
  | .inr (.inr ((x, j), a, b, r)) => .inr (.inr ((x + z, j), a, b, r))

/-- The translation of the inputs by `z` (§16.1, "A stationary field evaluated at `x` is a function of the inputs translated
by `x`"): `(τ_z c)_{xy} = c_{x+z,y+z}` (`QD.translate`) and `(τ_z w)_ι = w_{ι+z}`. -/
def inputShift (z : Site) (ω : Input M) : Input M :=
  (translate z ω.1, fun ι => ω.2 (LatticeDirection.shift z ι))

/-- The site of a lattice direction: the site of a site direction, the initial site `x` of a bond direction of `{x, x + e_j}`. -/
def LatticeDirection.site : LatticeDirection M → Site
  | .inl (x, _) => x
  | .inr (.inl (p, _)) => p.1.1
  | .inr (.inr ((x, _), _)) => x

/-- A lattice direction is carried by a site within distance `R` of `x`, or by a bond with an endpoint within distance `R` of
`x` (Euclidean distance, §1). -/
def LatticeDirection.IsNear (R : ℝ) (x : Site) : LatticeDirection M → Prop
  | .inl (y, _) => Site.norm (y - x) ≤ R
  | .inr (.inl (p, _)) => Site.norm (p.1.1 - x) ≤ R
  | .inr (.inr ((y, j), _)) => Site.norm (y - x) ≤ R ∨ Site.norm (y + coordVec j - x) ≤ R

/-- Two inputs agree on the sites within distance `R` of `x` and on the bonds with at least one endpoint there: the conductances
of these bonds and the Gaussian values of their directions and of the directions of these sites (§16.2, "its value at `x` uses
only sites within distance `R_in` of `x` and bonds with at least one endpoint there"; §16.1, "A site carries only its Brownian
motions"). -/
def InputsAgreeNear (R : ℝ) (x : Site) (ω ω' : Input M) : Prop :=
  (∀ (y : Site) (j : Fin 3), (Site.norm (y - x) ≤ R ∨ Site.norm (y + coordVec j - x) ≤ R) → ω.1 y j = ω'.1 y j) ∧
    ∀ ι : LatticeDirection M, ι.IsNear R x → ω.2 ι = ω'.2 ι

/-- A stationary field `F` (its value at the origin, a function of the inputs) has input radius `R` (§16.2): its value uses only
the inputs of the sites within distance `R` of the origin and of the bonds with at least one endpoint there. Its value at `x`,
`F (inputShift x ω)`, then uses only the inputs near `x`. -/
def HasInputRadius {V : Type*} (R : ℝ) (F : Input M → V) : Prop :=
  ∀ ω ω' : Input M, InputsAgreeNear R 0 ω ω' → F ω = F ω'

/-- The cube matrix `H^Λ_s = ∑_ι V_ι W_ι(s)` (`QD.hermitianBM`, §6.1) with `W_ι(s) = √s w_ι` (§16.2) and the walk
`S^Λ = QD.walkMatrix c Λ` of the cube. -/
noncomputable def cubeInputOf (c : Cond) (w : LatticeDirection M → ℝ) (Λ : Finset Site) (s : ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ((√s : ℝ) : ℂ) • ∑ ι : CubeDirection Λ M, ((w ι.toLattice : ℝ) : ℂ) • direction (walkMatrix c Λ) ι

/-- A choice of trace fields on all cubes and inputs, for the auxiliary cubes of §16. -/
abbrev UpperSolMap (M : ℕ) : Type :=
  Cond → (Λ : Finset Site) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Λ → ℂ

/-- `sol` gives the upper solution at `(s, z)` (`QD.IsUpperSolution` for the cube walk) on every cube and input for which
one exists (§16.3, "The positive branch used to compute `ϖ_J` always exists by Proposition 5.1"; at the nonreal
parameter `E + iJ^{-10}` it is the solution with `Im g ≥ 0`). Unique by Proposition 5.1, so all such `sol`
agree on Hermitian inputs; statements quantify over every such `sol`. -/
def IsUpperSolutionChoice (s : ℝ) (z : ℂ) (sol : UpperSolMap M) : Prop :=
  ∀ (c : Cond) (Λ : Finset Site) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
    (∃ g, IsUpperSolution H' (walkMatrix c Λ) s z g) → IsUpperSolution H' (walkMatrix c Λ) s z (sol c Λ H')

/-- The spectral parameter `E + iJ^{-10}` of the local computations of §16 (§16.1, §16.3). -/
noncomputable def auxParam (E J : ℝ) : ℂ :=
  (E : ℂ) + ((J ^ (-10 : ℝ) : ℝ) : ℂ) * Complex.I

/-- The auxiliary cube of side `⌈J^{100}⌉` centred at the point `p` (§16.1, §16.3). -/
noncomputable def auxCube (J : ℝ) (p : Fin 3 → ℝ) : Finset Site :=
  cubeCenteredAt p ⌈J ^ (100 : ℝ)⌉₊

/-- The mass `ϖ_J(x)` (§16.1) at the inputs `ω`: on the auxiliary cube `Λ` centred at `x`, with the input
`H' = H^Λ_{s_J}` and the trace field `g = sol c Λ H'` (the upper solution at `E + iJ^{-10}`, asserted by statements through
`QD.IsUpperSolutionChoice (timeOf J) (auxParam E J) sol`), the transpose sum `ϖ = Tᵗ𝟙` of
`T = Id + diag(Im g/v_*(E) - 𝟙)𝒬` at the centre, clipped to `[1 - M^{-0.40} log(eM), 1 + M^{-0.40} log(eM)]`. -/
noncomputable def auxMass (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (x : Site) : ℝ :=
  let Λ := auxCube J fun i => (x i : ℝ)
  let g := sol ω.1 Λ (cubeInputOf ω.1 ω.2 Λ (timeOf J))
  clipTo (1 - massClipRadius M) (1 + massClipRadius M)
    (siteValue (transposeSum (slidingTransform (slidingAverage Λ (ellOf J)) (massRatio g (vStarReal E)))) x).re

/-- `ρ_J = 𝔼 ϖ_J(0)` ((16.3), §16.1) under the law `P` of the inputs (`QD.inputLaw μ`). -/
noncomputable def massJ (P : Measure (Input M)) (sol : UpperSolMap M) (E J : ℝ) : ℝ :=
  ∫ ω, auxMass sol E J ω 0 ∂P

end QD
