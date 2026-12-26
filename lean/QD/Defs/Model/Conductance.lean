module

public import QD.Defs.Model.Lattice
public import Mathlib.Probability.Independence.Basic

/-!
# Conductances, translations, the assumptions (C1)–(C3), the walk matrix `S`

Paper: §1.2:
"On the nearest-neighbor bonds of `ℤ³` we are given random conductances `c = (c_xy)` with `c_xy = c_yx`, and `c_xy = 0` if
`|x-y| ≠ 1`. Fix `c_* ∈ (0, 1/12]` and an integer `R_dep ≥ 1`.
(C1) Stationarity. The law of `c` is invariant under the translations of `ℤ³`.
(C2) Finite range of dependence. For every two sets of bonds whose sets of endpoints are at distance greater than `R_dep`, the
restrictions of `c` to them are independent.
(C3) Ellipticity. Almost surely, `c_xy ≥ c_*` on every nearest-neighbor bond, and `∑_y c_xy ≤ 1/2` at every site `x`.
… The associated walk has the symmetric transition matrix `S` with `S_xy := c_xy` for `x ≠ y` and `S_xx := 1 - ∑_y c_xy`."
Translations: §1.2, `(τ_z c)_xy := c_{x+z,y+z}`.

Encoding. A nearest-neighbour bond of `ℤ³` is `{x, x + e_j}` for exactly one pair `(x, j) ∈ ℤ³ × Fin 3`; a conductance field is
`c : Site → Fin 3 → ℝ` with `c x j = c_{x, x+e_j}`. Symmetry `c_xy = c_yx` and `c_xy = 0` off the bonds are then built in
(`Cond.bond`). The law of `c` is a measure on `Cond` with the product σ-algebra.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD

/-- A conductance field: `c x j = c_{x, x+e_j}` is the conductance of the bond `{x, x + e_j}`. -/
abbrev Cond : Type := Site → Fin 3 → ℝ

/-- The bonds of `ℤ³`: `(x, j)` is the bond `{x, x + e_j}`. -/
abbrev Bond : Type := Site × Fin 3

/-- The two endpoints of a bond. -/
def Bond.endpoints (b : Bond) : Set Site :=
  {b.1, b.1 + coordVec b.2}

/-- The conductance `c_xy` between two sites: `c x j` if `y = x + e_j`, `c y j` if `x = y + e_j`, and `0` if `|x - y| ≠ 1`.
At most one term of the sum is nonzero. It is symmetric in `x, y`. -/
noncomputable def Cond.bond (c : Cond) (x y : Site) : ℝ :=
  ∑ j : Fin 3, ((if y = x + coordVec j then c x j else 0) + (if x = y + coordVec j then c y j else 0))

/-- The total conductance `∑_y c_xy` at the site `x`: the six bonds `{x, x ± e_j}`. -/
def Cond.degree (c : Cond) (x : Site) : ℝ :=
  ∑ j : Fin 3, (c x j + c (x - coordVec j) j)

/-- The translation `(τ_z c)_xy := c_{x+z, y+z}` (paper, §1.2). -/
def translate (z : Site) (c : Cond) : Cond :=
  fun x j => c (x + z) j

/-- The constant field `c_xy = κ` on every bond (the case of Theorem 1, §4). -/
def constCond (κ : ℝ) : Cond :=
  fun _ _ => κ

/-- **(C1) Stationarity**: the law `μ` of `c` is invariant under the translations of `ℤ³`. -/
def IsStationary (μ : Measure Cond) : Prop :=
  ∀ z : Site, μ.map (translate z) = μ

/-- **(C2) Finite range of dependence `R`**: for every two sets of bonds whose sets of endpoints are at Euclidean distance (the
paper fixes `|·|` as the Euclidean norm at §1) greater than `R`, the restrictions of `c` to them are independent under `μ`. Distances between sites are square roots of
integers, so "the distance of the two sets of endpoints is greater than `R`" (an infimum) is the same as "every two endpoints are
at distance greater than `R`", which is the form used. -/
def HasFiniteRange (R : ℕ) (μ : Measure Cond) : Prop :=
  ∀ B₁ B₂ : Set Bond,
    (∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, ∀ p ∈ Bond.endpoints b₁, ∀ q ∈ Bond.endpoints b₂, (R : ℝ) < Site.norm (p - q)) →
      IndepFun (fun c : Cond => fun b : B₁ => c b.1.1 b.1.2) (fun c : Cond => fun b : B₂ => c b.1.1 b.1.2) μ

/-- **(C3) Ellipticity with constant `c_*`**: almost surely, `c_xy ≥ c_*` on every nearest-neighbour bond, and
`∑_y c_xy ≤ 1/2` at every site. -/
def IsElliptic (cstar : ℝ) (μ : Measure Cond) : Prop :=
  ∀ᵐ c ∂μ, (∀ x : Site, ∀ j : Fin 3, cstar ≤ c x j) ∧ ∀ x : Site, c.degree x ≤ 1 / 2

/-- **The law of the conductances under (C1)–(C3)**: `μ` is a probability measure on conductance fields, `c_* ∈ (0, 1/12]`,
`R ≥ 1` is an integer, and `μ` satisfies (C1), (C2) with `R_dep = R`, and (C3) with `c_*`. -/
def IsAdmissibleLaw (μ : Measure Cond) (cstar : ℝ) (R : ℕ) : Prop :=
  IsProbabilityMeasure μ ∧ 0 < cstar ∧ cstar ≤ 1 / 12 ∧ 1 ≤ R ∧
    IsStationary μ ∧ HasFiniteRange R μ ∧ IsElliptic cstar μ

/-- **The walk matrix** `S`: `S_xy = c_xy` for `x ≠ y` and `S_xx = 1 - ∑_y c_xy` (paper, §1.2). -/
noncomputable def walk (c : Cond) (x y : Site) : ℝ :=
  if x = y then 1 - c.degree x else c.bond x y

end QD
