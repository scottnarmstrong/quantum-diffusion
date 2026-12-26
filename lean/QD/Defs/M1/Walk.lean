module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Matrices
public import Mathlib.Order.Partition.Finpartition

/-!
# The walk on a cube, grids and their averages, matrices of finite range (§§3, 5, 6)

A finite set of sites `Λ : Finset (Fin 3 → ℤ)` is used as an index type (its elements `x : Λ`, with `x.1 : Fin 3 → ℤ`).
The conductance field is `c : QD.Cond` (`QD/Defs/Model/Conductance.lean`), with `c_{xy} = c.bond x y`; statements assert
(C3) for it.

Sources: §3.1 (the walk on a cube, grids of level `j`, cells), §1.2 (the walk
`S` on `ℤ³`), §5.5 (a grid is a partition into nonempty cells; `𝒬` averages on each cell) 
(range one), §6.6 (range `n'`) (means on boxes).
-/

@[expose] public section

namespace QD

variable {M : ℕ}

/-- The transition matrix `S` of the walk on a finite set of sites `Λ` (§3.1): the walk keeps the bonds inside
`Λ` and adds the conductance of every bond that leaves `Λ` to the holding probability of its endpoint. With
`S_{xx} = 1 - ∑_y c_{xy}` on `ℤ³` (§1.2) this gives `S^Λ_{xy} = c_{xy}` for `x ≠ y` in `Λ` and
`S^Λ_{xx} = 1 - ∑_{y ∈ Λ, y ≠ x} c_{xy}`, with `c_{xy} = c.bond x y` (walk `QD.walk c` restricted, off the
diagonal). -/
noncomputable def walkMatrix (c : Cond) (Λ : Finset (Fin 3 → ℤ)) : Matrix Λ Λ ℝ :=
  fun x y => if x = y then 1 - ∑ y' ∈ Λ.erase x.1, c.bond x.1 y' else c.bond x.1 y.1

/-- An orbital matrix on `Λ` has range one: its blocks vanish except at sites and on nearest-neighbour bonds
(§3.1, "with blocks only at sites and on nearest-neighbor bonds"). -/
def IsRangeOne {Λ : Finset (Fin 3 → ℤ)} (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y : Λ, x ≠ y → ¬ IsNNBond x.1 y.1 → block Z x y = 0

/-- An orbital matrix on `Λ` has range `r`: its blocks vanish at `ℓ^∞` distances greater than `r` (§6.6). Note: range
`1` in this sense allows diagonal neighbours, unlike `QD.IsRangeOne`. -/
def OrbHasRange {Λ : Finset (Fin 3 → ℤ)} (r : ℝ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y : Λ, r < supDist x.1 y.1 → block Z x y = 0

/-- A site matrix on `Λ` has range `r`: its entries vanish at `ℓ^∞` distances greater than `r` (§6.6). -/
def SiteHasRange {Λ : Finset (Fin 3 → ℤ)} (r : ℝ) (Z : Matrix Λ Λ ℂ) : Prop :=
  ∀ x y : Λ, r < supDist x.1 y.1 → Z x y = 0

/-- The averaging matrix `𝒬` of a grid, i.e. of a partition `𝒢` of `Λ` into nonempty cells (§5.5):
`𝒬ₓᵧ = |Q|⁻¹` if `x, y` lie in the same cell `Q`, and `0` otherwise. -/
noncomputable def cellAverage {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ) : Matrix Λ Λ ℂ :=
  fun x y => if 𝒢.part x.1 = 𝒢.part y.1 then ((𝒢.part x.1).card : ℂ)⁻¹ else 0

/-- The mean `|Q|⁻¹ ∑_{x ∈ Q} f(x)` of a real site function on `Λ` over a set `Q ⊆ Λ` of sites, for the uniform probability
measure on `Q` (§3.1; `f_Q` of §6.6). It sums over the sites of `Λ ∩ Q` and divides by `|Q|`:
statements reading it assert `Q ⊆ Λ` and `Q` nonempty. -/
noncomputable def boxMean {Λ : Finset (Fin 3 → ℤ)} (Q : Finset (Fin 3 → ℤ)) (f : Λ → ℝ) : ℝ :=
  (∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), f x) / Q.card

/-- The indicator `𝟙_Q` of a set of sites, as a site vector on `Λ` (§6.6). -/
def indicator {Λ : Finset (Fin 3 → ℤ)} (Q : Finset (Fin 3 → ℤ)) : Λ → ℂ :=
  fun x => if x.1 ∈ Q then 1 else 0

/-- The projection `P_Q = ∑_{x ∈ Q} Pₓ` of the orbital space onto the sites of `Q` (Lemma 6.4). -/
def orbProjSet {Λ : Finset (Fin 3 → ℤ)} (M : ℕ) (Q : Finset (Fin 3 → ℤ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.diagonal fun p => if p.1.1 ∈ Q then 1 else 0

end QD
