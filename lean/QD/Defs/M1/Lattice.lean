module

public import Mathlib.Data.Pi.Interval
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Data.Int.Interval
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import QD.Defs.Model.Conductance

/-!
# Sites, boxes, cubes and the folding of `ℤ³` (§§3, 5)

Sites are points of `ℤ³`, written `Fin 3 → ℤ` (`QD.Site`; coordinates `x 0, x 1, x 2` for the paper's `x₁, x₂, x₃`).
The coordinate vectors are `QD.coordVec`, conductance fields `QD.Cond` (`QD/Defs/Model`).
Source: §3.1, §5, proof of Lemma 5.5.

* `QD.supDist`: the distance `|x - y|_∞`.
* `QD.IsNNBond`: nearest-neighbour bond (`|x - y| = 1`, §1.2).
* `QD.box`, `QD.IsBox`, `QD.boxSide`: a box is a product of three intervals of sites.
* `QD.cube`, `QD.IsCubeOfSide`: a cube of side `n` is a translate of `{1,…,n}³`.
* `QD.foldCoord`, `QD.fold`, `QD.foldedConductance`: the folding `φ : ℤ³ → Λ` by the reflections in the six planes at distance
  `1/2` outside the faces of `Λ`, and the conductances of the folded walk `S̃`.
-/

@[expose] public section

namespace QD

/-- The `ℓ^∞` distance `|x - y|_∞ = maxᵢ |xᵢ - yᵢ|` between two sites (§5). -/
def supDist (x y : Fin 3 → ℤ) : ℕ :=
  Finset.univ.sup fun i => (x i - y i).natAbs

/-- `x` and `y` are the endpoints of a nearest-neighbour bond of `ℤ³`: `|x - y| = 1`, i.e. they differ by one in exactly one
coordinate (§1.2). -/
def IsNNBond (x y : Fin 3 → ℤ) : Prop :=
  ∑ i, (x i - y i).natAbs = 1

instance instDecidableIsNNBond (x y : Fin 3 → ℤ) : Decidable (IsNNBond x y) :=
  inferInstanceAs (Decidable (_ = _))

/-- The box `∏ᵢ {loᵢ, …, hiᵢ}` of sites (§3.1: "a box is a product of three intervals of sites"). -/
def box (lo hi : Fin 3 → ℤ) : Finset (Fin 3 → ℤ) :=
  Finset.Icc lo hi

/-- `Q` is a box: a product of three nonempty intervals of sites (§3.1). -/
def IsBox (Q : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Q = box lo hi

/-- The side length `hiᵢ - loᵢ + 1` (number of sites) of the box `box lo hi` in the coordinate `i`. -/
def boxSide (lo hi : Fin 3 → ℤ) (i : Fin 3) : ℤ :=
  hi i - lo i + 1

/-- `Q` is a box all of whose sides have at least `ℓ` sites ("a box with sides at least `ℓ`", Definition 3.1). -/
def IsBoxWithSidesAtLeast (ℓ : ℝ) (Q : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Q = box lo hi ∧ ∀ i, ℓ ≤ (boxSide lo hi i : ℝ)

/-- `Q` is a box all of whose sides have at most `ℓ` sites (Lemma 6.8). -/
def IsBoxWithSidesAtMost (ℓ : ℝ) (Q : Finset (Fin 3 → ℤ)) : Prop :=
  ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Q = box lo hi ∧ ∀ i, (boxSide lo hi i : ℝ) ≤ ℓ

/-- The cube `a + {1, …, n}³` (§3.1: "A cube of side `n` is a translate `Λ` of `{1,…,n}³`"). -/
def cube (a : Fin 3 → ℤ) (n : ℕ) : Finset (Fin 3 → ℤ) :=
  box (fun i => a i + 1) (fun i => a i + n)

/-- `Λ` is a cube of side `n` (§3.1). -/
def IsCubeOfSide (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) : Prop :=
  ∃ a : Fin 3 → ℤ, Λ = cube a n

/-- The indexed family `(Q i)_{i ∈ ι}` of sets of sites has overlap at most `m`: every site lies in `Q i` for at most `m` indices
`i` (Lemma 6.8, "boxes `Q` … of overlap at most `m`"; Proposition 6.10, the family `(U_i)_U` indexed by `U`). Indices are counted,
not distinct sets: two indices carrying the same box count twice. A set `𝒬` of boxes is the family `ι = 𝒬`, `Q = Subtype.val`. -/
def HasOverlapAtMost {ι : Type*} [Fintype ι] (m : ℕ) (Q : ι → Finset (Fin 3 → ℤ)) : Prop :=
  ∀ x : Fin 3 → ℤ, (Finset.univ.filter fun i => x ∈ Q i).card ≤ m

/-- The folding of `ℤ` onto `{lo+1, …, lo+n}` by the reflections in the points `lo + 1/2 + k n`, `k ∈ ℤ` (one coordinate of the
folding `φ` of the proof of Lemma 5.5). With `u = (t - (lo+1)) mod 2n`, it is `lo + 1 + u` for `u < n` and `lo + 2n - u`
otherwise.
Meaningful for `n ≥ 1`. -/
def foldCoord (lo : ℤ) (n : ℕ) (t : ℤ) : ℤ :=
  let u := (t - (lo + 1)) % (2 * (n : ℤ))
  if u < n then lo + 1 + u else lo + 2 * n - u

/-- The folding `φ : ℤ³ → a + {1,…,n}³` of `ℤ³` onto the cube `cube a n` by the reflections in the six planes at distance `1/2`
outside its faces and their images (proof of Lemma 5.5). -/
def fold (a : Fin 3 → ℤ) (n : ℕ) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun i => foldCoord (a i) n (x i)

/-- The conductances of the folded walk `S̃` on `ℤ³` (proof of Lemma 5.5): a bond whose endpoints have distinct images receives the
conductance of the image bond; a bond `{x, y}` (differing in the coordinate `i`) whose endpoints have the same image `y'` crosses a
reflecting plane `aᵢ + 1/2 + k n` with `k = (min(xᵢ, yᵢ) - aᵢ) / n`, whose image is the lower face of the cube for even `k` and the
upper face for odd `k`; it receives the conductance of the bond that leaves the cube at `y'` across that face. Pairs that are not
nearest-neighbour bonds receive `0`. The conductance of the bond `{x, y}` is `c.bond x y`. -/
noncomputable def foldedConductance (c : Cond) (a : Fin 3 → ℤ) (n : ℕ) (x y : Fin 3 → ℤ) : ℝ :=
  if IsNNBond x y then
    if fold a n x ≠ fold a n y then c.bond (fold a n x) (fold a n y)
    else ∑ i, if x i ≠ y i then
      (if (min (x i) (y i) - a i) / (n : ℤ) % 2 = 0 then c.bond (fold a n x) (fold a n x - coordVec i)
        else c.bond (fold a n x) (fold a n x + coordVec i))
      else 0
  else 0

end QD
