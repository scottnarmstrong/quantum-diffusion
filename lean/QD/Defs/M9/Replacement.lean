module

public import QD.Defs.M2.Directions
public import QD.Defs.M1.Transforms

/-!
# Corrections on few sites, independent replacement, localized changes, factor bounds, tails beyond a distance (§§14.1, 14.3, 14.5)

Source: (the two absolute block sums beyond a distance), Lemma 14.6 ((14.7): a correction
supported on few sites), §14.7 ((14.11) and the independent replacement `·^{(Ω)}` of a group of Gaussian
coordinates), Lemma 14.10 (a change "only within the indicated enlargement of `Ω` in both indices, up to `n^{-N}` in norm"), §14.13
(multiplication of matrix entries by a function of a coordinate difference).

The Gaussian coordinates of the cube are indexed by `QD.CubeDirection Λ M`, with the directions `QD.direction S ι`: the
matrix of a coordinate vector `w` is `∑_ι w_ι V_ι` (`QD.coordMatrix`), and `QD.hermitianBM S W s ω` is `QD.coordMatrix S` at the
values `W_ι(s, ω)` (by definition). A coordinate belongs to the root site of its direction (`QD.CubeDirection.root`,
`QD.Root.site`: a bond is assigned to its lower endpoint), which is the paper's "assigning each bond to one endpoint".
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The bounded factors (14.11) -/

/-- The first three bounds of (14.11) (§14.7) with the uniform constant `C`, for a pair with transform `T` and
two-resolvent matrix `X` at the remaining time `τ`: `‖T‖ ≤ C`, `‖τX‖ ≤ C`, and `Id + τX(Id - S)` is invertible with
`‖(Id + τX(Id - S))⁻¹‖ ≤ C`. These are the bounds imposed at a mixed pair `(z₁, z̄₂)`. -/
def TransferFactorBounds (S : Matrix σ σ ℝ) (τ C : ℝ) (T X : Matrix σ σ ℂ) : Prop :=
  matOpNorm T ≤ C ∧ matOpNorm ((τ : ℂ) • X) ≤ C ∧ IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧
    matOpNorm (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ ≤ C

/-- The last two bounds of (14.11) (§14.7) with the uniform constant `C`, for the repeated matrix `X⁺⁺`:
`‖τX⁺⁺‖ ≤ C`, and `Id - τX⁺⁺S` is invertible with `‖(Id - τX⁺⁺S)⁻¹‖ ≤ C`. -/
def RepeatedFactorBounds (S : Matrix σ σ ℝ) (τ C : ℝ) (Xpp : Matrix σ σ ℂ) : Prop :=
  matOpNorm ((τ : ℂ) • Xpp) ≤ C ∧ IsUnit (1 - (τ : ℂ) • (Xpp * cplx S)) ∧ matOpNorm (1 - (τ : ℂ) • (Xpp * cplx S))⁻¹ ≤ C

/-- The uniform operator norm bounds (14.11) (§14.7) with the constant `C` on `T`, `τX`,
`(Id + τX(Id - S))⁻¹`, `τX⁺⁺`, `(Id - τX⁺⁺S)⁻¹` (the inverses existing), at one parameter with transform `T`, two-resolvent
matrix `X` and repeated matrix `X⁺⁺`. -/
def FactorBounds (S : Matrix σ σ ℝ) (τ C : ℝ) (T X Xpp : Matrix σ σ ℂ) : Prop :=
  TransferFactorBounds S τ C T X ∧ RepeatedFactorBounds S τ C Xpp

/-! ### Tails beyond a distance -/

/-- The absolute block row sum beyond the distance `r` (§14.1): the largest over `x` of `∑_{y : |x-y|_∞ > r} ‖G_{xy}‖`
(`0` on the empty cube). -/
noncomputable def absBlockRowSumBeyond (r : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  ⨆ x : Λ, ∑ y ∈ Finset.univ.filter (fun y : Λ => r < (supDist x.1 y.1 : ℝ)), matOpNorm (block G x y)

/-- The absolute block column sum beyond the distance `r` (§14.1): the largest over `y` of
`∑_{x : |x-y|_∞ > r} ‖G_{xy}‖` (`0` on the empty cube). -/
noncomputable def absBlockColSumBeyond (r : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : ℝ :=
  ⨆ y : Λ, ∑ x ∈ Finset.univ.filter (fun x : Λ => r < (supDist x.1 y.1 : ℝ)), matOpNorm (block G x y)

/-- Both absolute block sums of `G` beyond the distance `r` are at most `ε` (§14.1; e.g. `n^{-N}` beyond
`J^{1+γ₄/4}`, Lemma 14.20). -/
def BlockTailsAtMost (r ε : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  absBlockRowSumBeyond r G ≤ ε ∧ absBlockColSumBeyond r G ≤ ε

/-! ### Corrections on few sites -/

open Classical in
/-- The set `𝒜` of sites of the nonzero blocks of an orbital matrix `V` (Lemma 14.6): the sites `x` with `V_{xy} ≠ 0` or
`V_{yx} ≠ 0` for some `y`. -/
noncomputable def blockSupport (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Finset (Fin 3 → ℤ) :=
  (Finset.univ.filter fun x : Λ => ∃ y : Λ, block V x y ≠ 0 ∨ block V y x ≠ 0).image Subtype.val

/-- `V` is a correction of the form of Lemma 14.6 at the length `J_-` ((14.7)): a
range-one Hermitian matrix with `V = P_𝒜 V P_𝒜`, `|𝒜| ≤ J_-^{B_s}` and `‖V‖ ≤ 2J_-`, where `𝒜 = QD.blockSupport V` (the first
identity holds for every matrix by the definition of `𝒜`; it is kept as printed). -/
def IsSmallCorrection (Bs Jm : ℝ) (V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  V.IsHermitian ∧ IsRangeOne V ∧ V = orbProjSet M (blockSupport V) * V * orbProjSet M (blockSupport V) ∧
    ((blockSupport V).card : ℝ) ≤ Jm ^ Bs ∧ matOpNorm V ≤ 2 * Jm

/-! ### Independent replacement and localized changes -/

/-- The cube matrix `∑_ι w_ι V_ι` of a vector `w` of Gaussian coordinates (§6.1, used at §14.7 and 165:
`H^Λ_{s_{J_-}} = Lξ`). `QD.hermitianBM S W s ω = coordMatrix S (fun ι => W ι.toLattice s ω)`. -/
noncomputable def coordMatrix (S : Matrix Λ Λ ℝ) (w : CubeDirection Λ M → ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι : CubeDirection Λ M, ((w ι : ℝ) : ℂ) • direction S ι

/-- The independent replacement of the group of a box `Ω` (§14.7: "Partition the independent coordinates into at most
`n³` groups belonging to boxes `Ω`, assigning each bond to one endpoint. A superscript `(Ω)` denotes independent replacement of
that group"): the coordinates whose root site lies in `Ω` are taken from the independent copy `w'`, the others from `w`. With
`Y = F(w)`, `Y^{(Ω)} = F(replaceCoords Ω w w')`; statements take `w, w'` independent with the law of `w`. -/
def replaceCoords (Ω : Finset (Fin 3 → ℤ)) (w w' : CubeDirection Λ M → ℝ) : CubeDirection Λ M → ℝ :=
  fun ι => if (ι.root.site).1 ∈ Ω then w' ι else w ι

/-- The `r`-enlargement of a set `A` of sites in the cube `Λ` in the maximum norm (§14, Lemma 14.10, proof
of Lemma 14.13):
`{y ∈ Λ : |x - y|_∞ ≤ r for some x ∈ A}`. -/
noncomputable def enlargeSites (Λ A : Finset (Fin 3 → ℤ)) (r : ℝ) : Finset (Fin 3 → ℤ) :=
  Λ.filter fun y => ∃ x ∈ A, (supDist x y : ℝ) ≤ r

/-- The site matrix `Y` with its entries outside `A × A` set to zero. -/
def restrictSites (A : Finset (Fin 3 → ℤ)) (Y : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => if x.1 ∈ A ∧ y.1 ∈ A then Y x y else 0

/-- The site matrix `Y` (a change made by a replacement) lies within `A` in both indices up to `ε` in operator norm
(Lemma 14.10: "changes … only within the indicated enlargement of `Ω` in both indices, up to `n^{-N}` in norm"):
`‖Y - 𝟙_A Y 𝟙_A‖ ≤ ε`. -/
def IsLocalizedWithin (A : Finset (Fin 3 → ℤ)) (ε : ℝ) (Y : Matrix Λ Λ ℂ) : Prop :=
  matOpNorm (Y - restrictSites A Y) ≤ ε

/-- The site function `f` on the cube is supported in a box of radius `r` (maximum norm) about some site (Lemma 14.14, 745:
"every real `f` supported in a box of radius `J^{1.05}`"). A box of radius `r` about a point of `ℝ³` lies in a box of radius
`r + 1/2` about a site; the statements read the radius with this convention. -/
def IsSupportedInBox (r : ℝ) (f : Λ → ℝ) : Prop :=
  ∃ c : Fin 3 → ℤ, ∀ x : Λ, f x ≠ 0 → (supDist c x.1 : ℝ) ≤ r

/-- Multiplication of the entries of a site matrix by a function of a scaled coordinate difference,
`(ψ((x_i - y_i)/a) Y_{xy})_{x,y}` (§14.13). -/
noncomputable def entryMultiplier (ψ : ℝ → ℝ) (a : ℝ) (i : Fin 3) (Y : Matrix Λ Λ ℂ) : Matrix Λ Λ ℂ :=
  Matrix.of fun x y => ((ψ (((x.1 i - y.1 i : ℤ) : ℝ) / a) : ℝ) : ℂ) * Y x y

end QD
