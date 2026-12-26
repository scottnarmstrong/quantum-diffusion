module

public import QD.Defs.M1.Lattice
public import QD.Defs.M1.Walk
public import QD.Defs.M7.Columns
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests with alternating slopes (§14.7)

Source: §14.10 : the auxiliary product partition into boxes `Q` of sides in
`[J, 2J+2]` and the offsets `Q + k`; means and residuals; the bands `w = w₁ + w₀ + w₂` of the unit-rate
Neumann lattice Laplacian with cuts at `(aq)^{-2}` and `(q/a)²`; the cutoffs `ψᵢ` and the slopes `uᵢ`; the
smoothed triangle wave `φ`; `bᵢ`, `tᵢ`; `fᵢ`, `w̃ᵢ` ((14.23) ); the edge gradient with the
multiplier at the initial point of each forward edge (Lemma 14.15). These objects enter the statement of Lemma 14.15.

**Inputs, not constructions.** The site functions `w` (cut into bands) and `w' = f - w` are arguments of the formulas below. In
Lemma 14.15 `w` is the minimizer `w = τ(Id - S + τ𝒫)⁻¹𝒫 f` of (5.46) (proof of Lemma 5.11), `QD.generalMinimizer S τ 𝒫 f`
(`QD/Defs/M1/Transforms.lean`; characterized by `QD.IsGeneralMinimizer`, their agreement being a separate statement), and
statements pass that term. The cutoffs `ψᵢ` and the mollifier
are characterized by properties (§14.10) and are predicates; the length `a`, the phases `θᵢ` and the points of the
boxes at which `tᵢ` is evaluated are arguments, chosen by the statements as in the paper.

Site functions are real (`f` is real, Lemma 14.14); `Λ = cube a₀ n` is the cube with corner `a₀` (`QD.cube`).
-/

@[expose] public section

open scoped Matrix ContDiff

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)}

/-! ### The auxiliary partition and offsets -/

/-- Partitions `Pᵢ` of the sides `{a₀ᵢ+1, …, a₀ᵢ+n}` of the cube `cube a₀ n` into intervals of sites whose lengths (numbers of
sites) lie in `[J, 2J + 2]`: the auxiliary product partition of §14.10 consists of the boxes `∏ᵢ Iᵢ`, `Iᵢ ∈ Pᵢ`
(`QD.productBox`). -/
def IsAuxSidePartitions (J : ℝ) (a₀ : Fin 3 → ℤ) (n : ℕ)
    (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n))) : Prop :=
  ∀ i, ∀ I ∈ (P i).parts, (∃ u v : ℤ, I = Finset.Icc u v) ∧ J ≤ (I.card : ℝ) ∧ (I.card : ℝ) ≤ 2 * J + 2

/-- The box `∏ᵢ Iᵢ` of a triple of intervals of sites. -/
def productBox (I : Fin 3 → Finset ℤ) : Finset (Fin 3 → ℤ) :=
  Fintype.piFinset I

/-- The rank of an interval `I` in a partition of an interval of integers into intervals: the number of parts lying entirely
below `I`. -/
def sideRank {s : Finset ℤ} (P : Finpartition s) (I : Finset ℤ) : ℕ :=
  (P.parts.filter fun I' => ∀ x ∈ I', ∀ y ∈ I, x < y).card

/-- `∏ᵢ I'ᵢ` is the box `Q + k` at offset `k ∈ ℤ³` from `Q = ∏ᵢ Iᵢ` in the product partition of the side partitions `Pᵢ`
(§14.10: "Write `Q + k` for the box at offset `k ∈ ℤ³` in the partition, using only existing boxes"). -/
def IsBoxOffset {a₀ : Fin 3 → ℤ} {n : ℕ} (P : (i : Fin 3) → Finpartition (Finset.Icc (a₀ i + 1) (a₀ i + n)))
    (I I' : Fin 3 → Finset ℤ) (k : Fin 3 → ℤ) : Prop :=
  ∀ i, I i ∈ (P i).parts ∧ I' i ∈ (P i).parts ∧ (sideRank (P i) (I' i) : ℤ) = sideRank (P i) (I i) + k i

/-- The block `Y_{QQ'}` of a site matrix, padded by zeros to a matrix on the cube (its operator norm is that of `Y_{QQ'}`). -/
def rectRestrict (Q Q' : Finset (Fin 3 → ℤ)) (Y : Matrix Λ Λ ℝ) : Matrix Λ Λ ℝ :=
  Matrix.of fun x y => if x.1 ∈ Q ∧ y.1 ∈ Q' then Y x y else 0

/-! ### Means, residuals, gradients -/

/-- The residual `r_Q`: the restriction of `f - u` to `Q` (§14.10), as a site function on the cube (zero off `Q`). -/
def cellResidual (Q : Finset (Fin 3 → ℤ)) (f : Λ → ℝ) (u : ℝ) : Λ → ℝ :=
  fun x => if x.1 ∈ Q then f x - u else 0

/-- The forward gradient `(u(x + e_j) - u(x))_j` of a function on `ℤ³`. -/
def forwardGrad (u : (Fin 3 → ℤ) → ℝ) (x : Fin 3 → ℤ) : Fin 3 → ℝ :=
  fun j => u (x + coordVec j) - u x

/-- The gradient of a site function on the cube on its internal forward edges (the extension by zero is C3's
`QD.M7.extendZero`, §11.4): `v(x + e_j) - v(x)` if `x + e_j ∈ Λ`, else `0`
(Lemma 14.15: the gradients `∇` of Lemma 14.15, "with the multiplier at the initial point of each forward edge"). -/
noncomputable def edgeGrad (v : Λ → ℝ) (x : Λ) (j : Fin 3) : ℝ :=
  if x.1 + coordVec j ∈ Λ then M7.extendZero v (x.1 + coordVec j) - v x else 0

/-! ### The bands of the Neumann Laplacian -/

/-- The unit-rate Neumann lattice Laplacian of the cube (§14.10): `(Lv)(x) = ∑_{y ∈ Λ, |x-y| = 1} (v(x) - v(y))`. -/
def neumannLaplacian (Λ : Finset (Fin 3 → ℤ)) : Matrix Λ Λ ℝ :=
  fun x y => if x = y then ((Finset.univ.filter fun y' : Λ => IsNNBond x.1 y'.1).card : ℝ)
    else if IsNNBond x.1 y.1 then -1 else 0

/-- The spectral projection `1_A(L)` of a real symmetric matrix onto its eigenvalues in `A`, by the functional calculus
(`cfc` of the indicator; the spectrum is finite, so the indicator is continuous on it). -/
noncomputable def spectralProj (L : Matrix Λ Λ ℝ) (A : Set ℝ) : Matrix Λ Λ ℝ :=
  cfc (A.indicator fun _ => (1 : ℝ)) L

/-- The low band `w₁`: the part of `w` with Neumann eigenvalues `< (aq)^{-2}` (§14.10). -/
noncomputable def bandLow (a q : ℝ) (w : Λ → ℝ) : Λ → ℝ :=
  spectralProj (neumannLaplacian Λ) (Set.Iio ((a * q) ^ (-2 : ℝ))) *ᵥ w

/-- The middle band `w₀`: the part of `w` with Neumann eigenvalues in `[(aq)^{-2}, (q/a)²)` (§14.10). -/
noncomputable def bandMid (a q : ℝ) (w : Λ → ℝ) : Λ → ℝ :=
  spectralProj (neumannLaplacian Λ) (Set.Ico ((a * q) ^ (-2 : ℝ)) ((q / a) ^ 2)) *ᵥ w

/-- The high band `w₂`: the part of `w` with Neumann eigenvalues `≥ (q/a)²` (§14.10). -/
noncomputable def bandHigh (a q : ℝ) (w : Λ → ℝ) : Λ → ℝ :=
  spectralProj (neumannLaplacian Λ) (Set.Ici ((q / a) ^ 2)) *ᵥ w

/-! ### Cutoffs and slopes -/

/-- The `ℓ^∞` distance from a site `x` to a point `c ∈ ℝ³`. -/
noncomputable def realSupDist (c : Fin 3 → ℝ) (x : Fin 3 → ℤ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => |(x j : ℝ) - c j|

/-- The sites of the box of radius `r` (maximum norm) about the point `c ∈ ℝ³`, in `ℤ³` (not intersected with the cube). -/
noncomputable def realBox (c : Fin 3 → ℝ) (r : ℝ) : Finset (Fin 3 → ℤ) :=
  Finset.Icc (fun j => ⌈c j - r⌉) (fun j => ⌊c j + r⌋)

/-- The cutoffs of §14.10 with the constant `C`: real functions `ψᵢ` on `ℤ³` with centers `cᵢ`, `∑ᵢ ψᵢ² = 1` on the cube,
`ψᵢ` supported in the box of radius `2a` about `cᵢ`, of Lipschitz constant `C/a` (maximum norm), and the boxes `Q'ᵢ` of radius `5a`
with the same centers of overlap at most `C`. -/
def IsSquareCutoffFamily {ι : Type*} [Fintype ι] (Λ : Finset (Fin 3 → ℤ)) (a C : ℝ) (ψ : ι → (Fin 3 → ℤ) → ℝ)
    (c : ι → Fin 3 → ℝ) : Prop :=
  (∀ x ∈ Λ, ∑ i, ψ i x ^ 2 = 1) ∧ (∀ i x, ψ i x ≠ 0 → realSupDist (c i) x ≤ 2 * a) ∧
    (∀ i x y, |ψ i x - ψ i y| ≤ C / a * supDist x y) ∧
    ∀ x : Fin 3 → ℤ, ((Finset.univ.filter fun i => x ∈ realBox (c i) (5 * a)).card : ℝ) ≤ C

/-- `uᵢ`: the mean over the sites of `Q'` of the forward gradient of the even extension of `v` (§14.10, with `v = w₁` and
`Q' = Q'ᵢ`). The even extension across the faces at half-integers is `v ∘ φ` with folding `QD.fold a₀ n` onto the cube
`Λ = cube a₀ n`. -/
noncomputable def evenGradMean (a₀ : Fin 3 → ℤ) (n : ℕ) (v : Λ → ℝ) (Q' : Finset (Fin 3 → ℤ)) : Fin 3 → ℝ :=
  ((Q'.card : ℝ)⁻¹) • ∑ x ∈ Q', forwardGrad (fun y => M7.extendZero v (fold a₀ n y)) x

/-- The centered triangle wave with slopes `±1` and period `P`: `P/4 - |P·frac((t + P/4)/P) - P/2|` (§14.10); it vanishes
at `0`, has slope `+1` on `(-P/4, P/4)` and `-1` on `(P/4, 3P/4)`, modulo `P`. -/
noncomputable def triangleWave (P t : ℝ) : ℝ :=
  P / 4 - |P * Int.fract ((t + P / 4) / P) - P / 2|

/-- A fixed nonnegative smooth kernel of mass one supported in `[-1, 1]` (§14.10). -/
def IsMollifierKernel (κ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ κ ∧ (∀ t, 0 ≤ κ t) ∧ ∫ t, κ t = 1 ∧ ∀ t, κ t ≠ 0 → |t| ≤ 1

/-- `φ`: the triangle wave of period `2a/q^{1/3}` convolved with the rescaling `ρ⁻¹κ(·/ρ)` of the kernel `κ` to the radius
`ρ = a/(10q^{2/3})` (§14.10). -/
noncomputable def smoothedTriangle (κ : ℝ → ℝ) (a q t : ℝ) : ℝ :=
  ∫ s, (a / (10 * q ^ (2 / 3 : ℝ)))⁻¹ * κ (s / (a / (10 * q ^ (2 / 3 : ℝ)))) *
    triangleWave (2 * a / q ^ (1 / 3 : ℝ)) (t - s)

/-- The Euclidean norm `|u|` of `u ∈ ℝ³`. -/
noncomputable def eucNorm (u : Fin 3 → ℝ) : ℝ :=
  √(∑ j, u j ^ 2)

/-- `bᵢ(x) = ψᵢ(x)|uᵢ| φ(uᵢ·x/|uᵢ| + θᵢ)`, and `bᵢ = 0` for `uᵢ = 0` (§14.10). -/
noncomputable def slopeBump (φ : ℝ → ℝ) (ψ : (Fin 3 → ℤ) → ℝ) (u : Fin 3 → ℝ) (θ : ℝ) (x : Fin 3 → ℤ) : ℝ :=
  if u = 0 then 0 else ψ x * eucNorm u * φ ((∑ j, u j * (x j : ℝ)) / eucNorm u + θ)

/-- `tᵢ(x) = ψᵢ(x) φ'(uᵢ·x/|uᵢ| + θᵢ)`, and `tᵢ = ψᵢ` for `uᵢ = 0` (§14.10). -/
noncomputable def slopeMultiplier (φ : ℝ → ℝ) (ψ : (Fin 3 → ℤ) → ℝ) (u : Fin 3 → ℝ) (θ : ℝ) (x : Fin 3 → ℤ) : ℝ :=
  if u = 0 then ψ x else ψ x * deriv φ ((∑ j, u j * (x j : ℝ)) / eucNorm u + θ)

/-- The local test `fᵢ = bᵢ + tᵢ(w₂ + w')` (§14.10, (14.23)). -/
def localTest (b t : (Fin 3 → ℤ) → ℝ) (w₂ w' : Λ → ℝ) : Λ → ℝ :=
  fun x => b x.1 + t x.1 * (w₂ x + w' x)

/-- The trial potential `w̃ᵢ = bᵢ + tᵢw₂` (§14.10, (14.23)). -/
def localTrial (b t : (Fin 3 → ℤ) → ℝ) (w₂ : Λ → ℝ) : Λ → ℝ :=
  fun x => b x.1 + t x.1 * w₂ x

end QD
