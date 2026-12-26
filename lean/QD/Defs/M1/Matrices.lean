module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Matrix objects of §§3, 5, 6: site and orbital matrices, traces at a site, the two-resolvent matrix, norms

The orbital space `ℓ²(Λ; ℂ^M)` is `σ × Fin M → ℂ` for a finite site type `σ` (in the paper `σ = Λ`); an orbital matrix is a
`Matrix (σ × Fin M) (σ × Fin M) ℂ`, a site matrix a `Matrix σ σ ℂ`. The projection `P_x` onto the fibre at `x` is `QD.siteProj`.

Sources: §5.1 (diag, `P_x`, the trace field, `X_s`), §6 (`⟨Z⟩_x`, `Im Z`), §6.1
(`𝒳(Z,Z')`), §3.1 and §5.5 (the relative norm `‖Y‖_Φ`), §6.3 (Schatten norms),
Lemma 5.4, Lemma 5.5 (the norms `‖·‖_{∞→∞}`, `‖·‖_{1→1}`, `‖·‖_{1→2}`, `‖·‖_{2→∞}`).

The Euclidean operator norm (§5) is `QD.matOpNorm` and the imaginary part `Im Y = (Y - Y^*)/(2i)`
 is `QD.matImPart` (`QD/Defs/Model/Semicircle.lean`).
-/

@[expose] public section

open scoped ENNReal ComplexConjugate Matrix

namespace QD

variable {σ m n : Type*} [Fintype σ] [DecidableEq σ] [Fintype m] [Fintype n] {M : ℕ}

/-- The complex matrix with the entries of a real matrix. -/
def cplx (A : Matrix m n ℝ) : Matrix m n ℂ :=
  A.map (↑)

/-- The relative norm `‖Y‖_Φ` (§3.1): the least constant `C` with `|f^* Y w| ≤ C ‖Φ^{1/2} f‖ ‖Φ^{1/2} w‖` for
all complex `f, w`. For `Φ ⪰ 0` we have `‖Φ^{1/2} f‖ = (f^* Φ f)^{1/2}`, which is the form used here. The value is in `[0, ∞]`; it
is `∞` exactly when no finite constant exists (§5.5: "finite precisely when `Y` and `Yᵗ` annihilate `ker Φ`"). The paper
takes `Φ` real symmetric positive semidefinite: statements reading this assert it. -/
noncomputable def relNorm (Φ Y : Matrix σ σ ℂ) : ℝ≥0∞ :=
  sInf {C : ℝ≥0∞ | ∀ f w : σ → ℂ, ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤
    C * ENNReal.ofReal √((star f ⬝ᵥ (Φ *ᵥ f)).re) * ENNReal.ofReal √((star w ⬝ᵥ (Φ *ᵥ w)).re)}

/-- The diagonal `diag(f) = ∑ₓ fₓ Pₓ` of a site function, acting on the orbital space (§5.1). -/
def orbDiag (f : σ → ℂ) : Matrix (σ × Fin M) (σ × Fin M) ℂ :=
  Matrix.diagonal fun p => f p.1

/-- The orthogonal projection `Pₓ` of `ℓ²(σ; ℂ^M)` onto the fibre at the site `x`. -/
def siteProj (M : ℕ) (x : σ) : Matrix (σ × Fin M) (σ × Fin M) ℂ :=
  Matrix.diagonal fun p => if p.1 = x then 1 else 0

/-- The block `Z_{xy} = Pₓ Z P_y`, read as an `M × M` matrix (§2.1, §1.2). -/
def block (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) : Matrix (Fin M) (Fin M) ℂ :=
  fun a b => Z (x, a) (y, b)

/-- The normalized trace at a site, `⟨Z⟩ₓ = M⁻¹ Tr(Pₓ Z Pₓ)` (§6); for `Z = G_s` it is the trace field `gₓ`
(§5.1). -/
noncomputable def siteTrace (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) : ℂ :=
  (M : ℂ)⁻¹ * ∑ a : Fin M, Z (x, a) (x, a)

/-- The two-resolvent matrix of two orbital matrices, `𝒳(Z, Z')ₓᵧ = M⁻¹ Tr(Pₓ Z P_y Z')` (§6.1; with `Z = G_s(z₁)`,
`Z' = G_s(z₂)` it is `X_s(z₁, z₂)` of §5.1 and §2.2). -/
noncomputable def twoRes (Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ) : Matrix σ σ ℂ :=
  fun x y => (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, Z (x, a) (y, b) * Z' (y, b) (x, a)

/-- `‖Y‖_{∞→∞}`: the largest absolute row sum (Lemma 5.4). -/
noncomputable def normInfInf [Nonempty m] (Y : Matrix m n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ∑ j, ‖Y i j‖

/-- `‖Y‖_{1→1}`: the largest absolute column sum (Lemma 5.4). -/
noncomputable def normOneOne [Nonempty n] (Y : Matrix m n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => ∑ i, ‖Y i j‖

/-- `‖Y‖_{1→2}`: the largest Euclidean norm of a column (Lemma 5.5). -/
noncomputable def normOneTwo [Nonempty n] (Y : Matrix m n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => √(∑ i, ‖Y i j‖ ^ 2)

/-- `‖Y‖_{2→∞}`: the largest Euclidean norm of a row (Lemma 5.5). -/
noncomputable def normTwoInf [Nonempty m] (Y : Matrix m n ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => √(∑ j, ‖Y i j‖ ^ 2)

/-- The Hilbert–Schmidt norm with the unnormalized trace, `‖Z‖_HS = (Tr Z^* Z)^{1/2}` (§2.1, §5.1). -/
noncomputable def hsNorm (Z : Matrix m n ℂ) : ℝ :=
  √(∑ i, ∑ j, ‖Z i j‖ ^ 2)

/-- The unnormalized Schatten norm `‖Z‖_p = (Tr |Z|^p)^{1/p}`, `|Z| = (Z^* Z)^{1/2}` (§6.3), written with the eigenvalues
`λᵢ ≥ 0` of `Z^* Z` as `(∑ᵢ λᵢ^{p/2})^{1/p}`. The paper uses `1 ≤ p < ∞`. -/
noncomputable def schattenNorm [DecidableEq n] (p : ℝ) (Z : Matrix m n ℂ) : ℝ :=
  (∑ i, (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i ^ (p / 2)) ^ (1 / p)

/-- Both sums of a site matrix vanish: `Z 𝟙 = 0` and `𝟙ᵗ Z = 0` ("both sums zero", Definition 6.9, §5.5). -/
def HasZeroSums (Z : Matrix σ σ ℂ) : Prop :=
  Z *ᵥ (fun _ => 1) = 0 ∧ (fun _ => 1) ᵥ* Z = 0

/-- The oscillation `osc_Q u = max_Q u - min_Q u` of a real site function on a nonempty set `Q` of sites (proof of Lemma
5.6). -/
noncomputable def osc (Q : Finset σ) (hQ : Q.Nonempty) (u : σ → ℝ) : ℝ :=
  Q.sup' hQ u - Q.inf' hQ u

end QD
