module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Linear algebra of §9 (Gaussian minors): compressions of resolvents, ordered eigenvalues, `ς`, minors

* `matResolvent H' z = (H' - z Id)⁻¹` (`𝒴`), with a scalar spectral parameter. Lean's inverse is `0` on singular
  matrices: statements assert what makes it the paper's object (`Im z ≠ 0` and `H'` Hermitian ).
* `orbitalsOf M Ω`: the orbitals at the sites of `Ω` ("a site index keeps all orbitals at that site", §9.1).
* `rectBlock Z 𝓘 𝓙 = Z_{𝓘𝓙}` and `compress Z 𝓘 = Z_{𝓘𝓘}`, indexed by the Finsets themselves (no order).
* `compressedResolvent H' z 𝓘 = Y = 𝒴_{𝓘𝓘}`, `compressionInverse = 𝒦 = Y⁻¹`, `compressionGamma = Γ = -Im 𝒦` ((9.1) ). `Y` is
  invertible for `Im z > 0` and Hermitian `H'` (a claim, not used by the definition).
* `deletedResolvent H' z 𝓑`: the resolvent of the matrix with the coordinates `𝓑` deleted (`𝒴^{(Ω)}`, §9.2; `𝒴°`,
  Lemma 9.11).
* `eigDesc A j = λ_j(A)`: the eigenvalues of a Hermitian matrix in decreasing order, counting multiplicity, `j = 1, 2, …`
. `eigCountAtLeast A t`: the number of them that are `≥ t`.
* `varsigma Z = ς(Z) = ∏_j max(1, s_j(Z))`, for rectangular `Z`.
* `principalMinor Z 𝓘 = det Z_{𝓘𝓘}` (Proposition 9.1); `minorAlong Z β`: the minor with columns `𝓙` and rows `𝓘`, with its sign
  fixed
  by a bijection `β` from the columns to the rows (§9.4, proof of Lemma 9.7, §9.6).
* `IsLeadingEigenframe A U`: the columns of `U` are orthonormal eigenvectors of `A` for its `q` largest eigenvalues (proof of Lemma
  9.8;
  the paper chooses such a frame, so this is a predicate).
* `prescribedPoly 𝒦 Y 𝓘 Υ = det 𝒦 · det(Υ^* Y_{·,𝓘})` ((9.26) ).
* `M5.HasCount Ω b₀ 𝒴`: the count `𝓔_Ω(b₀)`, `λ_{3M}((Im 𝒴)_{ΩΩ}) ≥ e^{-b₀}` ((9.4), §9.1).
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### Resolvents and compressions -/

/-- The resolvent `𝒴 = (H' - z Id)⁻¹` of a matrix at a scalar spectral parameter `z` (§9, (9.1)). Statements
assert `Im z ≠ 0` and `H'` Hermitian, which make `H' - z Id` invertible. -/
noncomputable def matResolvent (H' : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  (H' - z • (1 : Matrix ι ι ℂ))⁻¹

/-- The orbitals `{(x, o) : x ∈ Ω}` at the sites of a set `Ω` of sites (§9.1: "a site index keeps all orbitals at that
site"). Its cardinality is `k_Ω = M |Ω|`. -/
def orbitalsOf {σ : Type*} (M : ℕ) (Ω : Finset σ) : Finset (σ × Fin M) :=
  Ω ×ˢ Finset.univ

/-- The submatrix `Z_{𝓘𝓙}` with the rows `𝓘` and the columns `𝓙` (§9.1), indexed by the two sets themselves. -/
def rectBlock {κ : Type*} (Z : Matrix ι κ ℂ) (I : Finset ι) (J : Finset κ) : Matrix I J ℂ :=
  Z.submatrix Subtype.val Subtype.val

/-- The compression `Z_{𝓘𝓘}` of a square matrix to the coordinates `𝓘` (§9, §9.1). -/
def compress (Z : Matrix ι ι ℂ) (I : Finset ι) : Matrix I I ℂ :=
  rectBlock Z I I

/-- `Y = 𝒴_{𝓘𝓘}`, the compression of the resolvent of `H'` at `z` to the coordinates `𝓘` (§9; with `𝓘` the orbitals of a
set `Ω` of sites, `QD.orbitalsOf M Ω`). -/
noncomputable def compressedResolvent (H' : Matrix ι ι ℂ) (z : ℂ) (I : Finset ι) : Matrix I I ℂ :=
  compress (matResolvent H' z) I

/-- `𝒦 = Y⁻¹` (§9). `Y` is invertible when `Im z > 0` and `H'` is Hermitian; statements assert these. -/
noncomputable def compressionInverse (H' : Matrix ι ι ℂ) (z : ℂ) (I : Finset ι) : Matrix I I ℂ :=
  (compressedResolvent H' z I)⁻¹

/-- `Γ = -Im 𝒦`, with `Im Z = (Z - Z^*)/(2i)` (§9). -/
noncomputable def compressionGamma (H' : Matrix ι ι ℂ) (z : ℂ) (I : Finset ι) : Matrix I I ℂ :=
  -matImPart (compressionInverse H' z I)

/-- The resolvent at `z` of the matrix obtained from `H'` by deleting the coordinates `𝓑`, keeping the entries on the remaining
coordinates (`𝒴^{(Ω)}` for `𝓑` the orbitals of `Ω`, §9.2; `𝒴°`, Lemma 9.11). Indexed by the remaining coordinates `𝓑ᶜ`. -/
noncomputable def deletedResolvent (H' : Matrix ι ι ℂ) (z : ℂ) (B : Finset ι) : Matrix (Bᶜ : Finset ι) (Bᶜ : Finset ι) ℂ :=
  matResolvent (compress H' Bᶜ) z

/-! ### Eigenvalues and singular values -/

/-- `λ_j(A)`, `j ≥ 1`: the `j`-th largest eigenvalue of a Hermitian matrix, counting multiplicity (§9.1: "We order the
eigenvalues `λ_j` of Hermitian matrices … decreasingly, counting multiplicity"). Mathlib's `eigenvalues₀` are in decreasing order
(`Matrix.IsHermitian.eigenvalues₀_antitone`). The value `0` outside `A` Hermitian and `1 ≤ j ≤ card ι` is not the paper's
object: statements assert that `A` is Hermitian and `1 ≤ j ≤ card ι` (for compressions of `Im 𝒴` the first holds by
construction). -/
noncomputable def eigDesc (A : Matrix ι ι ℂ) (j : ℕ) : ℝ :=
  open Classical in
  if h : A.IsHermitian ∧ 1 ≤ j ∧ j ≤ Fintype.card ι then
    h.1.eigenvalues₀ ⟨j - 1, by omega⟩
  else 0

/-- The number of eigenvalues of a Hermitian matrix `A` that are `≥ t`, counting multiplicity (Lemma 9.11, "the number
of
eigenvalues of the compression … greater than or equal to `λ`"). Statements assert `A` Hermitian. -/
noncomputable def eigCountAtLeast (A : Matrix ι ι ℂ) (t : ℝ) : ℕ :=
  open Classical in
  ((Finset.range (Fintype.card ι)).filter fun j => t ≤ eigDesc A (j + 1)).card

/-- `ς(Z) = ∏_j max(1, s_j(Z))` for a possibly rectangular matrix `Z` (§9.1). The singular values `s_j(Z)` are the square
roots of the eigenvalues of `Z^* Z`; the further zero eigenvalues of `Z^* Z` (when `Z` has more columns than rows) contribute
factors `max(1, 0) = 1`. -/
noncomputable def varsigma {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (Z : Matrix m n ℂ) : ℝ :=
  ∏ i, max 1 √((Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i)

/-! ### Minors -/

/-- The principal minor `det Z_{𝓘𝓘}` (Proposition 9.1). -/
noncomputable def principalMinor (Z : Matrix ι ι ℂ) (I : Finset ι) : ℂ :=
  (compress Z I).det

/-- The minor of `Z` with the columns `𝓙` and the rows `𝓘 = β(𝓙)`, `det (Z_{β(j), j'})_{j,j' ∈ 𝓙}`, for a bijection `β` from the
columns to the rows (§9.4, proof of Lemma 9.7, §9.6). A minor `det Z_{𝓘𝓙}` is defined by the paper up to a sign fixed by
orderings of `𝓘`
and `𝓙`; here the sign is fixed by `β` (another bijection multiplies the value by the sign of the permutation relating them). -/
noncomputable def minorAlong (Z : Matrix ι ι ℂ) {I J : Finset ι} (β : J ≃ I) : ℂ :=
  (Z.submatrix (fun j : J => (β j : ι)) (fun j : J => (j : ι))).det

/-- `U` (with columns indexed by `Fin q`) has as columns orthonormal eigenvectors of `A` for its `q` largest eigenvalues
`λ_1(A), …, λ_q(A)` (proof of Lemma 9.8 for `Γ⁻¹`, §9.6 `Υ₀` for `Γ`). The paper makes a choice of such a frame;
statements quantify over every frame with this property. -/
def IsLeadingEigenframe {q : ℕ} (A : Matrix ι ι ℂ) (U : Matrix ι (Fin q) ℂ) : Prop :=
  Uᴴ * U = 1 ∧ A * U = U * Matrix.diagonal fun j : Fin q => ((eigDesc A (j.1 + 1) : ℝ) : ℂ)

/-- The polynomial `p = det 𝒦 · det(Υ^* Y_{·,𝓘})` of (9.26) (§9.6), for the coordinates `𝓘` and a matrix `Υ`
whose `k = |𝓘|` columns are indexed by `𝓘` (the paper's `Υ` is a choice of `k` columns of `Υ₀`; indexing them by `𝓘`
fixes the sign of the determinant, which the paper leaves free: only `|p|` is used). -/
noncomputable def prescribedPoly (K Y : Matrix ι ι ℂ) (I : Finset ι) (Υ : Matrix ι I ℂ) : ℂ :=
  K.det * (Υᴴ * Y.submatrix id (Subtype.val : I → ι)).det

namespace M5

/-- The count `𝓔_Ω(b₀)` of (9.4) (§9.1): `λ_{3M}((Im 𝒴)_{ΩΩ}) ≥ e^{-b₀}`, for the resolvent `𝒴` on the orbitals
`σ × Fin M` and a set `Ω` of sites (as an event, the set of realizations where this holds). The paper takes `b₀ ≥ 1` and `Ω` a local
region (`3M ≤ k_Ω`); statements assert them. -/
def HasCount {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} (Ω : Finset σ) (b₀ : ℝ)
    (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) : Prop :=
  Real.exp (-b₀) ≤ eigDesc (compress (matImPart Y) (orbitalsOf M Ω)) (3 * M)

end M5

end QD
