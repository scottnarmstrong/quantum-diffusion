module

public import QD.Defs.Model.Lattice
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The semicircle law, its Stieltjes transform `m_sc`, the blocks `G_xy(z)` read as `M × M` matrices

Paper: §1.2: "Let `G(z) := (H - z)⁻¹`, let `G_xx(z) := P_x G(z) P_x`, read as an `M × M`
matrix, and let `m_sc` be the Stieltjes transform of the semicircle law, for which `m_sc(E + i0) = -E/2 + (i/2)√(4 - E²)`."
Proposition 1.1 also uses `Im G_xx`, `(Im G_xx)⁻¹`, `‖·‖` (the operator norm) and `M⁻¹ Tr G_xx`.
Proposition 3.4 defines `[Im G]_{xy} := (G_xy - G_yx^*)/(2i)`.

* `semicircleLaw`: the law with density `√(4 - s²)/(2π)` on `[-2, 2]` (`Real.sqrt` vanishes on negative numbers, so the density
  formula is `0` off `[-2, 2]`).
* `scStieltjes z = ∫ (s - z)⁻¹ d(semicircle)(s)`: the Stieltjes transform, with the sign convention of the paper (`Im m_sc > 0` in the
  upper half-plane, as `m_sc(E + i0)` shows).
* `mscBoundary E = -E/2 + (i/2)√(4 - E²)`: the paper's value of `m_sc(E + i0)`. That it is the boundary value of `scStieltjes` for
  `E ∈ (-2, 2)` is a fact the paper states ("for which"), to be a separate statement.
* `siteBlock M T x y`: the `M × M` matrix `(⟨e_{x,o}, T e_{y,o'}⟩)_{o,o'}`, which is `P_x T P_y` read as an `M × M` matrix.
* `matImPart A = (A - Aᴴ)/(2i)`; `matOpNorm A`: the operator norm of a square matrix on Euclidean space.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace QD

/-- The semicircle law on `[-2, 2]`, with density `√(4 - s²)/(2π)`. -/
noncomputable def semicircleLaw : Measure ℝ :=
  volume.withDensity fun s => ENNReal.ofReal (Real.sqrt (4 - s ^ 2) / (2 * Real.pi))

/-- The Stieltjes transform `m_sc(z) = ∫ (s - z)⁻¹ dρ_sc(s)` of the semicircle law. -/
noncomputable def scStieltjes (z : ℂ) : ℂ :=
  ∫ s, ((s : ℂ) - z)⁻¹ ∂semicircleLaw

/-- The boundary value `m_sc(E + i0) = -E/2 + (i/2)√(4 - E²)` as the paper gives it (§1.2). -/
noncomputable def mscBoundary (E : ℝ) : ℂ :=
  -((E : ℂ) / 2) + Complex.I / 2 * (Real.sqrt (4 - E ^ 2) : ℂ)

/-- The block `P_x T P_y` of a bounded operator `T` on `𝓗`, read as an `M × M` matrix: `(⟨e_{x,o}, T e_{y,o'}⟩)_{o,o'}`. -/
noncomputable def siteBlock (M : ℕ) (T : Hil M →L[ℂ] Hil M) (x y : Site) : Matrix (Fin M) (Fin M) ℂ :=
  Matrix.of fun o o' => ⟪basisVec x o, T (basisVec y o')⟫_ℂ

/-- The imaginary part `Im A = (A - Aᴴ)/(2i)` of a complex square matrix. -/
noncomputable def matImPart {n : Type*} (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 * Complex.I)⁻¹ • (A - A.conjTranspose)

/-- The operator norm of a square matrix acting on Euclidean space (`ℝⁿ` or `ℂⁿ`). -/
noncomputable def matOpNorm {𝕜 : Type*} [RCLike 𝕜] {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n 𝕜) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := 𝕜) A‖

end QD
