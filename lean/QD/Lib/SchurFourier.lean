module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: Schur multipliers given by an integral of unimodular rank-one weights

If the entries of a Schur multiplier are `∫ h(ξ) u_ξ(p) w_ξ(q) dξ` with `h` integrable and `|u_ξ|, |w_ξ| ≤ 1`, the multiplier is the
integral of the diagonal conjugations `h(ξ) diag(u_ξ) Z diag(w_ξ)`, so its operator norm is at most `‖h‖₁ ‖Z‖`. This is the general
form of the Fourier-inversion argument for multipliers of a coordinate difference (§14.13: "Fourier
inversion expresses it as an integral of diagonal unitary conjugations"); it is proved here on its own terms.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.SchurFourier

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α}
  {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- A diagonal conjugation by weights of modulus at most one does not increase the operator norm. -/
lemma norm_diag_mul_diag_le (u : m → ℂ) (w : n → ℂ) (hu : ∀ p, ‖u p‖ ≤ 1) (hw : ∀ q, ‖w q‖ ≤ 1)
    (Z : Matrix m n ℂ) : ‖Matrix.diagonal u * Z * Matrix.diagonal w‖ ≤ ‖Z‖ := by
  have hu' : ‖u‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hu
  have hw' : ‖w‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr hw
  calc ‖Matrix.diagonal u * Z * Matrix.diagonal w‖
      ≤ ‖Matrix.diagonal u * Z‖ * ‖Matrix.diagonal w‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ ‖Matrix.diagonal u‖ * ‖Z‖ * 1 := by
        gcongr
        · exact Matrix.l2_opNorm_mul _ _
        · rwa [Matrix.l2_opNorm_diagonal]
    _ ≤ 1 * ‖Z‖ * 1 := by
        gcongr
        rwa [Matrix.l2_opNorm_diagonal]
    _ = ‖Z‖ := by ring

omit [TopologicalSpace α] [OpensMeasurableSpace α] [DecidableEq m] in
/-- The entries of a matrix-valued integral are the integrals of the entries. -/
lemma integral_apply_entry {F : α → Matrix m n ℂ} (hF : Integrable F μ) (p : m) (q : n) :
    (∫ ξ, F ξ ∂μ) p q = ∫ ξ, F ξ p q ∂μ := by
  let L : Matrix m n ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
  exact (L.integral_comp_comm hF).symm

/-- **Schur multipliers by integrals of unimodular weights**: if `h` is integrable and the weights `u_ξ`, `w_ξ` are continuous in `ξ`
with modulus at most one, multiplying the entries of `Z` by `∫ h(ξ) u_ξ(p) w_ξ(q) dξ` has operator norm at most `‖h‖₁ ‖Z‖`. -/
theorem norm_schur_integral_le (h : α → ℂ) (hh : Integrable h μ) (u : α → m → ℂ) (w : α → n → ℂ)
    (hu : Continuous u) (hw : Continuous w) (hu1 : ∀ ξ p, ‖u ξ p‖ ≤ 1) (hw1 : ∀ ξ q, ‖w ξ q‖ ≤ 1)
    (Z : Matrix m n ℂ) :
    ‖Matrix.of fun p q => (∫ ξ, h ξ * u ξ p * w ξ q ∂μ) * Z p q‖ ≤ (∫ ξ, ‖h ξ‖ ∂μ) * ‖Z‖ := by
  set F : α → Matrix m n ℂ := fun ξ => h ξ • (Matrix.diagonal (u ξ) * Z * Matrix.diagonal (w ξ)) with hFdef
  have hFn : ∀ ξ, ‖F ξ‖ ≤ ‖h ξ‖ * ‖Z‖ := fun ξ => by
    rw [hFdef, norm_smul]
    exact mul_le_mul_of_nonneg_left (norm_diag_mul_diag_le _ _ (hu1 ξ) (hw1 ξ) Z) (norm_nonneg _)
  have hMc : Continuous fun ξ => Matrix.diagonal (u ξ) * Z * Matrix.diagonal (w ξ) :=
    (hu.matrix_diagonal.matrix_mul continuous_const).matrix_mul hw.matrix_diagonal
  have hFi : Integrable F μ :=
    (hh.norm.mul_const ‖Z‖).mono' (hh.aestronglyMeasurable.smul hMc.aestronglyMeasurable)
      (Filter.Eventually.of_forall hFn)
  have heq : (Matrix.of fun p q => (∫ ξ, h ξ * u ξ p * w ξ q ∂μ) * Z p q) = ∫ ξ, F ξ ∂μ := by
    ext p q
    rw [integral_apply_entry hFi, Matrix.of_apply, ← integral_mul_const]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hFdef, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul]
    ring
  rw [heq, ← integral_mul_const]
  exact norm_integral_le_of_norm_le (hh.norm.mul_const _) (Filter.Eventually.of_forall hFn)

end QD.Lib.SchurFourier
