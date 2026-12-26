module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Gram matrices: the second moment of a linear combination as a sum of squares

For finitely many square-integrable complex functions `f β`, the second moment of `∑ β, c β * f β` is the Hermitian form
of the Gram matrix at `c`; diagonalizing that nonnegative form writes it as `∑ j, |(M c) j|²` for one matrix `M`.
-/

@[expose] public section

open MeasureTheory Matrix

namespace QD.M5Groups

variable {Ω : Type*} [MeasurableSpace Ω] {B : Type*} [Fintype B] [DecidableEq B]

/-- The Gram matrix `∫ conj (f β) * f β'`. -/
noncomputable def gram (μ : Measure Ω) (f : B → Ω → ℂ) : Matrix B B ℂ :=
  fun β β' => ∫ ω, star (f β ω) * f β' ω ∂μ

example : gram (MeasureTheory.Measure.dirac ()) (fun (_ : Unit) _ => (1 : ℂ)) () () = 1 := by
  simp [gram]

variable (μ : Measure Ω) (f : B → Ω → ℂ)

omit [Fintype B] [DecidableEq B] in
lemma gram_isHermitian : (gram μ f).IsHermitian := by
  ext β β'
  simp only [conjTranspose_apply, gram]
  rw [← starRingEnd_apply, ← integral_conj]
  congr 1
  funext ω
  simp [mul_comm]

omit [DecidableEq B] in
/-- The second moment of `∑ β, c β * f β` is the Hermitian form of the Gram matrix at `c`. -/
theorem integral_norm_sq_sum (hf : ∀ β β', Integrable (fun ω => star (f β ω) * f β' ω) μ) (c : B → ℂ) :
    ∫ ω, ‖∑ β, c β * f β ω‖ ^ 2 ∂μ = (star c ⬝ᵥ (gram μ f *ᵥ c)).re := by
  have h1 : ∀ ω, ((‖∑ β, c β * f β ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ β, ∑ β', star (c β) * c β' * (star (f β ω) * f β' ω) := by
    intro ω
    rw [Complex.ofReal_pow, ← Complex.conj_mul', starRingEnd_apply, star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun β' _ => ?_
    rw [star_mul']
    ring
  have h2 : ((∫ ω, ‖∑ β, c β * f β ω‖ ^ 2 ∂μ : ℝ) : ℂ) = star c ⬝ᵥ (gram μ f *ᵥ c) := by
    rw [← integral_complex_ofReal]
    simp_rw [h1]
    rw [integral_finsetSum _ fun β _ => integrable_finsetSum _ fun β' _ => (hf β β').const_mul _]
    simp only [dotProduct, mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [integral_finsetSum _ fun β' _ => (hf β β').const_mul _]
    refine Finset.sum_congr rfl fun β' _ => ?_
    rw [integral_const_mul, gram]
    ring
  rw [← h2, Complex.ofReal_re]

/-- A nonnegative Hermitian form is a sum of squared moduli of linear forms. -/
theorem exists_sum_sq {A : Matrix B B ℂ} (hA : A.IsHermitian) (hpsd : ∀ c, 0 ≤ (star c ⬝ᵥ (A *ᵥ c)).re) :
    ∃ M : Matrix B B ℂ, ∀ c, (star c ⬝ᵥ (A *ᵥ c)).re = ∑ j, ‖(M *ᵥ c) j‖ ^ 2 := by
  set U : Matrix B B ℂ := (hA.eigenvectorUnitary : Matrix B B ℂ)
  set lam := hA.eigenvalues
  have hlam : ∀ j, 0 ≤ lam j := fun j => by
    change 0 ≤ hA.eigenvalues j
    rw [hA.eigenvalues_eq j]
    exact hpsd _
  have hspec : A = U * diagonal (fun j => (lam j : ℂ)) * star U := by
    conv_lhs => rw [hA.spectral_theorem]
    rfl
  refine ⟨diagonal (fun j => ((√(lam j) : ℝ) : ℂ)) * star U, fun c => ?_⟩
  set d := star U *ᵥ c
  have hd : star c ᵥ* U = star d := by
    rw [star_mulVec, star_eq_conjTranspose, conjTranspose_conjTranspose]
  have h1 : star c ⬝ᵥ (A *ᵥ c) = ∑ j, ((lam j * ‖d j‖ ^ 2 : ℝ) : ℂ) := by
    rw [hspec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hd]
    simp only [dotProduct, mulVec_diagonal, Pi.star_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul', starRingEnd_apply]
    ring
  rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hlam j)]

end QD.M5Groups
