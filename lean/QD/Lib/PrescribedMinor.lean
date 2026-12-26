module

public import QD.Defs.M5.Linear
public import QD.Lib.DetBounds
public import QD.Lib.MinorTools
public import QD.Lib.VarsigmaCont
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Library: Markov's inequality for a negative quarter moment, and the lower bound for a principal minor
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexOrder ENNReal

open QD.Lib.MinorTools

namespace QD.Lib.PrescribedMinor

/-- Markov's inequality for a negative quarter moment. -/
lemma measure_norm_lt {Ξ : Type*} [MeasurableSpace Ξ] (μ : Measure Ξ) (f : Ξ → ℂ) (hf : Measurable f) {ε B : ℝ}
    (hε : 0 < ε) (h : ∫⁻ x, ‖f x‖ₑ ^ (-(1 / 4 : ℝ)) ∂μ ≤ ENNReal.ofReal B) :
    μ {x | ‖f x‖ < ε} ≤ ENNReal.ofReal (B * ε ^ (1 / 4 : ℝ)) := by
  set t : ℝ≥0∞ := ENNReal.ofReal ε ^ (-(1 / 4 : ℝ)) with ht
  have ht' : t = ENNReal.ofReal (ε ^ (1 / 4 : ℝ))⁻¹ := by
    rw [ht, ENNReal.ofReal_rpow_of_pos hε, Real.rpow_neg hε.le]
  have hε4 : 0 < ε ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hε _
  have hsub : {x | ‖f x‖ < ε} ⊆ {x | t ≤ ‖f x‖ₑ ^ (-(1 / 4 : ℝ))} := by
    intro x hx
    have h1 : ‖f x‖ₑ ≤ ENNReal.ofReal ε := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (le_of_lt hx)
    change t ≤ _
    rw [ht, ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
    exact ENNReal.rpow_le_rpow h1 (by norm_num)
  have h2 := (mul_le_mul' le_rfl (measure_mono hsub)).trans
    ((mul_meas_ge_le_lintegral₀ (hf.enorm.pow_const _).aemeasurable t).trans h)
  rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (by rw [ht']; simpa using hε4))
    (Or.inl (by rw [ht']; exact ENNReal.ofReal_ne_top))] at h2
  refine h2.trans_eq ?_
  rw [ht', ← ENNReal.ofReal_div_of_pos (inv_pos.2 hε4), div_inv_eq_mul]

/-- The second estimate of (9.27), from `Γ ⪰ λ Υ Υ^*`. -/
lemma minor_lower {α : Type} [Fintype α] [DecidableEq α] {Γ Y K : Matrix α α ℂ} (hN : matImPart Y = Yᴴ * Γ * Y)
    (I : Finset α) (U : Matrix α I ℂ) {t : ℝ} (ht : 0 ≤ t)
    (h : (Γ - ((t : ℝ) : ℂ) • (U * Uᴴ)).PosSemidef) :
    t ^ I.card * ‖prescribedPoly K Y I U‖ ^ 2 / varsigma K ^ 2 ≤ (principalMinor (matImPart Y) I).re := by
  set Z : Matrix α I ℂ := Y.submatrix id (Subtype.val : I → α) with hZ
  set W : Matrix I I ℂ := Uᴴ * Z with hW
  have hX : compress (matImPart Y) I = Zᴴ * Γ * Z := by
    rw [hN]
    ext i j
    simp only [compress, rectBlock, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hZ, id]
  have hL : ((t : ℂ) • (Wᴴ * W)).PosSemidef :=
    (Matrix.posSemidef_conjTranspose_mul_self W).smul (Complex.zero_le_real.2 ht)
  have hD : (Zᴴ * Γ * Z - (t : ℂ) • (Wᴴ * W)).PosSemidef := by
    have e : Zᴴ * Γ * Z - (t : ℂ) • (Wᴴ * W) = Zᴴ * (Γ - (t : ℂ) • (U * Uᴴ)) * Z := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hW, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
    rw [e]
    exact h.conjTranspose_mul_mul_same Z
  have h1 := det_mono hL hD
  have h2 : ((t : ℂ) • (Wᴴ * W)).det = ((t ^ I.card * ‖W.det‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.det_smul, Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul',
      Fintype.card_coe]
    push_cast
    rfl
  rw [h2, Complex.ofReal_re, ← hX] at h1
  refine le_trans ?_ h1
  have hv : 0 < varsigma K := lt_of_lt_of_le one_pos (QD.Lib.VarsigmaCont.one_le_vs K)
  rw [div_le_iff₀ (pow_pos hv 2), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ht _)
  change ‖K.det * W.det‖ ^ 2 ≤ ‖W.det‖ ^ 2 * varsigma K ^ 2
  rw [norm_mul, mul_pow, mul_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (QD.Lib.DetBounds.norm_det_le_vs K) 2) (sq_nonneg _)

end QD.Lib.PrescribedMinor
