module

public import QD.Defs.M1.Transforms
public import QD.Lib.RealTEq

/-!
# Library: the coefficient of a pair transform and the trace field of a pair near a branch
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.Lib.PairTransform

/-- The scalar coefficient `τ/(Δ + τv_*)` of the transform against its value `1/v_*` at the real energy, and `α_τ`. -/
lemma coefficient_bounds {τ κ v₀ : ℝ} {Δ vs : ℂ} {d e : ℝ} (hτ : 0 < τ) (hκ : 0 < κ) (hΔ : 0 ≤ Δ.re)
    (hvs : κ ≤ vs.re) (hv₀ : κ ≤ v₀) (hd : ‖Δ‖ ≤ d) (he : ‖vs - v₀‖ ≤ e) :
    ‖(τ : ℂ) / (Δ + τ * vs)‖ ≤ 1 / κ ∧ ‖(τ : ℂ) / (Δ + τ * vs) - (v₀ : ℂ)⁻¹‖ ≤ (e + d / τ) / κ ^ 2 ∧
      ‖alphaTau τ Δ vs‖ ≤ d / τ / κ := by
  have hden : τ * κ ≤ ‖Δ + τ * vs‖ := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hvs hτ.le).trans (le_add_of_nonneg_left hΔ)
  have hτκ : 0 < τ * κ := mul_pos hτ hκ
  have hne : Δ + τ * vs ≠ 0 := norm_pos_iff.1 (hτκ.trans_le hden)
  have hv0pos : 0 < v₀ := hκ.trans_le hv₀
  have hv0 : (v₀ : ℂ) ≠ 0 := by exact_mod_cast hv0pos.ne'
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have he0 : 0 ≤ e := (norm_nonneg _).trans he
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_div, hτn, div_le_div_iff₀ (hτκ.trans_le hden) hκ, one_mul]
    exact hden
  · have h : (τ : ℂ) / (Δ + τ * vs) - (v₀ : ℂ)⁻¹ = -((τ : ℂ) * (vs - v₀) + Δ) / ((Δ + τ * vs) * v₀) := by
      field_simp
      ring
    have hnum : ‖-((τ : ℂ) * (vs - v₀) + Δ)‖ ≤ τ * e + d := by
      rw [norm_neg]
      refine (norm_add_le _ _).trans (add_le_add ?_ hd)
      rw [norm_mul, hτn]
      exact mul_le_mul_of_nonneg_left he hτ.le
    have hbot : τ * κ * κ ≤ ‖(Δ + τ * vs) * (v₀ : ℂ)‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0pos.le]
      exact mul_le_mul hden hv₀ hκ.le (norm_nonneg _)
    rw [h, norm_div]
    refine (div_le_div₀ (by positivity) hnum (mul_pos hτκ hκ) hbot).trans_eq ?_
    field_simp
  · rw [alphaTau, norm_div]
    refine (div_le_div₀ hd0 hd hτκ hden).trans_eq ?_
    field_simp

/-- The trace field `v = (g₁ - conj g₂)/(2i)` of a pair near `g` is near `Im g`. -/
lemma norm_traceGap_sub_im_le {a b c : ℂ} {δ : ℝ} (h₁ : ‖a - c‖ ≤ δ) (h₂ : ‖b - c‖ ≤ δ) :
    ‖(a - conj b) / (2 * Complex.I) - ((c.im : ℝ) : ℂ)‖ ≤ δ := by
  have e : (a - conj b) / (2 * Complex.I) - ((c.im : ℝ) : ℂ) = ((a - c) - conj (b - c)) / (2 * Complex.I) := by
    rw [← QD.Lib.RealTEq.sub_conj_div c, map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_iff₀ two_pos]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_conj]
  linarith

end QD.Lib.PairTransform
