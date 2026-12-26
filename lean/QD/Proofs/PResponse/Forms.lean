module

public import QD.Lib.SlidingAverage
public import QD.Lib.ResponseForms
public import QD.Lib.SmoothForm
public import QD.Defs.M1.Transforms
public import QD.Defs.Setting.Lengths

/-!
# Proposition 17.1: the concrete form, the real mass and the parameters of a pair (Step 2)

§17, proof of Proposition 17.1.

* `energyForm_re_nonneg`, `formLen_energyForm_star`: the form `Φ = ℰ_τ` of `|·|_τ` (at `τ = J^{-2}`, the walk of a field
  under (C3)) is nonnegative and does not see conjugation (it is `QD.Lib.Smooth.phi`).
* `QD.Lib.ResponseForms.transposeSum_im`: the mass `ϖ = Tᵗ𝟙` is real; `half_le_re_of_norm_sub_one_le`: so
  `|ϖ - 1| ≤ ½` gives `ϖ ≥ ½` ("`ϖ ≥ ½𝟙`").
* `delta_re`, `norm_delta_le`: for `z₁ = E₁ + iη`, `z₂ = E₂ - iη`, `Δ = (z₁ - z₂)/(2i) = η - i(E₁ - E₂)/2`.
* `norm_mul_alphaTau_sub_le`: `|r²τα'_τ - ζ| ≤ r²|Δ|²/(τv_*²)` for `ζ = r²Δ/v_*`, from
  `r²τα'_τ = ζ/(1 + Δ/(τv_*))`.
-/

@[expose] public section

open scoped Matrix

namespace QD.PResponse

variable {Λ : Finset Site}

/-- The form `ℰ_τ` at `τ = J^{-2}` is nonnegative. -/
lemma energyForm_re_nonneg {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J : ℝ} (hJ : 0 < J)
    (f : Λ → ℂ) : 0 ≤ (star f ⬝ᵥ (energyForm (walkMatrix c Λ) (tauOf J) 0 *ᵥ f)).re := by
  have hS := QD.Lib.Smooth.isWalk_walkMatrix (Λ := Λ) c hc hdeg
  rw [QD.Lib.Smooth.energyForm_eq_phi hS hJ]
  exact QD.Lib.Smooth.phi_form_nonneg hS J f

/-- The form `ℰ_τ` at `τ = J^{-2}` does not see conjugation. -/
lemma formLen_energyForm_star {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J : ℝ}
    (hJ : 0 < J) (f : Λ → ℂ) :
    QD.Lib.RelNormForms.formLen (energyForm (walkMatrix c Λ) (tauOf J) 0) (star f) =
      QD.Lib.RelNormForms.formLen (energyForm (walkMatrix c Λ) (tauOf J) 0) f := by
  have hS := QD.Lib.Smooth.isWalk_walkMatrix (Λ := Λ) c hc hdeg
  rw [QD.Lib.Smooth.energyForm_eq_phi hS hJ]
  exact QD.Lib.Smooth.formLen_phi_star hS J f

/-- `Δ = (z₁ - z₂)/(2i) = η - i(E₁ - E₂)/2` for `z₁ = E₁ + iη`, `z₂ = E₂ - iη`. -/
lemma delta_eq (E₁ E₂ η : ℝ) :
    (((E₁ : ℂ) + (η : ℂ) * Complex.I) - ((E₂ : ℂ) - (η : ℂ) * Complex.I)) / (2 * Complex.I) =
      (η : ℂ) - ((E₁ - E₂ : ℝ) : ℂ) / 2 * Complex.I := by
  have hI : (2 * Complex.I) ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  rw [div_eq_iff hI]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma delta_re (E₁ E₂ η : ℝ) :
    ((((E₁ : ℂ) + (η : ℂ) * Complex.I) - ((E₂ : ℂ) - (η : ℂ) * Complex.I)) / (2 * Complex.I)).re = η := by
  rw [delta_eq]
  simp

lemma norm_delta_le (E₁ E₂ η : ℝ) (hη : 0 ≤ η) :
    ‖(((E₁ : ℂ) + (η : ℂ) * Complex.I) - ((E₂ : ℂ) - (η : ℂ) * Complex.I)) / (2 * Complex.I)‖ ≤
      η + |E₁ - E₂| / 2 := by
  rw [delta_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [Complex.norm_real, Real.norm_of_nonneg hη, norm_mul, Complex.norm_I, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_two]

/-- **(proof of Proposition 17.1)** `|r²τα'_τ - ζ| ≤ r²|Δ|²/(τv_*²)` for `ζ = r²Δ/v_*`, `Re Δ ≥ 0`,
`τ, v_* > 0`. -/
lemma norm_mul_alphaTau_sub_le {r τ v : ℝ} (hτ : 0 < τ) (hv : 0 < v) {Δ : ℂ} (hΔ : 0 ≤ Δ.re) :
    ‖((r ^ 2 * τ : ℝ) : ℂ) * alphaTau τ Δ (v : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Δ / (v : ℂ)‖ ≤
      r ^ 2 * ‖Δ‖ ^ 2 / (τ * v ^ 2) := by
  have hre : τ * v ≤ (Δ + (τ : ℂ) * (v : ℂ)).re := by
    rw [Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith
  have hτv : 0 < τ * v := mul_pos hτ hv
  have hne : Δ + (τ : ℂ) * (v : ℂ) ≠ 0 := fun h => by
    rw [h, Complex.zero_re] at hre
    linarith
  have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  have e : ((r ^ 2 * τ : ℝ) : ℂ) * alphaTau τ Δ (v : ℂ) - ((r ^ 2 : ℝ) : ℂ) * Δ / (v : ℂ) =
      -(((r ^ 2 : ℝ) : ℂ) * Δ ^ 2) / ((Δ + (τ : ℂ) * (v : ℂ)) * (v : ℂ)) := by
    rw [alphaTau]
    field_simp
    push_cast
    ring
  rw [e, norm_div, norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r), norm_pow,
    Complex.norm_real, Real.norm_of_nonneg hv.le]
  have hle : τ * v ≤ ‖Δ + (τ : ℂ) * (v : ℂ)‖ := hre.trans (Complex.re_le_norm _)
  rw [div_le_div_iff₀ (mul_pos (hτv.trans_le hle) hv) (mul_pos hτ (pow_pos hv 2))]
  have h0 : 0 ≤ r ^ 2 * ‖Δ‖ ^ 2 := by positivity
  have := mul_le_mul_of_nonneg_right hle hv.le
  nlinarith
end QD.PResponse
