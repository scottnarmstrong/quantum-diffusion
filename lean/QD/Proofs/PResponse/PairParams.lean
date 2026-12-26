module

public import QD.Proofs.PResponse.Forms
public import QD.Defs.M12.Coefficients

/-!
# Proposition 17.1: the scalar parameters of a mixed pair (Steps 1-2)

§17. For a pair of (17.2) with the upper parameter first,
`z₁ = E₁ + iη`, `z₂ = E₂ - iη`, `Δ = (z₁ - z₂)/(2i)` and `ζ = r²Δ/v_*` with `0 < v_* ≤ 1` (`pair_params`):

* `0 < η`, `Re Δ = η` and `r²|Δ| ≤ (3/2)J^ν`;
* `J^{-ν} ≤ Re ζ` and `|ζ| ≤ (3/2)J^ν/v_*` (so `Re ζ ≥ J^{-ν}`, `|ζ| ≤ CJ^ν ≤ J^{ν_h}` );
* `|r²τα'_τ - ζ| ≤ (9/4)J^{2ν}/(r²τv_*²)` (the third term of (17.17)).
-/

@[expose] public section

namespace QD.PResponse

/-- **The parameters of a mixed pair** (§17, proof of Proposition 17.1). -/
theorem pair_params {J r ν E : ℝ} {z₁ z₂ : ℂ} (hr : 0 < r) (hJ : 0 < J) (h : IsM12Pair J r ν E z₁ z₂) {τ v : ℝ}
    (hτ : 0 < τ) (hv : 0 < v) (hv1 : v ≤ 1) :
    let Δ : ℂ := (z₁ - z₂) / (2 * Complex.I)
    let ζ : ℂ := ((r ^ 2 : ℝ) : ℂ) * Δ / (v : ℂ)
    0 < z₁.im ∧ Δ.re = z₁.im ∧ r ^ 2 * ‖Δ‖ ≤ 3 / 2 * J ^ ν ∧ J ^ (-ν) ≤ ζ.re ∧ ‖ζ‖ ≤ 3 / 2 * J ^ ν / v ∧
      ‖((r ^ 2 * τ : ℝ) : ℂ) * alphaTau τ Δ (v : ℂ) - ζ‖ ≤ 9 / 4 * J ^ (2 * ν) / (r ^ 2 * τ * v ^ 2) := by
  intro Δ ζ
  obtain ⟨E₁, E₂, η, rfl, rfl, hE, hlo, hhi⟩ := h
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hJν : 0 < J ^ ν := Real.rpow_pos_of_pos hJ ν
  have hη : 0 < η := by
    have := Real.rpow_pos_of_pos hJ (-ν)
    by_contra hn
    push Not at hn
    nlinarith
  have him : ((E₁ : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  have hre : Δ.re = η := delta_re E₁ E₂ η
  have hΔ := norm_delta_le E₁ E₂ η hη.le
  have hE12 : |E₁ - E₂| ≤ |E₁ - E| + |E₂ - E| := by
    have := abs_sub_le E₁ E E₂
    rwa [abs_sub_comm E E₂] at this
  have hrr : r ^ 2 * r ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    norm_num
  have hrΔ : r ^ 2 * ‖Δ‖ ≤ 3 / 2 * J ^ ν := by
    have h1 : r ^ 2 * ‖Δ‖ ≤ r ^ 2 * η + r ^ 2 * (|E₁ - E₂| / 2) := by
      have := mul_le_mul_of_nonneg_left hΔ hr2.le
      linarith
    have h2 : r ^ 2 * |E₁ - E₂| ≤ J ^ ν := by
      have := mul_le_mul_of_nonneg_left (hE12.trans hE) hr2.le
      calc r ^ 2 * |E₁ - E₂| ≤ r ^ 2 * (J ^ ν * r ^ (-2 : ℝ)) := this
        _ = J ^ ν := by rw [mul_left_comm, hrr, mul_one]
    linarith
  have hζ : ζ = ((r ^ 2 / v : ℝ) : ℂ) * Δ := by
    simp only [ζ]
    push_cast
    ring
  have hζre : ζ.re = r ^ 2 * η / v := by
    rw [hζ, Complex.re_ofReal_mul, hre]
    ring
  refine ⟨by rw [him]; exact hη, by rw [hre, him], hrΔ, ?_, ?_, ?_⟩
  · rw [hζre, le_div_iff₀ hv]
    have := mul_le_mul_of_nonneg_left hv1 (Real.rpow_pos_of_pos hJ (-ν)).le
    linarith
  · rw [hζ, norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr2.le hv.le), div_mul_eq_mul_div,
      div_le_div_iff_of_pos_right hv]
    exact hrΔ
  · refine (norm_mul_alphaTau_sub_le hτ hv (by rw [hre]; exact hη.le)).trans ?_
    have h3 : (r ^ 2 * ‖Δ‖) ^ 2 ≤ (3 / 2 * J ^ ν) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hr2.le (norm_nonneg _)) hrΔ 2
    have hJ2 : (J ^ ν) ^ 2 = J ^ (2 * ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hJ.le]
      ring_nf
    have hden : 0 < τ * v ^ 2 := by positivity
    have hden' : 0 < r ^ 2 * τ * v ^ 2 := by positivity
    rw [div_le_div_iff₀ hden hden', ← hJ2]
    nlinarith

end QD.PResponse
