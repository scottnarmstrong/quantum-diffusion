module

public import QD.Defs.Observables.Position
public import QD.Defs.M16.Spread
public import QD.Lib.BLDistance
public import QD.Lib.BLDistanceFinite
public import QD.Lib.HeatFlowBasics

/-!
# Proposition 3.8: the assertion at one energy, width, centre, time and preparation

proof of Proposition 3.8. For `r^{-2+β} ≤ δ ≤ δ₀` Proposition 22.3 gives `Z_H > 0`, `d_BL(π_t, Π_t) ≤ r^{-c}` and
`∫|x|⁴dπ_t ≤ ∫|x|⁴dΠ_t + 1` (`wide_point`). For `r^{-2} ≤ δ < r^{-2+β}` Proposition 22.2 gives `Z_H > 0`,
`d_BL(π_t, ρ_t) ≤ r^{-c}` and `∫|x|⁴dπ_t ≤ ∫|x|⁴dρ_t + 1`; Lemma 22.4 couples `ρ_t` with `ν`, and the mixture `Π_t` is
within `C_M δ^ϑ ≤ C_M r^{-(2-β)ϑ}` of `ν` (`critical_point`). These lemmas take the specialized inputs as hypotheses.
-/

@[expose] public section

open MeasureTheory

namespace QD.Preparations

variable {M : ℕ}

/-- `r^{-a} ≤ r^{-b}` for `r ≥ 1`, `b ≤ a`. -/
lemma rpow_neg_le_rpow_neg {r a b : ℝ} (hr : 1 ≤ r) (hab : b ≤ a) : r ^ (-a) ≤ r ^ (-b) :=
  Real.rpow_le_rpow_of_exponent_le hr (by linarith)

/-- The lower integral of `|x|⁴` against `π` is that of an integrable bound. -/
lemma lintegral_pow_four_le {π : Measure R3} (hπ : Integrable (fun x : R3 => ‖x‖ ^ 4) π) {K : ℝ}
    (hK : ∫ x, ‖x‖ ^ 4 ∂π ≤ K) : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂π ≤ ENNReal.ofReal K := by
  rw [← ofReal_integral_eq_lintegral_ofReal hπ (Filter.Eventually.of_forall fun x => by positivity)]
  exact ENNReal.ofReal_le_ofReal hK

/-- `d_BL` between finite measures is nonnegative. -/
lemma dBL_nonneg_of_finite (μ ν : Measure R3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : 0 ≤ dBL μ ν :=
  (abs_nonneg _).trans (QD.Lib.BLDistanceFinite.le_dBL_of_isFiniteMeasure (μ := μ) (ν := ν) (f := fun _ => 0)
    (fun _ => by simp) ((LipschitzWith.const (0 : ℝ)).weaken zero_le_one))

/-- **The wide regime** `r^{-2+β} ≤ δ ≤ δ₀` at one point. -/
theorem wide_point {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {χ : ℝ → ℝ} {l : ℕ} {E δ t : ℝ} {r : ℕ} {ψ : Hil M} {x₀ : Site}
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {c c₂ C CM Bmix : ℝ} (hr : 1 ≤ (r : ℝ)) (hδ : 0 < δ) (hc : c ≤ c₂)
    (hc₂ : 0 < c₂) (hC : 0 ≤ C) (hCM : Bmix + 1 ≤ CM) (hCM1 : 1 ≤ CM)
    (hπ : IsFiniteMeasure (positionLaw Φ χ E δ r t ψ))
    (hZ : (r : ℝ)⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ)
    (hW : ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
      IsProbabilityMeasure (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ∧
      Integrable (fun x : R3 => ‖x‖ ^ 4) (positionLaw Φ χ E δ r t ψ) ∧
      dBL (positionLaw Φ χ E δ r t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ D r t) +
        |∫ x, ‖x‖ ^ 4 ∂(positionLaw Φ χ E δ r t ψ) - ∫ x, ‖x‖ ^ 4 ∂(mixtureComparison Φ μ χ E δ ψ x₀ D r t)| ≤
          (r : ℝ) ^ (-c₂))
    (hmom : ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
      ∫ x, ‖x‖ ^ 4 ∂(mixtureComparison Φ μ χ E δ ψ x₀ D r t) ≤ Bmix)
    (hμ : ∃ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ) :
    0 < filterMass Φ χ E δ ψ ∧
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw Φ χ E δ r t ψ) ≤ ENNReal.ofReal CM ∧
      ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
        dBL (positionLaw Φ χ E δ r t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ≤
          C / Real.sqrt ((r : ℝ) ^ 2 * δ) + CM * (r : ℝ) ^ (-c) := by
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have hrc : (r : ℝ) ^ (-c₂) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have hrc' : (r : ℝ) ^ (-c₂) ≤ (r : ℝ) ^ (-c) := rpow_neg_le_rpow_neg hr hc
  have hZ0 : 0 < filterMass Φ χ E δ ψ := lt_of_lt_of_le (mul_pos (inv_pos.2 hr0) (pow_pos hδ _)) hZ
  refine ⟨hZ0, ?_, fun μ hμ' => ?_⟩
  · obtain ⟨μ, hμ⟩ := hμ
    obtain ⟨hP, hint, hd⟩ := hW μ hμ
    refine lintegral_pow_four_le hint ?_
    have h1 := hmom μ hμ
    have h2 := le_abs_self (∫ x, ‖x‖ ^ 4 ∂(positionLaw Φ χ E δ r t ψ) -
      ∫ x, ‖x‖ ^ 4 ∂(mixtureComparison Φ μ χ E δ ψ x₀ D r t))
    have h3 := dBL_nonneg_of_finite (positionLaw Φ χ E δ r t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ D r t)
    linarith
  · obtain ⟨hP, -, hd⟩ := hW μ hμ'
    have h2 := abs_nonneg (∫ x, ‖x‖ ^ 4 ∂(positionLaw Φ χ E δ r t ψ) -
      ∫ x, ‖x‖ ^ 4 ∂(mixtureComparison Φ μ χ E δ ψ x₀ D r t))
    have h4 : 0 ≤ C / Real.sqrt ((r : ℝ) ^ 2 * δ) := div_nonneg hC (Real.sqrt_nonneg _)
    have h5 : (r : ℝ) ^ (-c) ≤ CM * (r : ℝ) ^ (-c) :=
      le_mul_of_one_le_left (Real.rpow_nonneg hr0.le _) hCM1
    linarith

/-- **The critical regime** `r^{-2} ≤ δ ≤ r^{-2+β}` at one point. -/
theorem critical_point {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {χ : ℝ → ℝ} {l : ℕ} {E δ t β ϑ : ℝ} {r : ℕ} {ψ : Hil M}
    {x₀ : Site} {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρ ν : Measure R3} [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure ν] {c c₁ C C₁ C₄ CM KG : ℝ} (hr : 1 ≤ (r : ℝ)) (hδr : ((r : ℝ) ^ 2)⁻¹ ≤ δ)
    (hδβ : δ ≤ (r : ℝ) ^ (-2 + β)) (ht : |t| ≤ 1) (hx₀ : ‖(r : ℝ)⁻¹ • Site.toE x₀‖ ≤ 1)
    (hc : c ≤ c₁) (hc₁ : 0 < c₁) (hϑ : 0 < ϑ) (hcϑ : c ≤ (2 - β) * ϑ) (hKG : 0 ≤ KG) (hC₁ : C₁ ≤ C)
    (hCM : 1 + KG ≤ CM) (hCM4 : 3 * |C₄| + 1 ≤ CM)
    (hπ : IsFiniteMeasure (positionLaw Φ χ E δ r t ψ))
    (hZ : (r : ℝ)⁻¹ * δ ^ (2 * l + 1) ≤ filterMass Φ χ E δ ψ)
    (hπ4 : Integrable (fun x : R3 => ‖x‖ ^ 4) (positionLaw Φ χ E δ r t ψ))
    (hcrit : dBL (positionLaw Φ χ E δ r t ψ) ρ +
      |∫ x, ‖x‖ ^ 4 ∂(positionLaw Φ χ E δ r t ψ) - ∫ x, ‖x‖ ^ 4 ∂ρ| ≤ (r : ℝ) ^ (-c₁))
    (hmom : ∫ x, ‖x‖ ^ (4 : ℝ) ∂ρ ≤
      C₄ * (‖(r : ℝ)⁻¹ • Site.toE x₀‖ ^ (4 : ℝ) + |t| ^ ((4 : ℝ) / 2) + ((r : ℝ) ^ 2 * δ) ^ (-((4 : ℝ) / 2))))
    (hcoup : dBL ρ ν ≤ C₁ * ((r : ℝ) ^ 2 * δ) ^ (-((1 : ℝ) / 2)))
    (hmix : ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
      IsProbabilityMeasure (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ∧
      dBL (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ν ≤ KG * δ ^ ϑ) :
    0 < filterMass Φ χ E δ ψ ∧
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw Φ χ E δ r t ψ) ≤ ENNReal.ofReal CM ∧
      ∀ μ : Measure ℝ, UnboundedSpectral.IsSpectralMeasureOfCalculus Φ ψ μ →
        dBL (positionLaw Φ χ E δ r t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ≤
          C / Real.sqrt ((r : ℝ) ^ 2 * δ) + CM * (r : ℝ) ^ (-c) := by
  have hr0 : (0 : ℝ) < r := one_pos.trans_le hr
  have hr2 : (0 : ℝ) < (r : ℝ) ^ 2 := pow_pos hr0 2
  have hδ : 0 < δ := lt_of_lt_of_le (inv_pos.2 hr2) hδr
  have hrδ : 1 ≤ (r : ℝ) ^ 2 * δ := by
    have := mul_le_mul_of_nonneg_left hδr hr2.le
    rwa [mul_inv_cancel₀ hr2.ne'] at this
  have hrc : (r : ℝ) ^ (-c₁) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr (by linarith)
  have hrc' : (r : ℝ) ^ (-c₁) ≤ (r : ℝ) ^ (-c) := rpow_neg_le_rpow_neg hr hc
  have hZ0 : 0 < filterMass Φ χ E δ ψ := lt_of_lt_of_le (mul_pos (inv_pos.2 hr0) (pow_pos hδ _)) hZ
  have hd0 := dBL_nonneg_of_finite (positionLaw Φ χ E δ r t ψ) ρ
  refine ⟨hZ0, ?_, fun μ hμ => ?_⟩
  · refine lintegral_pow_four_le hπ4 ?_
    have h2 := le_abs_self (∫ x, ‖x‖ ^ 4 ∂(positionLaw Φ χ E δ r t ψ) - ∫ x, ‖x‖ ^ 4 ∂ρ)
    have e : ∫ x, ‖x‖ ^ 4 ∂ρ = ∫ x, ‖x‖ ^ (4 : ℝ) ∂ρ := by
      congr 1
      funext x
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hx1 : ‖(r : ℝ)⁻¹ • Site.toE x₀‖ ^ (4 : ℝ) ≤ 1 :=
      Real.rpow_le_one (norm_nonneg _) hx₀ (by norm_num)
    have hx0 : 0 ≤ ‖(r : ℝ)⁻¹ • Site.toE x₀‖ ^ (4 : ℝ) := Real.rpow_nonneg (norm_nonneg _) _
    have ht1 : |t| ^ ((4 : ℝ) / 2) ≤ 1 := Real.rpow_le_one (abs_nonneg _) ht (by norm_num)
    have ht0 : 0 ≤ |t| ^ ((4 : ℝ) / 2) := Real.rpow_nonneg (abs_nonneg _) _
    have hd1 : ((r : ℝ) ^ 2 * δ) ^ (-((4 : ℝ) / 2)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hrδ (by norm_num)
    have hd0' : 0 ≤ ((r : ℝ) ^ 2 * δ) ^ (-((4 : ℝ) / 2)) := Real.rpow_nonneg (by linarith) _
    have hsum : C₄ * (‖(r : ℝ)⁻¹ • Site.toE x₀‖ ^ (4 : ℝ) + |t| ^ ((4 : ℝ) / 2) +
        ((r : ℝ) ^ 2 * δ) ^ (-((4 : ℝ) / 2))) ≤ 3 * |C₄| := by
      have hS0 : 0 ≤ ‖(r : ℝ)⁻¹ • Site.toE x₀‖ ^ (4 : ℝ) + |t| ^ ((4 : ℝ) / 2) +
          ((r : ℝ) ^ 2 * δ) ^ (-((4 : ℝ) / 2)) := by linarith
      calc _ ≤ |C₄| * (‖(r : ℝ)⁻¹ • Site.toE x₀‖ ^ (4 : ℝ) + |t| ^ ((4 : ℝ) / 2) +
            ((r : ℝ) ^ 2 * δ) ^ (-((4 : ℝ) / 2))) := mul_le_mul_of_nonneg_right (le_abs_self _) hS0
        _ ≤ |C₄| * 3 := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = 3 * |C₄| := mul_comm _ _
    linarith
  · obtain ⟨hP, hm⟩ := hmix μ hμ
    have t1 := QD.Lib.BLDistanceFinite.dBL_triangle_of_isFiniteMeasure (positionLaw Φ χ E δ r t ψ) ρ
      (mixtureComparison Φ μ χ E δ ψ x₀ D r t)
    have t2 := QD.Lib.BLDistance.dBL_triangle ρ ν (mixtureComparison Φ μ χ E δ ψ x₀ D r t)
    rw [QD.Lib.BLDistance.dBL_comm ν] at t2
    have habs := abs_nonneg (∫ x, ‖x‖ ^ 4 ∂(positionLaw Φ χ E δ r t ψ) - ∫ x, ‖x‖ ^ 4 ∂ρ)
    have hsq : ((r : ℝ) ^ 2 * δ) ^ (-((1 : ℝ) / 2)) = 1 / Real.sqrt ((r : ℝ) ^ 2 * δ) := by
      rw [Real.rpow_neg (by linarith), Real.sqrt_eq_rpow]
      simp only [one_div]
    have hcoup' : dBL ρ ν ≤ C / Real.sqrt ((r : ℝ) ^ 2 * δ) := by
      rw [hsq] at hcoup
      refine hcoup.trans ?_
      rw [mul_one_div]
      gcongr
    have hδϑ : δ ^ ϑ ≤ (r : ℝ) ^ (-c) := by
      calc δ ^ ϑ ≤ ((r : ℝ) ^ (-2 + β)) ^ ϑ := Real.rpow_le_rpow hδ.le hδβ hϑ.le
        _ = (r : ℝ) ^ ((-2 + β) * ϑ) := by rw [← Real.rpow_mul hr0.le]
        _ ≤ (r : ℝ) ^ (-c) := Real.rpow_le_rpow_of_exponent_le hr (by linarith)
    have hm' : dBL (mixtureComparison Φ μ χ E δ ψ x₀ D r t) ν ≤ KG * (r : ℝ) ^ (-c) :=
      hm.trans (mul_le_mul_of_nonneg_left hδϑ hKG)
    have hrp : 0 ≤ (r : ℝ) ^ (-c) := Real.rpow_nonneg hr0.le _
    have h5 : (1 + KG) * (r : ℝ) ^ (-c) ≤ CM * (r : ℝ) ^ (-c) := mul_le_mul_of_nonneg_right hCM hrp
    linarith

/-- A failure set covered by three failure sets and a null set. -/
lemma measure_not_le_of_imp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {T A₁ A₂ A₃ G : Ω → Prop}
    (hG : ∀ᵐ w ∂P, G w) (h : ∀ w, A₁ w → A₂ w → A₃ w → G w → T w) :
    P {w | ¬ T w} ≤ P {w | ¬ A₁ w} + P {w | ¬ A₂ w} + P {w | ¬ A₃ w} := by
  have hN : P {w | ¬ G w} = 0 := ae_iff.1 hG
  calc P {w | ¬ T w} ≤ P ({w | ¬ A₁ w} ∪ {w | ¬ A₂ w} ∪ {w | ¬ A₃ w} ∪ {w | ¬ G w}) := by
        refine measure_mono fun w hw => ?_
        simp only [Set.mem_union, Set.mem_ofPred_eq] at hw ⊢
        by_contra hc
        push Not at hc
        exact hw (h w hc.1.1.1 hc.1.1.2 hc.1.2 hc.2)
    _ ≤ P ({w | ¬ A₁ w} ∪ {w | ¬ A₂ w} ∪ {w | ¬ A₃ w}) + P {w | ¬ G w} := measure_union_le _ _
    _ ≤ P {w | ¬ A₁ w} + P {w | ¬ A₂ w} + P {w | ¬ A₃ w} := by
        rw [hN, add_zero]
        exact (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)

end QD.Preparations
