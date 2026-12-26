module

public import QD.Proofs.Freeze.Norms

/-!
# Proposition 20.2: the first part (`U, W ∈ L²`, `‖U‖² = Z_H`, (20.3))

proof of Proposition 20.2.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ContDiff

namespace QD.Freeze

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {f χ : ℝ → ℝ} {E δ δ' : ℝ}

lemma abs_sq_le_of_bound {C : ℝ} (hC : ∀ x, ‖χ x‖ ≤ C) (x : ℝ) : |χ x ^ 2| ≤ C ^ 2 := by
  rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using hC x) 2

/-- **The first part of Proposition 20.2**: `U, W ∈ L²(ℝ, dλ/(δ'∫f²); 𝓗)`, `‖U‖² = Z_H`, and (20.3) for every spectral
measure of `ψ`. -/
theorem part_one (hA : BorelCalculusAlgebra.Stmt) (hM : BorelCalculusMeasures.Stmt) (hU : UnitaryGroup.Stmt)
    (hΦ : IsBorelCalculus A Φ) (hδ' : 0 < δ') (hδδ : δ' ≤ δ) (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ Set.Ioo (-1) 1) (hf2 : 0 < ∫ θ, f θ ^ 2) (r t : ℝ) (ψ : Hil M) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) :
    Integrable (fun s => ‖freezeU Φ χ f E δ δ' r t ψ s‖ ^ 2) (freezeMeasure δ' f) ∧
    Integrable (fun s => ‖freezeW Φ χ f E δ δ' r t ψ s‖ ^ 2) (freezeMeasure δ' f) ∧
    ∫ s, ‖freezeU Φ χ f E δ δ' r t ψ s‖ ^ 2 ∂freezeMeasure δ' f = filterMass Φ χ E δ ψ ∧
    ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
      ∫ s, ‖freezeU Φ χ f E δ δ' r t ψ s - freezeW Φ χ f E δ δ' r t ψ s‖ ^ 2 ∂freezeMeasure δ' f ≤
        (⨆ θ, |deriv χ θ|) ^ 2 * (δ' / δ) ^ 2 *
          (μ {u | ∃ θ ∈ tsupport χ, ∃ v : ℝ, |v| ≤ δ' ∧ u = E + δ * θ + v}).toReal := by
  have hδ : 0 < δ := hδ'.trans_le hδδ
  have hfc := hasCompactSupport_of_tsupport hfs
  have hfcont := hf.continuous
  have hχcont := hχ.continuous
  have hpos : 0 < δ' * ∫ θ, f θ ^ 2 := mul_pos hδ' hf2
  obtain ⟨μ, hμ⟩ := exists_spectral hΦ ψ
  have : IsFiniteMeasure μ := hμ.1
  obtain ⟨Cχ, hCχ⟩ := hχc.exists_bound_of_continuous hχcont
  have hw : Measurable fun u => χ ((u - E) / δ) ^ 2 := by fun_prop
  have tU := window_tonelli hfcont hfc hδ' μ hw (fun u => abs_sq_le_of_bound hCχ ((u - E) / δ))
  have tW := window_tonelli hfcont hfc hδ' μ (measurable_const (a := (1 : ℝ))) (B := 1) (fun _ => by simp)
  have eU : (fun s => ‖freezeU Φ χ f E δ δ' r t ψ s‖ ^ 2) =
      fun s => ∫ u, f ((u - s) / δ') ^ 2 * χ ((u - E) / δ) ^ 2 ∂μ :=
    funext (norm_freezeU_sq hA hM hU hΦ hfcont hfc hχcont hχc hμ r t)
  have eW : (fun s => ‖freezeW Φ χ f E δ δ' r t ψ s‖ ^ 2) =
      fun s => χ ((s - E) / δ) ^ 2 * ∫ u, f ((u - s) / δ') ^ 2 * 1 ∂μ :=
    funext (norm_freezeW_sq hM hU hΦ hfcont hfc hμ r t)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eU]
    exact integrable_freezeMeasure tU.1 hpos
  · rw [eW]
    refine integrable_freezeMeasure (tW.1.bdd_mul (c := Cχ ^ 2) (by fun_prop) ?_) hpos
    exact Filter.Eventually.of_forall fun s => (Real.norm_eq_abs _).trans_le (abs_sq_le_of_bound hCχ _)
  · rw [eU, integral_freezeMeasure _ hpos, tU.2, filterMass,
      norm_sq_calc hM hΦ (measurable_filterFn hχcont E δ) (bdd_filterFn hχcont hχc E δ) hμ, smul_eq_mul]
    simp only [filterFn, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    field_simp
  · intro μ' hμ'
    have hμ's : IsSpectralMeasure A ψ μ' := ((hM _ A Φ hΦ).2.2.1 ψ μ').1 hμ'
    have : IsFiniteMeasure μ' := hμ's.1
    have hSm := measurableSet_enlargedSupport hχc E δ δ'
    have tS := window_tonelli hfcont hfc hδ' μ' (measurable_one.indicator hSm) (B := 1)
      (fun u => by
        unfold Set.indicator
        split_ifs <;> simp)
    rw [integral_freezeMeasure _ hpos, smul_eq_mul]
    calc (δ' * ∫ θ, f θ ^ 2)⁻¹ *
          ∫ s, ‖freezeU Φ χ f E δ δ' r t ψ s - freezeW Φ χ f E δ δ' r t ψ s‖ ^ 2
        ≤ (δ' * ∫ θ, f θ ^ 2)⁻¹ * ∫ s, ((⨆ θ, |deriv χ θ|) * (δ' / δ)) ^ 2 *
            ∫ u, f ((u - s) / δ') ^ 2 * (enlargedSupport χ E δ δ').indicator 1 u ∂μ' := by
          refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun s => by positivity) (tS.1.const_mul _)
            (Filter.Eventually.of_forall fun s => ?_)) (inv_nonneg.2 hpos.le)
          exact norm_freezeU_sub_freezeW_sq_le hA hM hU hΦ hfcont hfc hfs hχ hχc hδ' hδ hμ's r t s
      _ = _ := by
          rw [integral_const_mul, tS.2, integral_indicator_one hSm, measureReal_def]
          change _ = _ * _ * (μ' (enlargedSupport χ E δ δ')).toReal
          field_simp

end QD.Freeze
