module

public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusUnique
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.SpectralMeasureUnique
public import UnboundedSpectral.Statements.BorelCalculusMeasures
import UnboundedSpectral.Proofs.BorelCalculusMeasures.Resolvent
import UnboundedSpectral.Proofs.BorelCalculusAlgebra
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Proof of the resolvent, projection and spectral-measure clauses of the Borel calculus

The resolvent clause is `isResolvent`. Every spectral measure of `ψ` is the one the calculus provides
(`SpectralMeasureUnique`), so `⟪ψ, Φ f ψ⟫ = ∫ f dμ` for each of them. With `(Φ f)† = Φ f̄` and multiplicativity
(`BorelCalculusAlgebra`), `⟪Φ f ψ, Φ g ψ⟫ = ⟪ψ, Φ (f̄ g) ψ⟫`; at `g = f` this gives `‖Φ f ψ‖² = ∫ |f|² dμ`, at `f = g = 1_B` it gives
`μ(B) = ‖1_B(A) ψ‖²`, and at `g = (s - z)⁻¹ f` with the resolvent clause it gives the Stieltjes transform of `|f|² μ`.
`1_B(A)` is a projection since `1_B² = 1_B` and `1̄_B = 1_B`.
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusMeasures

open UnboundedSpectral.BorelCalculusAlgebra (bounded_mul_real measurable_conj)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- Every spectral measure of `ψ` represents the calculus at `ψ`. -/
lemma inner_eq_integral (huniq : SpectralMeasureUnique.Stmt) (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℂ} (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) :
    ⟪ψ, Φ f ψ⟫_ℂ = ∫ s, f s ∂μ := by
  obtain ⟨μ₀, hμ₀, hint⟩ := hΦ.2 ψ
  rw [hint f hf hb, huniq E A hΦ.1 ψ μ₀ μ hμ₀ hμ]

lemma bounded_conj {f : ℝ → ℂ} (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) : ∃ C : ℝ, ∀ s, ‖conj (f s)‖ ≤ C := by
  obtain ⟨C, hC⟩ := hb
  exact ⟨C, fun s => by rw [Complex.norm_conj]; exact hC s⟩

/-- `⟪Φ f ψ, Φ g ψ⟫ = ⟪ψ, Φ (f̄ g) ψ⟫`. -/
lemma inner_apply_apply (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {f g : ℝ → ℂ}
    (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (ψ : E) :
    ⟪Φ f ψ, Φ g ψ⟫_ℂ = ⟪ψ, Φ ((fun s => conj (f s)) * g) ψ⟫_ℂ := by
  have hA := hAlg E A Φ hΦ
  rw [(hA.2 _ g (measurable_conj hf) (bounded_conj hfb) hg hgb).2.2.1, (hA.2 f g hf hfb hg hgb).2.2.2.1,
    ← ContinuousLinearMap.adjoint_inner_right]
  rfl

/-- `‖Φ f ψ‖² = ∫ |f|² dμ` for every spectral measure `μ` of `ψ`. -/
lemma norm_sq_eq_integral (huniq : SpectralMeasureUnique.Stmt) (hAlg : BorelCalculusAlgebra.Stmt)
    (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) {ψ : E} {μ : Measure ℝ}
    (hμ : IsSpectralMeasure A ψ μ) : ‖Φ f ψ‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ := by
  have h1 : ⟪Φ f ψ, Φ f ψ⟫_ℂ = ((∫ s, ‖f s‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [inner_apply_apply hAlg hΦ hf hb hf hb,
      inner_eq_integral huniq hΦ ((measurable_conj hf).mul hf) (bounded_mul_real (bounded_conj hb) hb) hμ,
      ← integral_complex_ofReal]
    congr 1
    funext s
    rw [Pi.mul_apply, Complex.conj_mul', Complex.ofReal_pow]
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h1]
  rfl

lemma measurable_indicator {B : Set ℝ} (hB : MeasurableSet B) : Measurable (B.indicator (1 : ℝ → ℂ)) :=
  measurable_const.indicator hB

lemma bounded_indicator (B : Set ℝ) : ∃ C : ℝ, ∀ s, ‖B.indicator (1 : ℝ → ℂ) s‖ ≤ C := by
  refine ⟨1, fun s => ?_⟩
  by_cases h : s ∈ B <;> simp [h]

/-- The spectral measure is the paper's `B ↦ ‖1_B(A) ψ‖²`. -/
lemma measure_eq (huniq : SpectralMeasureUnique.Stmt) (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ)
    {ψ : E} {μ : Measure ℝ} (hμ : IsSpectralMeasure A ψ μ) {B : Set ℝ} (hB : MeasurableSet B) :
    μ B = ENNReal.ofReal (‖Φ (B.indicator 1) ψ‖ ^ 2) := by
  have : IsFiniteMeasure μ := hμ.1
  rw [norm_sq_eq_integral huniq hAlg hΦ (measurable_indicator hB) (bounded_indicator B) hμ]
  have h : (fun s => ‖B.indicator (1 : ℝ → ℂ) s‖ ^ 2) = B.indicator 1 := by
    funext s
    by_cases hs : s ∈ B <;> simp [hs]
  rw [h, integral_indicator_one hB, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ B)]

/-- `|f|² μ` is a spectral measure of `Φ f ψ`. -/
lemma isSpectralMeasure_apply (huniq : SpectralMeasureUnique.Stmt) (hAlg : BorelCalculusAlgebra.Stmt)
    (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℂ} (hf : Measurable f) (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) {ψ : E} {μ : Measure ℝ}
    (hμ : IsSpectralMeasure A ψ μ) :
    IsSpectralMeasure A (Φ f ψ) (μ.withDensity fun s => ENNReal.ofReal (‖f s‖ ^ 2)) := by
  have : IsFiniteMeasure μ := hμ.1
  obtain ⟨C, hC⟩ := hb
  have hm2 : Measurable fun s => ‖f s‖ ^ 2 := hf.norm.pow_const 2
  refine ⟨isFiniteMeasure_withDensity_ofReal ?_, fun z hz φ hφ => ?_⟩
  · refine (Integrable.of_bound hm2.aestronglyMeasurable (C ^ 2) (Filter.Eventually.of_forall fun s => ?_)).2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC s) 2
  have hR := (isResolvent hAlg hΦ hz).2 φ
  rw [hφ] at hR
  have hmz := measurable_inv_sub z
  have hbz := bounded_inv_sub hz
  have hmul : Φ ((fun s : ℝ => ((s : ℂ) - z)⁻¹) * f) ψ = Φ (fun s : ℝ => ((s : ℂ) - z)⁻¹) (Φ f ψ) := by
    rw [((hAlg E A Φ hΦ).2 _ f hmz hbz hf ⟨C, hC⟩).2.2.1]
    rfl
  rw [← hR, ← hmul,
    inner_apply_apply hAlg hΦ hf ⟨C, hC⟩ (hmz.mul hf) (bounded_mul_real hbz ⟨C, hC⟩),
    inner_eq_integral huniq hΦ ((measurable_conj hf).mul (hmz.mul hf))
      (bounded_mul_real (bounded_conj ⟨C, hC⟩) (bounded_mul_real hbz ⟨C, hC⟩)) hμ,
    integral_withDensity_eq_integral_toReal_smul (f := fun s => ENNReal.ofReal (‖f s‖ ^ 2)) hm2.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  congr 1
  funext s
  rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, Pi.mul_apply, Pi.mul_apply, Complex.ofReal_pow,
    ← Complex.conj_mul']
  ring

/-- The resolvent, projection and spectral-measure clauses of the Borel calculus. -/
theorem proof : UnboundedSpectral.BorelCalculusExists.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.SpectralMeasureUnique.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt := by
  intro _ _ hAlg huniq E _ _ _ A Φ hΦ
  refine ⟨fun z hz => isResolvent hAlg hΦ hz, fun B hB => ?_, fun ψ μ => ?_,
    fun f hf hb ψ μ hμ => ⟨inner_eq_integral huniq hΦ hf hb hμ, norm_sq_eq_integral huniq hAlg hΦ hf hb hμ,
      isSpectralMeasure_apply huniq hAlg hΦ hf hb hμ⟩⟩
  · have hA := (hAlg E A Φ hΦ).2 _ _ (measurable_indicator hB) (bounded_indicator B) (measurable_indicator hB)
      (bounded_indicator B)
    have hsq : B.indicator (1 : ℝ → ℂ) * B.indicator 1 = B.indicator 1 := by
      funext s
      by_cases hs : s ∈ B <;> simp [hs]
    have hconj : (fun s => conj (B.indicator (1 : ℝ → ℂ) s)) = B.indicator 1 := by
      funext s
      by_cases hs : s ∈ B <;> simp [hs]
    refine ⟨?_, ?_⟩
    · change Φ (B.indicator 1) * Φ (B.indicator 1) = Φ (B.indicator 1)
      rw [← hA.2.2.1, hsq]
    · rw [ContinuousLinearMap.isSelfAdjoint_iff', ← hA.2.2.2.1, hconj]
  · obtain ⟨μ₀, hμ₀, -⟩ := hΦ.2 ψ
    constructor
    · intro hμ
      have hEq : μ = μ₀ := Measure.ext fun B hB => by rw [hμ B hB, measure_eq huniq hAlg hΦ hμ₀ hB]
      rw [hEq]
      exact hμ₀
    · intro hμ B hB
      exact measure_eq huniq hAlg hΦ hμ hB

end UnboundedSpectral.BorelCalculusMeasures
