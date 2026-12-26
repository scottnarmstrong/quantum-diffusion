module

public import QD.Proofs.Blocks.Bridge
public import QD.Proofs.Blocks.Window
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Proposition 21.1, step 4: replacing `U` by `W` in Proposition 20.2

proof of Proposition 21.1. The vectors `U_λ`, `W_λ` of Proposition 20.2 are continuous in `λ` (the calculus is bounded
and
linear, the window is Lipschitz), so all integrands are measurable. Then
`|⟪U¹, mU²⟫ - ⟪W¹, mW²⟫| ≤ (τ/2 + 1/2)(|U¹-W¹|² + |U²-W²|²) + (|U¹|² + |U²|²)/(2τ)` pointwise, and integrating gives the
error `ε_C` (with `τ = δ/δ'` later). Finally `⟪W¹, mW²⟫ = F₁F₂ ⟪φ₁, mφ₂⟫` and `ν = (δ'∫f²)⁻¹ dλ`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate

namespace QD.Blocks

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma norm_calc_sub_le (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {g g' : ℝ → ℂ}
    (hg : Measurable g) (hg' : Measurable g') (hgb' : ∃ C : ℝ, ∀ s, ‖g' s‖ ≤ C)
    {ε : ℝ} (hε : ∀ s, ‖g s - g' s‖ ≤ ε) : ‖Φ g - Φ g'‖ ≤ ε := by
  have hd : Measurable (g - g') := hg.sub hg'
  have hdb : ∃ C : ℝ, ∀ s, ‖(g - g') s‖ ≤ C := ⟨ε, hε⟩
  have hadd := ((hAlg _ A Φ hΦ).2 g' (g - g') hg' hgb' hd hdb).1
  rw [add_sub_cancel] at hadd
  rw [hadd, add_sub_cancel_left]
  exact norm_calc_le hAlg hΦ hd hε

lemma continuous_filterOp (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) {d : ℝ} (hd : 0 < d) :
    Continuous fun lam : ℝ => Φ (filterFn f lam d) := by
  have hm : ∀ lam, Measurable (filterFn f lam d) := fun lam => measurable_filterFn hf.continuous lam d
  have hb : ∀ lam, ∃ C' : ℝ, ∀ s, ‖filterFn f lam d s‖ ≤ C' := fun lam => ⟨C, norm_filterFn_le hC lam d⟩
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (K / d)) fun l l' => ?_).continuous
  rw [dist_eq_norm]
  refine norm_calc_sub_le hAlg hΦ (hm l) (hm l') (hb l') fun s => ?_
  unfold filterFn
  rw [← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm]
  refine (hf.dist_le_mul _ _).trans ?_
  have e : (s - l) / d - (s - l') / d = -(l - l') / d := by ring
  have hdist : dist ((s - l) / d) ((s - l') / d) = dist l l' / d := by
    rw [Real.dist_eq, Real.dist_eq, e, abs_div, abs_neg, abs_of_pos hd]
  rw [hdist, Real.coe_toNNReal _ (by positivity)]
  exact le_of_eq (by ring)

lemma continuous_freezeU (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) (χ : ℝ → ℝ) (E δ : ℝ) {δ' : ℝ} (hδ' : 0 < δ') (r t : ℝ)
    (ψ : Hil M) : Continuous (freezeU Φ χ f E δ δ' r t ψ) := by
  unfold freezeU
  exact (evol Φ (r ^ 2 * t)).continuous.comp
    ((continuous_filterOp hAlg hΦ hf hC hδ').clm_apply continuous_const)

lemma continuous_freezeW (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) {χ : ℝ → ℝ} (hχ : Continuous χ) (E δ : ℝ) {δ' : ℝ}
    (hδ' : 0 < δ') (r t : ℝ) (ψ : Hil M) : Continuous (freezeW Φ χ f E δ δ' r t ψ) := by
  unfold freezeW
  have h1 : Continuous (filterFn χ E δ) := by
    unfold filterFn
    exact Complex.continuous_ofReal.comp (hχ.comp (by fun_prop))
  have h2 : Continuous fun s => evol Φ (r ^ 2 * t) (Φ (filterFn f s δ') ψ) :=
    (evol Φ (r ^ 2 * t)).continuous.comp ((continuous_filterOp hAlg hΦ hf hC hδ').clm_apply continuous_const)
  exact h1.smul h2

/-- The pointwise replacement bound. -/
lemma norm_form_sub_le (m : Hil M →L[ℂ] Hil M) (hm : ∀ v, ‖m v‖ ≤ ‖v‖) (a₁ b₁ a₂ b₂ : Hil M) {τ : ℝ}
    (hτ : 0 < τ) :
    ‖⟪a₁, m a₂⟫_ℂ - ⟪b₁, m b₂⟫_ℂ‖ ≤
      (τ / 2 + 1 / 2) * (‖a₁ - b₁‖ ^ 2 + ‖a₂ - b₂‖ ^ 2) + (‖a₁‖ ^ 2 + ‖a₂‖ ^ 2) / (2 * τ) := by
  have e : ⟪a₁, m a₂⟫_ℂ - ⟪b₁, m b₂⟫_ℂ = ⟪a₁ - b₁, m a₂⟫_ℂ + ⟪b₁, m (a₂ - b₂)⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  rw [e]
  have h1 : ‖⟪a₁ - b₁, m a₂⟫_ℂ‖ ≤ ‖a₁ - b₁‖ * ‖a₂‖ :=
    (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul_of_nonneg_left (hm a₂) (norm_nonneg _))
  have h2 : ‖⟪b₁, m (a₂ - b₂)⟫_ℂ‖ ≤ (‖a₁‖ + ‖a₁ - b₁‖) * ‖a₂ - b₂‖ := by
    refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_mul ?_ (hm _) (norm_nonneg _) (by positivity))
    calc ‖b₁‖ = ‖a₁ - (a₁ - b₁)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖a₁‖ + ‖a₁ - b₁‖ := norm_sub_le a₁ (a₁ - b₁)
  set D₁ := ‖a₁ - b₁‖
  set D₂ := ‖a₂ - b₂‖
  set n₁ := ‖a₁‖
  set n₂ := ‖a₂‖
  have k1 : D₁ * n₂ ≤ τ / 2 * D₁ ^ 2 + n₂ ^ 2 / (2 * τ) := by
    have : 0 ≤ (τ * D₁ - n₂) ^ 2 / (2 * τ) := by positivity
    have e2 : (τ * D₁ - n₂) ^ 2 / (2 * τ) = τ / 2 * D₁ ^ 2 + n₂ ^ 2 / (2 * τ) - D₁ * n₂ := by
      field_simp
      ring
    linarith
  have k2 : n₁ * D₂ ≤ τ / 2 * D₂ ^ 2 + n₁ ^ 2 / (2 * τ) := by
    have : 0 ≤ (τ * D₂ - n₁) ^ 2 / (2 * τ) := by positivity
    have e2 : (τ * D₂ - n₁) ^ 2 / (2 * τ) = τ / 2 * D₂ ^ 2 + n₁ ^ 2 / (2 * τ) - n₁ * D₂ := by
      field_simp
      ring
    linarith
  have k3 : D₁ * D₂ ≤ (D₁ ^ 2 + D₂ ^ 2) / 2 := by nlinarith [sq_nonneg (D₁ - D₂)]
  have e3 : (τ / 2 + 1 / 2) * (D₁ ^ 2 + D₂ ^ 2) + (n₁ ^ 2 + n₂ ^ 2) / (2 * τ) =
      (τ / 2 * D₁ ^ 2 + n₂ ^ 2 / (2 * τ)) + (τ / 2 * D₂ ^ 2 + n₁ ^ 2 / (2 * τ)) + (D₁ ^ 2 + D₂ ^ 2) / 2 := by ring
  rw [e3]
  refine (norm_add_le _ _).trans ?_
  nlinarith

lemma norm_phase_apply_le (q : R3) (r : ℝ) (v : Hil M) : ‖phaseMultiplier M q r v‖ ≤ ‖v‖ := by
  unfold phaseMultiplier
  refine QD.Lib.DistanceMultiplier.norm_siteMultiplier_le (fun z => ?_) v
  rw [mul_comm]
  exact (Complex.norm_exp_ofReal_mul_I _).le

/-- The integrated replacement bound, in `L²(ν)`. -/
lemma freeze_replace (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {f : ℝ → ℝ} {K : NNReal}
    (hf : LipschitzWith K f) {C : ℝ} (hC : ∀ θ, |f θ| ≤ C) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : Continuous χ₁)
    (hχ₂ : Continuous χ₂) (E δ : ℝ) {δ' : ℝ} (hδ' : 0 < δ') (r t : ℝ) (q : R3) (ψ₁ ψ₂ : Hil M) {τ : ℝ}
    (hτ : 0 < τ)
    (hU₁ : Integrable (fun s => ‖freezeU Φ χ₁ f E δ δ' r t ψ₁ s‖ ^ 2) (freezeMeasure δ' f))
    (hW₁ : Integrable (fun s => ‖freezeW Φ χ₁ f E δ δ' r t ψ₁ s‖ ^ 2) (freezeMeasure δ' f))
    (hU₂ : Integrable (fun s => ‖freezeU Φ χ₂ f E δ δ' r t ψ₂ s‖ ^ 2) (freezeMeasure δ' f))
    (hW₂ : Integrable (fun s => ‖freezeW Φ χ₂ f E δ δ' r t ψ₂ s‖ ^ 2) (freezeMeasure δ' f))
    (hlhs : Integrable (fun s => ⟪freezeU Φ χ₁ f E δ δ' r t ψ₁ s,
      phaseMultiplier M q r (freezeU Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ) (freezeMeasure δ' f)) :
    Integrable (fun s => ⟪freezeW Φ χ₁ f E δ δ' r t ψ₁ s,
      phaseMultiplier M q r (freezeW Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ) (freezeMeasure δ' f) ∧
    ‖(∫ s, ⟪freezeU Φ χ₁ f E δ δ' r t ψ₁ s, phaseMultiplier M q r (freezeU Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ
        ∂freezeMeasure δ' f) -
      ∫ s, ⟪freezeW Φ χ₁ f E δ δ' r t ψ₁ s, phaseMultiplier M q r (freezeW Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ
        ∂freezeMeasure δ' f‖ ≤
      (τ / 2 + 1 / 2) * ((∫ s, ‖freezeU Φ χ₁ f E δ δ' r t ψ₁ s - freezeW Φ χ₁ f E δ δ' r t ψ₁ s‖ ^ 2
          ∂freezeMeasure δ' f) +
        ∫ s, ‖freezeU Φ χ₂ f E δ δ' r t ψ₂ s - freezeW Φ χ₂ f E δ δ' r t ψ₂ s‖ ^ 2 ∂freezeMeasure δ' f) +
      ((∫ s, ‖freezeU Φ χ₁ f E δ δ' r t ψ₁ s‖ ^ 2 ∂freezeMeasure δ' f) +
        ∫ s, ‖freezeU Φ χ₂ f E δ δ' r t ψ₂ s‖ ^ 2 ∂freezeMeasure δ' f) / (2 * τ) := by
  set ν := freezeMeasure δ' f
  set U₁ := freezeU Φ χ₁ f E δ δ' r t ψ₁
  set U₂ := freezeU Φ χ₂ f E δ δ' r t ψ₂
  set W₁ := freezeW Φ χ₁ f E δ δ' r t ψ₁
  set W₂ := freezeW Φ χ₂ f E δ δ' r t ψ₂
  set m := phaseMultiplier M q r
  have cU₁ : Continuous U₁ := continuous_freezeU hAlg hΦ hf hC χ₁ E δ hδ' r t ψ₁
  have cU₂ : Continuous U₂ := continuous_freezeU hAlg hΦ hf hC χ₂ E δ hδ' r t ψ₂
  have cW₁ : Continuous W₁ := continuous_freezeW hAlg hΦ hf hC hχ₁ E δ hδ' r t ψ₁
  have cW₂ : Continuous W₂ := continuous_freezeW hAlg hΦ hf hC hχ₂ E δ hδ' r t ψ₂
  have hD : ∀ {U W : ℝ → Hil M}, Continuous U → Continuous W → Integrable (fun s => ‖U s‖ ^ 2) ν →
      Integrable (fun s => ‖W s‖ ^ 2) ν → Integrable (fun s => ‖U s - W s‖ ^ 2) ν := by
    intro U W cU cW iU iW
    refine ((iU.add iW).const_mul 2).mono' ((cU.sub cW).norm.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 := norm_sub_le (U s) (W s)
    have h2 : ‖U s - W s‖ ^ 2 ≤ (‖U s‖ + ‖W s‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    change ‖U s - W s‖ ^ 2 ≤ 2 * (‖U s‖ ^ 2 + ‖W s‖ ^ 2)
    nlinarith [sq_nonneg (‖U s‖ - ‖W s‖)]
  have iD₁ := hD cU₁ cW₁ hU₁ hW₁
  have iD₂ := hD cU₂ cW₂ hU₂ hW₂
  have hWW : Integrable (fun s => ⟪W₁ s, m (W₂ s)⟫_ℂ) ν := by
    refine ((hW₁.add hW₂).const_mul (1 / 2)).mono'
      ((continuous_inner.comp (cW₁.prodMk (m.continuous.comp cW₂))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun s => ?_)
    refine (norm_inner_le_norm (𝕜 := ℂ) _ _).trans ?_
    have h1 := norm_phase_apply_le (M := M) q r (W₂ s)
    have h2 : ‖W₁ s‖ * ‖m (W₂ s)‖ ≤ ‖W₁ s‖ * ‖W₂ s‖ := mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    change ‖W₁ s‖ * ‖m (W₂ s)‖ ≤ 1 / 2 * (‖W₁ s‖ ^ 2 + ‖W₂ s‖ ^ 2)
    nlinarith [sq_nonneg (‖W₁ s‖ - ‖W₂ s‖)]
  refine ⟨hWW, ?_⟩
  rw [← integral_sub hlhs hWW]
  have iA : Integrable (fun s => ‖U₁ s - W₁ s‖ ^ 2 + ‖U₂ s - W₂ s‖ ^ 2) ν := iD₁.add iD₂
  have iB : Integrable (fun s => ‖U₁ s‖ ^ 2 + ‖U₂ s‖ ^ 2) ν := hU₁.add hU₂
  have hB : Integrable (fun s => (τ / 2 + 1 / 2) * (‖U₁ s - W₁ s‖ ^ 2 + ‖U₂ s - W₂ s‖ ^ 2) +
      (‖U₁ s‖ ^ 2 + ‖U₂ s‖ ^ 2) / (2 * τ)) ν :=
    (iA.const_mul _).add (iB.div_const _)
  refine (norm_integral_le_of_norm_le hB (Filter.Eventually.of_forall fun s =>
    norm_form_sub_le m (norm_phase_apply_le q r) (U₁ s) (W₁ s) (U₂ s) (W₂ s) hτ)).trans_eq ?_
  rw [integral_add (iA.const_mul _) (iB.div_const _), integral_const_mul, integral_div,
    integral_add iD₁ iD₂, integral_add hU₁ hU₂]

/-- `⟪W¹_λ, mW²_λ⟫ = F₁(λ)F₂(λ)⟪φ₁(λ), mφ₂(λ)⟫`. -/
lemma form_freezeW (χ₁ χ₂ f : ℝ → ℝ) (E δ δ' r t : ℝ) (q : R3) (ψ₁ ψ₂ : Hil M) (s : ℝ) :
    ⟪freezeW Φ χ₁ f E δ δ' r t ψ₁ s, phaseMultiplier M q r (freezeW Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ =
      ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) : ℝ) : ℂ) *
        ⟪evol Φ (r ^ 2 * t) (Φ (filterFn f s δ') ψ₁),
          phaseMultiplier M q r (evol Φ (r ^ 2 * t) (Φ (filterFn f s δ') ψ₂))⟫_ℂ := by
  unfold freezeW filterFn
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
  push_cast
  ring

/-- Integrals against `ν = (δ'∫f²)⁻¹ dλ`. -/
lemma integral_freezeMeasure (δ' : ℝ) (f : ℝ → ℝ) (hpos : 0 < δ' * ∫ θ, f θ ^ 2) (g : ℝ → ℂ) :
    ∫ s, g s ∂freezeMeasure δ' f = (((δ' * ∫ θ, f θ ^ 2)⁻¹ : ℝ) : ℂ) * ∫ s, g s := by
  unfold freezeMeasure
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, Complex.real_smul]

end QD.Blocks
