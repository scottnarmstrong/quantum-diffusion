module

public import QD.Proofs.Freeze.Transform

/-!
# Proposition 20.2: the last identity (vector-valued Plancherel in `λ`)

"Both inputs are therefore evaluated at the same time, and vector-valued Plancherel in `λ` and
(20.1) give the identity." Plancherel is done by hand: `U¹_λ` is the inverse transform of `g¹`, Fubini moves the transform
onto `B U²_λ`, and the transform of `U²` is `δ' g²`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ContDiff ComplexConjugate

namespace QD.Freeze

open QD.Lib.FourierProfile

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {f χ₁ χ₂ : ℝ → ℝ} {E δ δ' : ℝ}

lemma conj_phase (w l δ' : ℝ) : conj (cexp (-(I * w * l / δ'))) = cexp (I * w * l / δ') := by
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_neg, map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring

lemma conj_two_pi_inv : conj ((2 * Real.pi : ℂ)⁻¹) = (2 * Real.pi : ℂ)⁻¹ := by
  rw [map_inv₀, map_mul, Complex.conj_ofReal, map_ofNat]

/-- `⟪ψ₁, Υ_q(τ) ψ₂⟫ = δ⁻¹ ⟪e^{-ir²τH} F₁(H)ψ₁, 𝗆_q e^{-ir²τH} F₂(H)ψ₂⟫` (20.1). -/
lemma inner_upsilonOp (hU : UnitaryGroup.Stmt) (hΦ : IsBorelCalculus A Φ) (r : ℝ) (q : R3) (τ : ℝ)
    (ψ₁ ψ₂ : Hil M) :
    ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q τ ψ₂⟫_ℂ = (δ : ℂ)⁻¹ * ⟪evol Φ (r ^ 2 * τ) (Φ (filterFn χ₁ E δ) ψ₁),
      phaseMultiplier M q r (evol Φ (r ^ 2 * τ) (Φ (filterFn χ₂ E δ) ψ₂))⟫_ℂ := by
  rw [upsilonOp, smul_apply, inner_smul_right]
  congr 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right, ← adjoint_evol_neg hU hΦ (r ^ 2 * τ),
    ContinuousLinearMap.adjoint_inner_left]

/-- **Plancherel by hand**: if `U₁(λ) = (2π)⁻¹ ∫ e^{-iωλ/δ'} g₁(ω) dω` and `∫ e^{iωλ/δ'} U₂(λ) dλ = δ' g₂(ω)`, then
`∫ ⟪U₁, B U₂⟫ dλ = (δ'/2π) ∫ ⟪g₁, B g₂⟫ dω`. -/
lemma integral_inner_of_transform {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    (B : X →L[ℂ] X) {U₁ U₂ g₁ g₂ : ℝ → X} (δ' : ℝ)
    (hinv : ∀ l, U₁ l = ((2 * Real.pi : ℂ)⁻¹) • ∫ w : ℝ, cexp (-(I * w * l / δ')) • g₁ w)
    (htr : ∀ w : ℝ, ∫ l : ℝ, cexp (I * w * l / δ') • U₂ l = (δ' : ℂ) • g₂ w)
    (hg₁i : Integrable g₁) (hg₁c : Continuous g₁) (hU₂i : Integrable U₂) (hU₂c : Continuous U₂) :
    ∫ l, ⟪U₁ l, B (U₂ l)⟫_ℂ = ((δ' / (2 * Real.pi) : ℝ) : ℂ) * ∫ w, ⟪g₁ w, B (g₂ w)⟫_ℂ := by
  set F : ℝ → ℝ → ℂ := fun l w => (2 * Real.pi : ℂ)⁻¹ * (cexp (I * w * l / δ') * ⟪g₁ w, B (U₂ l)⟫_ℂ) with hFd
  have hnorm : ∀ x : ℝ, ‖cexp (I * x / δ')‖ = 1 := fun x => by
    rw [show I * (x : ℂ) / δ' = I * ((x / δ' : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul]
  have hnorm' : ∀ w l : ℝ, ‖cexp (I * w * l / δ')‖ = 1 := fun w l => by
    rw [show I * (w : ℂ) * l / δ' = I * ((w * l : ℝ) : ℂ) / δ' by push_cast; ring, hnorm]
  have hprod : Integrable (uncurry F) (volume.prod volume) := by
    have hc : Continuous (uncurry F) := by
      change Continuous fun z : ℝ × ℝ =>
        (2 * Real.pi : ℂ)⁻¹ * (cexp (I * z.2 * z.1 / δ') * ⟪g₁ z.2, B (U₂ z.1)⟫_ℂ)
      exact continuous_const.mul ((by fun_prop : Continuous fun z : ℝ × ℝ => cexp (I * z.2 * z.1 / δ')).mul
        ((hg₁c.comp continuous_snd).inner (B.continuous.comp (hU₂c.comp continuous_fst))))
    have hb : Integrable (fun z : ℝ × ℝ => ‖U₂ z.1‖ * ‖g₁ z.2‖) (volume.prod volume) :=
      hU₂i.norm.mul_prod hg₁i.norm
    refine (hb.const_mul ((2 * Real.pi)⁻¹ * ‖B‖)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    change ‖(2 * Real.pi : ℂ)⁻¹ * (cexp (I * z.2 * z.1 / δ') * ⟪g₁ z.2, B (U₂ z.1)⟫_ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * ‖B‖ * (‖U₂ z.1‖ * ‖g₁ z.2‖)
    have h2pi : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
      rw [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [norm_mul, norm_mul, hnorm', one_mul, h2pi, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ‖⟪g₁ z.2, B (U₂ z.1)⟫_ℂ‖ ≤ ‖g₁ z.2‖ * ‖B (U₂ z.1)‖ := norm_inner_le_norm _ _
      _ ≤ ‖g₁ z.2‖ * (‖B‖ * ‖U₂ z.1‖) := mul_le_mul_of_nonneg_left (B.le_opNorm _) (norm_nonneg _)
      _ = ‖B‖ * (‖U₂ z.1‖ * ‖g₁ z.2‖) := by ring
  have hphase : ∀ l : ℝ, Integrable fun w : ℝ => cexp (-(I * w * l / δ')) • g₁ w := fun l => by
    refine hg₁i.norm.mono' (((by fun_prop : Continuous fun w : ℝ => cexp (-(I * w * l / δ'))).smul
      hg₁c).aestronglyMeasurable) (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_smul, show -(I * (w : ℂ) * l / δ') = I * ((-(w * l) : ℝ) : ℂ) / δ' by push_cast; ring, hnorm,
      one_mul]
  have step1 : ∀ l, ⟪U₁ l, B (U₂ l)⟫_ℂ = ∫ w, F l w := fun l => by
    rw [hinv l, inner_smul_left, inner_integral_left (hphase l), ← integral_const_mul, conj_two_pi_inv]
    congr 1
    ext w
    rw [inner_smul_left, conj_phase]
  have step3 : ∀ w, ∫ l, F l w = (2 * Real.pi : ℂ)⁻¹ * ⟪g₁ w, B ((δ' : ℂ) • g₂ w)⟫_ℂ := fun w => by
    have hint : Integrable fun l : ℝ => cexp (I * w * l / δ') • U₂ l := by
      refine hU₂i.norm.mono' (((by fun_prop : Continuous fun l : ℝ => cexp (I * w * l / δ')).smul
        hU₂c).aestronglyMeasurable) (Filter.Eventually.of_forall fun l => ?_)
      rw [norm_smul, hnorm', one_mul]
    rw [← htr w, ← B.integral_comp_comm hint, ← integral_inner (B.integrable_comp hint), ← integral_const_mul]
    congr 1
    ext l
    rw [map_smul, inner_smul_right]
  simp only [step1]
  rw [integral_integral_swap hprod]
  simp only [step3, map_smul, inner_smul_right]
  rw [← integral_const_mul]
  congr 1
  ext w
  push_cast
  ring

section Core

variable (hA : BorelCalculusAlgebra.Stmt) (hM : BorelCalculusMeasures.Stmt) (hU : UnitaryGroup.Stmt)
  (hΦ : IsBorelCalculus A Φ) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ Set.Ioo (-1) 1) (hδ' : 0 < δ') (hδ : 0 < δ)
include hA hM hU hΦ hf hfs hδ' hδ

lemma integrable_freezeU {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (r t : ℝ) (ψ : Hil M) :
    Integrable (freezeU Φ χ f E δ δ' r t ψ) :=
  (continuous_freezeU hA hΦ hf hfs hδ' r t ψ).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_enlargedSupport hχc E δ δ')
      fun _ hl => freezeU_eq_zero hA hM hU hΦ hf hfs hδ' hχ hχc hδ r t ψ hl)

/-- **Vector-valued Plancherel in `λ`** for the vectors of Proposition 20.2. -/
lemma integral_inner_freezeU (hχ₂ : ContDiff ℝ ∞ χ₂) (hχ₂c : HasCompactSupport χ₂)
    (B : Hil M →L[ℂ] Hil M) (r t : ℝ) (ψ₁ ψ₂ : Hil M) :
    ∫ l, ⟪freezeU Φ χ₁ f E δ δ' r t ψ₁ l, B (freezeU Φ χ₂ f E δ δ' r t ψ₂ l)⟫_ℂ =
      ((δ' / (2 * Real.pi) : ℝ) : ℂ) * ∫ w, ((‖fhat f w‖ ^ 2 : ℝ) : ℂ) *
        ⟪evol Φ (r ^ 2 * t - w / δ') (Φ (filterFn χ₁ E δ) ψ₁),
          B (evol Φ (r ^ 2 * t - w / δ') (Φ (filterFn χ₂ E δ) ψ₂))⟫_ℂ := by
  rw [integral_inner_of_transform B δ' (freezeU_eq_inv hA hM hU hΦ hf hfs r t ψ₁)
    (integral_phase_freezeU hA hM hU hΦ hf hfs hδ' hχ₂ hχ₂c hδ r t ψ₂)
    (integrable_gvec hU hΦ hf hfs _ _) (continuous_gvec hU hΦ hf hfs _ _)
    (integrable_freezeU hA hM hU hΦ hf hfs hδ' hδ hχ₂ hχ₂c r t ψ₂) (continuous_freezeU hA hΦ hf hfs hδ' r t ψ₂)]
  congr 2
  ext w
  rw [gvec, gvec, inner_smul_left, map_smul, inner_smul_right, ← mul_assoc, Complex.conj_mul']
  push_cast
  ring

/-- **The last identity of Proposition 20.2**, with the integrability of both integrands. -/
theorem part_three (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₁c : HasCompactSupport χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hχ₂c : HasCompactSupport χ₂) (hf2 : 0 < ∫ θ, f θ ^ 2) {r : ℝ} (hr : 0 < r) (t : ℝ) (q : R3) (ψ₁ ψ₂ : Hil M) :
    Integrable (fun s => ⟪freezeU Φ χ₁ f E δ δ' r t ψ₁ s,
      phaseMultiplier M q r (freezeU Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ) (freezeMeasure δ' f) ∧
    Integrable (fun s => ((‖fourierR (fun θ => (f θ : ℂ)) s‖ ^ 2 : ℝ) : ℂ) *
      ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q (t - s / (r ^ 2 * δ')) ψ₂⟫_ℂ) ∧
    ∫ s, ⟪freezeU Φ χ₁ f E δ δ' r t ψ₁ s, phaseMultiplier M q r (freezeU Φ χ₂ f E δ δ' r t ψ₂ s)⟫_ℂ
        ∂freezeMeasure δ' f =
      ((δ / (2 * Real.pi * ∫ θ, f θ ^ 2) : ℝ) : ℂ) * ∫ s, ((‖fourierR (fun θ => (f θ : ℂ)) s‖ ^ 2 : ℝ) : ℂ) *
        ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q (t - s / (r ^ 2 * δ')) ψ₂⟫_ℂ := by
  have hpos : 0 < δ' * ∫ θ, f θ ^ 2 := mul_pos hδ' hf2
  have hfc := hasCompactSupport_of_tsupport hfs
  -- the right-hand integrand, through (20.1)
  have hrhs : (fun s => ((‖fourierR (fun θ => (f θ : ℂ)) s‖ ^ 2 : ℝ) : ℂ) *
      ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q (t - s / (r ^ 2 * δ')) ψ₂⟫_ℂ) = fun s =>
      (δ : ℂ)⁻¹ * (((‖fhat f s‖ ^ 2 : ℝ) : ℂ) *
        ⟪evol Φ (r ^ 2 * t - s / δ') (Φ (filterFn χ₁ E δ) ψ₁), phaseMultiplier M q r (evol Φ (r ^ 2 * t - s / δ') (Φ (filterFn χ₂ E δ) ψ₂))⟫_ℂ) := by
    ext s
    have ht : r ^ 2 * (t - s / (r ^ 2 * δ')) = r ^ 2 * t - s / δ' := by
      field_simp
    rw [inner_upsilonOp hU hΦ, ht, mul_left_comm]
    rfl
  have hVc : ∀ φ : Hil M, Continuous fun s : ℝ => evol Φ (r ^ 2 * t - s / δ') φ := fun φ =>
    (continuous_evol hU hΦ φ).comp (by fun_prop)
  have hm1 : ∀ v : Hil M, ‖phaseMultiplier M q r v‖ ≤ ‖phaseMultiplier M q r‖ * ‖v‖ := fun v => (phaseMultiplier M q r).le_opNorm v
  refine ⟨?_, ?_, ?_⟩
  · refine integrable_freezeMeasure (Continuous.integrable_of_hasCompactSupport ?_ ?_) hpos
    · exact (continuous_freezeU hA hΦ hf hfs hδ' r t ψ₁).inner
        ((phaseMultiplier M q r).continuous.comp (continuous_freezeU hA hΦ hf hfs hδ' r t ψ₂))
    · exact HasCompactSupport.intro (isCompact_enlargedSupport hχ₁c E δ δ') fun s hs => by
        rw [freezeU_eq_zero hA hM hU hΦ hf hfs hδ' hχ₁ hχ₁c hδ r t ψ₁ hs, inner_zero_left]
  · rw [hrhs]
    refine Integrable.const_mul ?_ _
    refine (integrable_norm_fhat_sq hf hfc).ofReal.mul_bdd (c := ‖(Φ (filterFn χ₁ E δ) ψ₁)‖ * (‖phaseMultiplier M q r‖ * ‖(Φ (filterFn χ₂ E δ) ψ₂)‖))
      ((hVc (Φ (filterFn χ₁ E δ) ψ₁)).inner ((phaseMultiplier M q r).continuous.comp (hVc (Φ (filterFn χ₂ E δ) ψ₂)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_evol_apply hU hΦ]
    refine mul_le_mul_of_nonneg_left ((hm1 _).trans ?_) (norm_nonneg _)
    rw [norm_evol_apply hU hΦ]
  · rw [integral_freezeMeasure _ hpos, integral_inner_freezeU hA hM hU hΦ hf hfs hδ' hδ hχ₂ hχ₂c (phaseMultiplier M q r) r t ψ₁ ψ₂,
      hrhs, integral_const_mul, Complex.real_smul]
    have hIc : ((∫ θ, f θ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf2.ne'
    have hδc : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    have hδ'c : (δ' : ℂ) ≠ 0 := by exact_mod_cast hδ'.ne'
    generalize (∫ w : ℝ, ((‖fhat f w‖ ^ 2 : ℝ) : ℂ) * ⟪evol Φ (r ^ 2 * t - w / δ') (Φ (filterFn χ₁ E δ) ψ₁),
      phaseMultiplier M q r (evol Φ (r ^ 2 * t - w / δ') (Φ (filterFn χ₂ E δ) ψ₂))⟫_ℂ) = X
    push_cast
    field_simp

end Core

end QD.Freeze
