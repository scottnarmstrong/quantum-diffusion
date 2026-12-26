module

public import QD.Statements.P1.DMIndepClaim
public import QD.Lib.DecayingSolution
public import QD.Lib.RandomLocalCore
public import QD.Lib.QuadFormSmul
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Text claim `DMIndepClaim`: the limit coefficients, hence `𝒟_M(E)`, are unique

Source: §3.5, with the argument of §4.1.

For a smooth compactly supported `f₁`, the decaying solution `ū` of `-∇·a∇ū + v_*⁻¹ρū = ρf₁` is given by its Fourier multiplier
(`QD.Lib.DecayingSolution.isDecayingSolution_fourier`). The limit in probability is unique, so `ρ ∫ f₂ ū = ρ' ∫ f₂ ū'` for all
tests `f₂`, hence `ρū = ρ'ū'`; by Fourier inversion the multipliers agree: `ρ²/(4π²wᵗaw + ζρ) = ρ'²/(4π²wᵗa'w + ζρ')` wherever
`f̂₁(w) ≠ 0`, in particular near `w = 0` for a bump `f₁`. At `w = 0` this gives `ρ = ρ'`; then the quadratic forms agree near `0`,
hence everywhere, and the symmetric matrices agree.
-/

public section

open MeasureTheory Filter Topology QD.Lib.DecayingSolution QD.Lib.QuadFormSmul
open scoped FourierTransform ContDiff

namespace QD.DMIndepClaim

/-- Two constant limits in probability of one family on a probability space are equal. -/
lemma const_eq_of_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℝ → Ω → ℂ} {c d : ℂ} (h1 : TendstoInMeasure P F atTop fun _ => c)
    (h2 : TendstoInMeasure P F atTop fun _ => d) : c = d :=
  (tendstoInMeasure_ae_unique h1 h2).exists.choose_spec

lemma quadForm_nonneg_of_posDef {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : a.PosDef) (w : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ quadForm a w := by
  simpa [quadForm] using ha.posSemidef.dotProduct_mulVec_nonneg w.ofLp

/-- The decaying solution of `(-div a∇ + ζρ)u = ρf` by its Fourier multiplier. -/
noncomputable def sol (a : Matrix (Fin 3) (Fin 3) ℝ) (ζ : ℂ) (ρ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℂ) :
    EuclideanSpace ℝ (Fin 3) → ℂ :=
  fun y => 𝓕 (symb a (ζ * ρ) ρ f) (-y)

lemma re_mul_pos {v ρ : ℝ} (hv : 0 < v) (hρ : 0 < ρ) : 0 < (((v : ℂ))⁻¹ * ρ).re := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  positivity

lemma isDecayingSolution_sol {a : Matrix (Fin 3) (Fin 3) ℝ} (ha : a.PosDef) {v ρ : ℝ} (hv : 0 < v) (hρ : 0 < ρ)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ContDiff ℝ ∞ f) (hfs : HasCompactSupport f) :
    IsDecayingSolution a ρ ((v : ℂ)⁻¹) f (sol a ((v : ℂ)⁻¹) ρ f) :=
  isDecayingSolution_fourier (quadForm_nonneg_of_posDef ha) (re_mul_pos hv hρ) hf hfs

variable {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {E : ℝ} {a a' : Matrix (Fin 3) (Fin 3) ℝ} {ρ ρ' : ℝ}

/-- The two limits give the same pairing against every test `f₂`. -/
lemma pairing_eq (hv : 0 < vStarReal E) (h : AreLimitCoefficients P Φ E a ρ) (h' : AreLimitCoefficients P Φ E a' ρ')
    {f₁ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₁ : ContDiff ℝ ∞ f₁) (hc₁ : HasCompactSupport f₁)
    {f₂ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₂ : ContDiff ℝ ∞ f₂) (hc₂ : HasCompactSupport f₂) :
    (ρ : ℂ) * ∫ x, f₂ x * sol a ((vStarReal E : ℂ)⁻¹) ρ f₁ x =
      (ρ' : ℂ) * ∫ x, f₂ x * sol a' ((vStarReal E : ℂ)⁻¹) ρ' f₁ x :=
  const_eq_of_tendstoInMeasure (h.2.2 f₁ f₂ hf₁ hc₁ hf₂ hc₂ _ (isDecayingSolution_sol h.1 hv h.2.1 hf₁ hc₁))
    (h'.2.2 f₁ f₂ hf₁ hc₁ hf₂ hc₂ _ (isDecayingSolution_sol h'.1 hv h'.2.1 hf₁ hc₁))

/-- Hence `ρū = ρ'ū'` everywhere. -/
lemma sol_eq (hv : 0 < vStarReal E) (h : AreLimitCoefficients P Φ E a ρ) (h' : AreLimitCoefficients P Φ E a' ρ')
    {f₁ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₁ : ContDiff ℝ ∞ f₁) (hc₁ : HasCompactSupport f₁) (y : EuclideanSpace ℝ (Fin 3)) :
    (ρ : ℂ) * sol a ((vStarReal E : ℂ)⁻¹) ρ f₁ y = (ρ' : ℂ) * sol a' ((vStarReal E : ℂ)⁻¹) ρ' f₁ y := by
  set u := sol a ((vStarReal E : ℂ)⁻¹) ρ f₁
  set u' := sol a' ((vStarReal E : ℂ)⁻¹) ρ' f₁
  have hu : Continuous u := (isDecayingSolution_sol h.1 hv h.2.1 hf₁ hc₁).1.continuous
  have hu' : Continuous u' := (isDecayingSolution_sol h'.1 hv h'.2.1 hf₁ hc₁).1.continuous
  have hc : Continuous fun x => (ρ : ℂ) * u x := continuous_const.mul hu
  have hc' : Continuous fun x => (ρ' : ℂ) * u' x := continuous_const.mul hu'
  have hae := ae_eq_of_integral_contDiff_smul_eq (μ := volume) hc.locallyIntegrable hc'.locallyIntegrable
    fun g hg hgs => by
      have hG : ContDiff ℝ ∞ fun x => (g x : ℂ) := Complex.ofRealCLM.contDiff.comp hg
      have hGs : HasCompactSupport fun x => (g x : ℂ) := hgs.comp_left Complex.ofReal_zero
      have e := pairing_eq hv h h' hf₁ hc₁ hG hGs
      simp only [Complex.real_smul]
      rw [show (fun x => (g x : ℂ) * ((ρ : ℂ) * u x)) = fun x => (ρ : ℂ) * ((g x : ℂ) * u x) from
          funext fun x => by ring,
        show (fun x => (g x : ℂ) * ((ρ' : ℂ) * u' x)) = fun x => (ρ' : ℂ) * ((g x : ℂ) * u' x) from
          funext fun x => by ring, integral_const_mul, integral_const_mul]
      exact e
  exact congrFun ((hc.ae_eq_iff_eq volume hc').1 hae) y

/-- An integrable continuous function with vanishing Fourier transform vanishes. -/
lemma eq_zero_of_fourier_eq_zero {G : EuclideanSpace ℝ (Fin 3) → ℂ} (hG : Continuous G) (hGi : Integrable G)
    (h0 : 𝓕 G = 0) : G = 0 := by
  have h := hG.fourierInv_fourier_eq hGi (by rw [h0]; exact integrable_zero _ _ _)
  rw [← h, h0]
  funext v
  simp [Real.fourierInv_eq]

/-- Hence the multipliers agree: `ρ · ρ f̂/(4π²wᵗaw + ζρ) = ρ' · ρ' f̂/(4π²wᵗa'w + ζρ')`. -/
lemma symb_eq (hv : 0 < vStarReal E) (h : AreLimitCoefficients P Φ E a ρ) (h' : AreLimitCoefficients P Φ E a' ρ')
    {f₁ : EuclideanSpace ℝ (Fin 3) → ℂ} (hf₁ : ContDiff ℝ ∞ f₁) (hc₁ : HasCompactSupport f₁) (w : EuclideanSpace ℝ (Fin 3)) :
    (ρ : ℂ) * symb a ((vStarReal E : ℂ)⁻¹ * ρ) ρ f₁ w = (ρ' : ℂ) * symb a' ((vStarReal E : ℂ)⁻¹ * ρ') ρ' f₁ w := by
  set g := symb a ((vStarReal E : ℂ)⁻¹ * ρ) ρ f₁
  set g' := symb a' ((vStarReal E : ℂ)⁻¹ * ρ') ρ' f₁
  have hm : Moments g :=
    moments_symb (quadForm_nonneg_of_posDef h.1) (re_mul_pos hv h.2.1) ρ (hc₁.toSchwartzMap hf₁)
  have hm' : Moments g' :=
    moments_symb (quadForm_nonneg_of_posDef h'.1) (re_mul_pos hv h'.2.1) ρ' (hc₁.toSchwartzMap hf₁)
  have hG := eq_zero_of_fourier_eq_zero (G := fun w => (ρ : ℂ) * g w - (ρ' : ℂ) * g' w)
    ((continuous_const.mul hm.1).sub (continuous_const.mul hm'.1))
    ((hm.integrable.const_mul _).sub (hm'.integrable.const_mul _)) ?_
  · exact sub_eq_zero.1 (congrFun hG w)
  funext x
  have e := sol_eq hv h h' hf₁ hc₁ (-x)
  simp only [sol, neg_neg] at e
  have i1 : Integrable fun v => (ρ : ℂ) * (Real.fourierChar (-inner ℝ v x) • g v) :=
    ((Real.fourierIntegral_convergent_iff x).2 hm.integrable).const_mul _
  have i2 : Integrable fun v => (ρ' : ℂ) * (Real.fourierChar (-inner ℝ v x) • g' v) :=
    ((Real.fourierIntegral_convergent_iff x).2 hm'.integrable).const_mul _
  rw [Real.fourier_eq, Real.fourier_eq] at e
  rw [Real.fourier_eq, Pi.zero_apply, ← sub_eq_zero.2 e, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub i1 i2]
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

/-- A smooth compactly supported test whose Fourier transform does not vanish near `0`. -/
lemma exists_bump : ∃ f : EuclideanSpace ℝ (Fin 3) → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
    ∀ᶠ w in 𝓝 0, 𝓕 f w ≠ 0 := by
  let b : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨1, 2, one_pos, one_lt_two⟩
  have hf : ContDiff ℝ ∞ fun x => ((b x : ℝ) : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hfs : HasCompactSupport fun x => ((b x : ℝ) : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  refine ⟨_, hf, hfs, ?_⟩
  have hcont : Continuous (𝓕 fun x => ((b x : ℝ) : ℂ)) := by
    have := (𝓕 (hfs.toSchwartzMap hf)).continuous
    rwa [SchwartzMap.fourier_coe] at this
  refine hcont.continuousAt.eventually_ne ?_
  rw [Real.fourier_eq]
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul, integral_complex_ofReal]
  exact Complex.ofReal_ne_zero.2 b.integral_pos.ne'

lemma quadForm_single_add (b : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    quadForm b (WithLp.toLp 2 (Pi.single i 1 + Pi.single j 1)) = b i i + b i j + b j i + b j j := by
  simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct, Matrix.mulVec_single_one,
    single_one_dotProduct, Matrix.col_apply]
  ring

lemma quadForm_single (b : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    quadForm b (WithLp.toLp 2 (Pi.single i 1)) = b i i := by
  simp only [quadForm, Matrix.mulVec_single_one, single_one_dotProduct, Matrix.col_apply]

/-- Polarization: symmetric matrices with the same quadratic form are equal. -/
lemma eq_of_quadForm_eq (ha : a.IsHermitian) (ha' : a'.IsHermitian) (h : ∀ w, quadForm a w = quadForm a' w) :
    a = a' := by
  ext i j
  have h1 := h (WithLp.toLp 2 (Pi.single i 1 + Pi.single j 1))
  have h2 := h (WithLp.toLp 2 (Pi.single i 1))
  have h3 := h (WithLp.toLp 2 (Pi.single j 1))
  rw [quadForm_single_add, quadForm_single_add] at h1
  rw [quadForm_single, quadForm_single] at h2 h3
  have s : a j i = a i j := by simpa using ha.apply i j
  have s' : a' j i = a' i j := by simpa using ha'.apply i j
  linarith

/-- **The multiplier determines the pair.** -/
lemma coeff_eq_of_symb_eq {ζ : ℂ} (hζ : ζ ≠ 0) (ha : a.PosDef) (ha' : a'.PosDef) (hρ : 0 < ρ) (hρ' : 0 < ρ')
    (hd : ∀ w, ((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + ζ * ρ ≠ 0)
    (hd' : ∀ w, ((4 * Real.pi ^ 2 * quadForm a' w : ℝ) : ℂ) + ζ * ρ' ≠ 0)
    {f : EuclideanSpace ℝ (Fin 3) → ℂ} (hf : ∀ᶠ w in 𝓝 0, 𝓕 f w ≠ 0)
    (h : ∀ w, (ρ : ℂ) * symb a (ζ * ρ) ρ f w = (ρ' : ℂ) * symb a' (ζ * ρ') ρ' f w) : a = a' ∧ ρ = ρ' := by
  have key : ∀ᶠ w in 𝓝 0, (ρ : ℂ) ^ 2 * (((4 * Real.pi ^ 2 * quadForm a' w : ℝ) : ℂ) + ζ * ρ') =
      (ρ' : ℂ) ^ 2 * (((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) + ζ * ρ) := by
    filter_upwards [hf] with w hw
    have e := h w
    simp only [symb] at e
    have hdw := hd w
    have hdw' := hd' w
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc', div_eq_div_iff hdw hdw'] at e
    exact mul_left_cancel₀ hw (by linear_combination e)
  have e0 := key.self_of_nhds
  simp only [quadForm, WithLp.ofLp_zero, Matrix.mulVec_zero, dotProduct_zero, mul_zero, Complex.ofReal_zero,
    zero_add] at e0
  have hρρ : (ρ : ℂ) = ρ' := by
    have hz : ζ * ρ * ρ' * ((ρ : ℂ) - ρ') = 0 := by linear_combination e0
    have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
    have hρc' : (ρ' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ'.ne'
    simpa [hζ, hρc, hρc', sub_eq_zero] using hz
  have hrr : ρ = ρ' := Complex.ofReal_injective hρρ
  subst hrr
  refine ⟨eq_of_quadForm_eq ha.1 ha'.1 fun v => ?_, rfl⟩
  have hq : ∀ᶠ w in 𝓝 0, quadForm a w = quadForm a' w := by
    filter_upwards [key] with w hw
    have hρc : (ρ : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 hρ.ne')
    have e1 : ((4 * Real.pi ^ 2 * quadForm a' w : ℝ) : ℂ) = ((4 * Real.pi ^ 2 * quadForm a w : ℝ) : ℂ) :=
      mul_left_cancel₀ hρc (by linear_combination hw)
    have e2 := Complex.ofReal_injective e1
    have hπ : (4 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
    exact (mul_left_cancel₀ hπ e2).symm
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[≠] 0) (𝓝 0) := by
    have : Tendsto (fun t : ℝ => t • v) (𝓝 0) (𝓝 ((0 : ℝ) • v)) := (continuous_id.smul continuous_const).tendsto 0
    rw [zero_smul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨t, htv, ht0⟩ := ((ht.eventually hq).and self_mem_nhdsWithin).exists
  rw [quadForm_smul, quadForm_smul] at htv
  exact mul_left_cancel₀ (pow_ne_zero 2 ht0) htv

/-- **Uniqueness of the limit coefficients.** -/
lemma coeff_unique (hv : 0 < vStarReal E) (h : AreLimitCoefficients P Φ E a ρ)
    (h' : AreLimitCoefficients P Φ E a' ρ') : a = a' ∧ ρ = ρ' := by
  obtain ⟨f, hf, hfs, hne⟩ := exists_bump
  have hζ : ((vStarReal E : ℂ))⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2 hv.ne')
  exact coeff_eq_of_symb_eq hζ h.1 h'.1 h.2.1 h'.2.1
    (den_ne (quadForm_nonneg_of_posDef h.1) (re_mul_pos hv h.2.1))
    (den_ne (quadForm_nonneg_of_posDef h'.1) (re_mul_pos hv h'.2.1)) hne (symb_eq hv h h' hf hfs)

end QD.DMIndepClaim

/-- **Text claim `DMIndepClaim`** (§3.5): the limit coefficients, hence `𝒟_M(E)`, are
determined by their characterization, so they do not depend on the interval used in the construction. -/
theorem QD.DMIndepClaim.proof : QD.DMIndepClaim.Stmt := by
  intro μc cstar R _ M Ω _ P _ cf H _ _ Φ _ E hE1 hE2
  have hv : 0 < vStarReal E := by
    rw [QD.Lib.RandomLocalCore.vStarReal_eq]
    have : 0 < 4 - E ^ 2 := by nlinarith
    positivity
  have key : ∀ (a a' : Matrix (Fin 3) (Fin 3) ℝ) (ρ ρ' : ℝ), AreLimitCoefficients P Φ E a ρ →
      AreLimitCoefficients P Φ E a' ρ' → a = a' ∧ ρ = ρ' :=
    fun _ _ _ _ h h' => QD.DMIndepClaim.coeff_unique hv h h'
  refine ⟨key, ?_⟩
  rintro D D' ⟨a, ρ, h, rfl⟩ ⟨a', ρ', h', rfl⟩
  obtain ⟨rfl, rfl⟩ := key a a' ρ ρ' h h'
  rfl
