module

public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Library: comparing integrals of a test through characteristic functions

proof of Proposition 22.2 (Step 5 of the proof of Proposition 22.3): "Its Fourier transform has `L¹` norm independent of `R`
and
`Q`, and its `L¹` norm on `{|q| > r^{β/80}}` is at most `C_N r^{-N}` … Fourier inversion and Step 4 give …". For a continuous
integrable `g : ℝⁿ → ℂ` with integrable transform and finite measures `ν₁, ν₂` whose characteristic functions differ by at most
`ε` on the ball of radius `T`, the integrals of `x ↦ g(R(x - u))` differ by at most
`ε ‖𝓕g‖₁ + (ν₁(ℝⁿ) + ν₂(ℝⁿ)) ∫_{|2πξ| > T/R} |𝓕g|`. For a Schwartz `g` the last integral is at most `(2πR/T)^N ∫ |ξ|^N |𝓕g|`.
-/

@[expose] public section

open MeasureTheory Complex Real
open scoped FourierTransform RealInnerProductSpace ContDiff

namespace QD.Lib.FourierCompare

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V]
  [BorelSpace V]

omit [FiniteDimensional ℝ V] [BorelSpace V] in
/-- `‖charFun ν t‖ ≤ ν(V)`. -/
lemma norm_charFun_le (ν : Measure V) [IsFiniteMeasure ν] (t : V) : ‖charFun ν t‖ ≤ ν.real Set.univ := by
  rw [charFun_apply]
  refine (norm_integral_le_of_norm_le_const (C := 1) (Filter.Eventually.of_forall fun x => ?_)).trans_eq (one_mul _)
  rw [Complex.norm_exp_ofReal_mul_I]

/-- **Fourier inversion against a finite measure**: `∫ g dν = ∫ 𝓕g(ξ) charFun ν (2πξ) dξ`. -/
lemma integral_eq_fourier (ν : Measure V) [IsFiniteMeasure ν] {g : V → ℂ} (hg : Continuous g) (hgi : Integrable g)
    (hFi : Integrable (𝓕 g)) : ∫ x, g x ∂ν = ∫ ξ, 𝓕 g ξ * charFun ν ((2 * π) • ξ) := by
  have hinv := hg.fourierInv_fourier_eq hgi hFi
  have hF : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hgi
  set k : V → V → ℂ := fun x ξ => Complex.exp (((2 * π * ⟪ξ, x⟫ : ℝ) : ℂ) * Complex.I) * 𝓕 g ξ with hk
  have hkint : Integrable (Function.uncurry k) (ν.prod volume) := by
    have h1 : Integrable (fun p : V × V => (1 : ℂ) * 𝓕 g p.2) (ν.prod volume) :=
      (integrable_const (1 : ℂ)).mul_prod hFi
    refine h1.mono (by unfold k; fun_prop) (Filter.Eventually.of_forall fun p => ?_)
    simp only [Function.uncurry, hk, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  calc ∫ x, g x ∂ν = ∫ x, (∫ ξ, k x ξ) ∂ν := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        rw [← congrFun hinv x, fourierInv_eq']
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        simp only [hk, smul_eq_mul]
    _ = ∫ ξ, ∫ x, k x ξ ∂ν := integral_integral_swap hkint
    _ = ∫ ξ, 𝓕 g ξ * charFun ν ((2 * π) • ξ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
        change ∫ x, k x ξ ∂ν = 𝓕 g ξ * charFun ν ((2 * π) • ξ)
        rw [charFun_apply, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        simp only [hk, real_inner_smul_right, real_inner_comm ξ x]
        push_cast
        ring_nf

/-- **Comparison through characteristic functions.** -/
lemma norm_integral_sub_le (ν₁ ν₂ : Measure V) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {g : V → ℂ}
    (hg : Continuous g) (hgi : Integrable g) (hFi : Integrable (𝓕 g)) {ε T : ℝ} (hε : 0 ≤ ε)
    (hch : ∀ t : V, ‖t‖ ≤ T → ‖charFun ν₁ t - charFun ν₂ t‖ ≤ ε) :
    ‖∫ x, g x ∂ν₁ - ∫ x, g x ∂ν₂‖ ≤
      ε * (∫ ξ, ‖𝓕 g ξ‖) + (ν₁.real Set.univ + ν₂.real Set.univ) *
        ∫ ξ in {ξ : V | T < ‖(2 * π) • ξ‖}, ‖𝓕 g ξ‖ := by
  have hF : Continuous (𝓕 g) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    continuous_inner hgi
  set m := ν₁.real Set.univ + ν₂.real Set.univ with hm
  have hm0 : 0 ≤ m := by positivity
  set A : Set V := {ξ : V | T < ‖(2 * π) • ξ‖} with hA
  have hAm : MeasurableSet A := measurableSet_lt measurable_const (by fun_prop)
  rw [integral_eq_fourier ν₁ hg hgi hFi, integral_eq_fourier ν₂ hg hgi hFi, ← integral_sub]
  rotate_left
  · exact hFi.mul_bdd (g := fun ξ => charFun ν₁ ((2 * π) • ξ)) (c := ν₁.real Set.univ)
      ((stronglyMeasurable_charFun.comp_measurable (measurable_const_smul _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => norm_charFun_le ν₁ _)
  · exact hFi.mul_bdd (g := fun ξ => charFun ν₂ ((2 * π) • ξ)) (c := ν₂.real Set.univ)
      ((stronglyMeasurable_charFun.comp_measurable (measurable_const_smul _)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ξ => norm_charFun_le ν₂ _)
  have hb : ∀ ξ, ‖𝓕 g ξ * charFun ν₁ ((2 * π) • ξ) - 𝓕 g ξ * charFun ν₂ ((2 * π) • ξ)‖ ≤
      ε * ‖𝓕 g ξ‖ + m * A.indicator (fun ξ => ‖𝓕 g ξ‖) ξ := by
    intro ξ
    rw [← mul_sub, norm_mul]
    by_cases hξ : ξ ∈ A
    · rw [Set.indicator_of_mem hξ]
      have h1 : ‖charFun ν₁ ((2 * π) • ξ) - charFun ν₂ ((2 * π) • ξ)‖ ≤ m :=
        (norm_sub_le _ _).trans (add_le_add (norm_charFun_le _ _) (norm_charFun_le _ _))
      have h2 := mul_le_mul_of_nonneg_left h1 (norm_nonneg (𝓕 g ξ))
      nlinarith [norm_nonneg (𝓕 g ξ)]
    · rw [Set.indicator_of_notMem hξ, mul_zero, add_zero, mul_comm ε]
      refine mul_le_mul_of_nonneg_left (hch _ ?_) (norm_nonneg _)
      exact not_lt.1 hξ
  have hi1 : Integrable fun ξ => ε * ‖𝓕 g ξ‖ := hFi.norm.const_mul ε
  have hi2 : Integrable fun ξ => m * A.indicator (fun ξ => ‖𝓕 g ξ‖) ξ :=
    (hFi.norm.indicator hAm).const_mul m
  refine (norm_integral_le_of_norm_le (hi1.add hi2) (Filter.Eventually.of_forall hb)).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul, integral_indicator hAm]

/-- The tail of an integrable weighted transform: `∫_{|2πξ| > T} |F| ≤ (2π/T)^N ∫ |ξ|^N |F|`. -/
lemma setIntegral_tail_le {F : V → ℂ} (N : ℕ) (hF : Integrable fun ξ => ‖ξ‖ ^ N * ‖F ξ‖) (hFm : Integrable F)
    {T : ℝ} (hT : 0 < T) :
    ∫ ξ in {ξ : V | T < ‖(2 * π) • ξ‖}, ‖F ξ‖ ≤ (2 * π / T) ^ N * ∫ ξ, ‖ξ‖ ^ N * ‖F ξ‖ := by
  have hAm : MeasurableSet {ξ : V | T < ‖(2 * π) • ξ‖} := measurableSet_lt measurable_const (by fun_prop)
  rw [← integral_const_mul]
  have h0 : ∀ ξ, 0 ≤ (2 * π / T) ^ N * (‖ξ‖ ^ N * ‖F ξ‖) := fun ξ => by positivity
  refine (setIntegral_mono_on hFm.norm.integrableOn (hF.const_mul _).integrableOn hAm fun ξ hξ => ?_).trans
    (setIntegral_le_integral (hF.const_mul _) (Filter.Eventually.of_forall h0))
  have hξ' : T < 2 * π * ‖ξ‖ := by
    have := hξ
    simp only [Set.mem_ofPred_eq, norm_smul, Real.norm_eq_abs, abs_of_pos two_pi_pos] at this
    exact this
  have h1 : 1 ≤ 2 * π / T * ‖ξ‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]
    linarith
  have h2 : 1 ≤ (2 * π / T) ^ N * ‖ξ‖ ^ N := by
    rw [← mul_pow]
    exact one_le_pow₀ h1
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (norm_nonneg _) h2

/-- The characteristic function of the image under `x ↦ R(x - u)`. -/
lemma norm_charFun_map_sub (ν₁ ν₂ : Measure V) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] (R : ℝ) (u t : V) :
    ‖charFun (ν₁.map fun x => R • (x - u)) t - charFun (ν₂.map fun x => R • (x - u)) t‖ =
      ‖charFun ν₁ (R • t) - charFun ν₂ (R • t)‖ := by
  have hL : Measurable fun x : V => R • (x - u) := by fun_prop
  have key : ∀ ν : Measure V, [IsFiniteMeasure ν] → charFun (ν.map fun x => R • (x - u)) t =
      Complex.exp (((-(R * ⟪u, t⟫) : ℝ) : ℂ) * Complex.I) * charFun ν (R • t) := by
    intro ν _
    rw [charFun_apply, charFun_apply, integral_map hL.aemeasurable (by fun_prop), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    simp only [inner_smul_left, inner_sub_left, real_inner_smul_right, RCLike.conj_to_real]
    push_cast
    ring
  rw [key ν₁, key ν₂, ← mul_sub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- **The comparison for translated and dilated tests** `x ↦ g(R(x - u))`, `R > 0`. -/
lemma norm_integral_comp_sub_le (ν₁ ν₂ : Measure V) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {g : V → ℂ}
    (hg : Continuous g) (hgi : Integrable g) (hFi : Integrable (𝓕 g)) {R ε T : ℝ} (hR : 0 < R) (hε : 0 ≤ ε)
    (hch : ∀ t : V, ‖t‖ ≤ T → ‖charFun ν₁ t - charFun ν₂ t‖ ≤ ε) (u : V) :
    ‖∫ x, g (R • (x - u)) ∂ν₁ - ∫ x, g (R • (x - u)) ∂ν₂‖ ≤
      ε * (∫ ξ, ‖𝓕 g ξ‖) + (ν₁.real Set.univ + ν₂.real Set.univ) *
        ∫ ξ in {ξ : V | T / R < ‖(2 * π) • ξ‖}, ‖𝓕 g ξ‖ := by
  have hL : Measurable fun x : V => R • (x - u) := by fun_prop
  have e1 : ∀ ν : Measure V, ∫ x, g (R • (x - u)) ∂ν = ∫ y, g y ∂(ν.map fun x => R • (x - u)) := fun ν =>
    (integral_map hL.aemeasurable hg.aestronglyMeasurable).symm
  have hm : ∀ ν : Measure V, (ν.map fun x => R • (x - u)).real Set.univ = ν.real Set.univ := fun ν => by
    rw [measureReal_def, measureReal_def, Measure.map_apply hL MeasurableSet.univ, Set.preimage_univ]
  rw [e1, e1, ← hm ν₁, ← hm ν₂]
  refine norm_integral_sub_le _ _ hg hgi hFi hε fun t ht => ?_
  rw [norm_charFun_map_sub]
  refine hch _ ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  rwa [le_div_iff₀ hR, mul_comm] at ht

/-- A smooth compactly supported test has an integrable transform with integrable moments. -/
lemma fourier_integrable_of_contDiff {g : V → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (N : ℕ) :
    Integrable (𝓕 g) ∧ Integrable fun ξ => ‖ξ‖ ^ N * ‖𝓕 g ξ‖ := by
  set G : SchwartzMap V ℂ := hc.toSchwartzMap hg
  set F : SchwartzMap V ℂ := SchwartzMap.fourierTransformCLM ℂ G
  have hFG : (F : V → ℂ) = 𝓕 g := rfl
  rw [← hFG]
  exact ⟨F.integrable, F.integrable_pow_mul volume N⟩

end QD.Lib.FourierCompare
