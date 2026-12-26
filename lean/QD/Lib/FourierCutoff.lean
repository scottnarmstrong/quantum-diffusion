module

public import QD.Statements.M7.M7aFourierCutoffClaim
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# Library: displacement times a smooth cutoff (the smooth multiplier bound)

A smooth compactly supported function on `ℝ³` is the Fourier integral of an integrable function, so the Schur multiplier
`χ(d/r) ∏ᵢ (dᵢ/ℓ)^{kᵢ}` of a smooth cube cutoff `χ` has operator norm at most `C (r/ℓ)^{|k|}` (the smooth multiplier bound cited from
Lemma 6.4 at the proof of Lemma 7.13 and the proof of Proposition 11.5).
-/

public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator FourierTransform ContDiff RealInnerProductSpace

namespace QD.Lib.FourierCutoff

/-- A smooth compactly supported function on `ℝ³` is a Fourier integral of an integrable function. -/
lemma exists_fourier_rep (f : (Fin 3 → ℝ) → ℂ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∃ h : EuclideanSpace ℝ (Fin 3) → ℂ, Integrable h ∧ Continuous h ∧
      ∀ v : EuclideanSpace ℝ (Fin 3), f v.ofLp = ∫ ξ, (Real.fourierChar ⟪ξ, v⟫ : ℂ) * h ξ := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)
  have hgc : HasCompactSupport (f ∘ e) := hc.comp_homeomorph e.toHomeomorph
  have hg : ContDiff ℝ ∞ (f ∘ e) := hf.comp e.contDiff
  let g : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := hgc.toSchwartzMap hg
  let G : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ := 𝓕 g
  refine ⟨⇑G, G.integrable, G.continuous, fun v => ?_⟩
  have h1 : FourierTransformInv.fourierInv G = g := FourierTransform.fourierInv_fourier_eq g
  have h2 := congrArg (fun u : SchwartzMap (EuclideanSpace ℝ (Fin 3)) ℂ => u v) h1
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq] at h2
  exact h2.symm

/-- The smooth multiplier bound: the statement of the claim `M7aFourierCutoffClaim`. -/
theorem proof : QD.M7aFourierCutoffClaim.Stmt := by
  intro χ hχ k
  obtain ⟨hsm, -, h0⟩ := hχ
  set f : (Fin 3 → ℝ) → ℝ := fun v => χ v * ∏ i, v i ^ k i with hfdef
  have hf : ContDiff ℝ ∞ f :=
    hsm.mul (contDiff_prod fun i _ => (contDiff_apply ℝ ℝ i).pow _)
  have hfc : HasCompactSupport f := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) 2) fun v hv => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hv
    simp [hfdef, h0 v hv]
  obtain ⟨B, hB⟩ := hfc.exists_bound_of_continuous hf.continuous
  obtain ⟨h, hint, hcont, hrep⟩ := exists_fourier_rep (fun v => (f v : ℂ))
    (Complex.ofRealCLM.contDiff.comp hf) (hfc.comp_left Complex.ofReal_zero)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hI0 : 0 ≤ ∫ ξ, ‖h ξ‖ := integral_nonneg fun _ => norm_nonneg _
  refine ⟨B + (∫ ξ, ‖h ξ‖) + 1, by linarith, ?_⟩
  intro r ℓ hr hℓ m
  have hrl : 0 ≤ (r / ℓ) ^ multiIndexAbs k := by positivity
  have hm : ∀ d : Fin 3 → ℤ, m d = (r / ℓ) ^ multiIndexAbs k * f (fun i => (d i : ℝ) / r) := by
    intro d
    have hp : ∏ i, ((d i : ℝ) / ℓ) ^ k i = (r / ℓ) ^ multiIndexAbs k * ∏ i, ((d i : ℝ) / r) ^ k i := by
      rw [multiIndexAbs, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← mul_pow]
      congr 1
      field_simp
    simp only [m, hfdef, hp]
    ring
  constructor
  · intro d
    rw [hm, abs_mul, abs_of_nonneg hrl, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hrl
    have := hB (fun i => (d i : ℝ) / r)
    rw [Real.norm_eq_abs] at this
    linarith
  · intro m₁ n₁ _ _ _ _ π₁ π₂ Z
    let pt : (Fin 3 → ℤ) → EuclideanSpace ℝ (Fin 3) := fun d => WithLp.toLp 2 fun i => (d i : ℝ) / r
    let u : EuclideanSpace ℝ (Fin 3) → m₁ → ℂ := fun ξ p => (Real.fourierChar ⟪ξ, pt (π₁ p)⟫ : ℂ)
    let w : EuclideanSpace ℝ (Fin 3) → n₁ → ℂ := fun ξ q => (Real.fourierChar (-⟪ξ, pt (π₂ q)⟫) : ℂ)
    let F : EuclideanSpace ℝ (Fin 3) → Matrix m₁ n₁ ℂ :=
      fun ξ => h ξ • (Matrix.diagonal (u ξ) * Z * Matrix.diagonal (w ξ))
    have hu : ∀ ξ, ‖u ξ‖ ≤ 1 := fun ξ =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun p => (Circle.norm_coe _).le
    have hw : ∀ ξ, ‖w ξ‖ ≤ 1 := fun ξ =>
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun q => (Circle.norm_coe _).le
    have hchar : Continuous fun x : ℝ => (Real.fourierChar x : ℂ) :=
      continuous_subtype_val.comp Real.continuous_fourierChar
    have hFc : Continuous F := by
      have hu' : Continuous u := continuous_pi fun p => hchar.comp (by fun_prop)
      have hw' : Continuous w := continuous_pi fun q => hchar.comp (by fun_prop)
      exact hcont.smul ((hu'.matrix_diagonal.matrix_mul continuous_const).matrix_mul hw'.matrix_diagonal)
    have hFn : ∀ ξ, ‖F ξ‖ ≤ ‖h ξ‖ * ‖Z‖ := fun ξ => by
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_diagonal]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hw ξ)).trans ?_
      refine (Matrix.l2_opNorm_mul _ _).trans ?_
      rw [Matrix.l2_opNorm_diagonal]
      exact mul_le_of_le_one_left (norm_nonneg _) (hu ξ)
    have hFi : Integrable F :=
      (hint.norm.mul_const ‖Z‖).mono' hFc.aestronglyMeasurable (Filter.Eventually.of_forall hFn)
    have hentry : ∀ p q, (∫ ξ, F ξ) p q = (f (fun i => ((π₁ p - π₂ q) i : ℝ) / r) : ℂ) * Z p q := by
      intro p q
      let L : Matrix m₁ n₁ ℂ →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ p q)
      have h1 : (∫ ξ, F ξ) p q = ∫ ξ, F ξ p q := (L.integral_comp_comm hFi).symm
      have hv : (fun i => ((π₁ p - π₂ q) i : ℝ) / r) = (pt (π₁ p) - pt (π₂ q)).ofLp := by
        funext i
        simp [pt, sub_div]
      rw [h1, hv, hrep, ← integral_mul_const]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      have hc : (Real.fourierChar ⟪ξ, pt (π₁ p) - pt (π₂ q)⟫ : ℂ) = u ξ p * w ξ q := by
        simp only [u, w]
        rw [inner_sub_right, sub_eq_add_neg, AddChar.map_add_eq_mul, Circle.coe_mul]
      simp only [F, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, smul_eq_mul, hc]
      ring
    have heq : (Matrix.of fun p q => (m (π₁ p - π₂ q) : ℂ) * Z p q) =
        (((r / ℓ) ^ multiIndexAbs k : ℝ) : ℂ) • ∫ ξ, F ξ := by
      ext p q
      rw [Matrix.of_apply, Matrix.smul_apply, hentry, hm, smul_eq_mul, Complex.ofReal_mul, mul_assoc]
    rw [heq, norm_smul, Complex.norm_real, Real.norm_of_nonneg hrl]
    have hbound : ‖∫ ξ, F ξ‖ ≤ (∫ ξ, ‖h ξ‖) * ‖Z‖ := by
      rw [← integral_mul_const]
      exact norm_integral_le_of_norm_le (hint.norm.mul_const _) (Filter.Eventually.of_forall hFn)
    refine (mul_le_mul_of_nonneg_left hbound hrl).trans ?_
    rw [mul_comm (B + _ + 1), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) hrl
    linarith

end QD.Lib.FourierCutoff
