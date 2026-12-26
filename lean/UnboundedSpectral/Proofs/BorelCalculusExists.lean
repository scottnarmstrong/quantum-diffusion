module

public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Proofs.BorelCalculusExists.Atom

/-!
# Proof of the existence of the Borel functional calculus

Let `U = (A - i)(A + i)⁻¹` be the Cayley transform of the self-adjoint `A` (a unitary) and `ν x` the spectral measures of
`U` on `σ(U) ⊆ 𝕋` (Riesz–Markov–Kakutani applied to `g ↦ ⟪x, g(U) x⟫`). The spectral measure of `x` on `ℝ` is the image
`μ x` of `ν x` under `w ↦ i(1 + w)/(1 - w)`, and `f(A)` is the operator `S` with `⟪x, S x⟫ = ∫ f(i(1 + w)/(1 - w)) dν x`
given by the bounded Borel calculus of `U`; then `⟪x, f(A) x⟫ = ∫ f dμ x`. The resolvent property: for `(A - z) φ = ψ`,
`(s - z)⁻¹` at `s = i(1 + w)/(1 - w)` is the continuous function `r(w) = (1 - w)/((i - z) + (i + z) w)` on the circle
away from `w = 1`, a `ν ψ`-null point (`specMeasure_cayley_one`), and `r(U) ψ = φ` since
`((i - z) + (i + z) U)(A φ + i φ) = 2 i ψ` and `(1 - U)(A φ + i φ) = 2 i φ`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped InnerProductSpace ComplexConjugate

namespace UnboundedSpectral.BorelCalculusExists

section Algebra

lemma conj_eq_inv_of_norm_eq_one {w : ℂ} (hw : ‖w‖ = 1) : conj w = w⁻¹ := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hw]
  simp

/-- On the unit circle minus `1`, `i(1 + w)/(1 - w)` is real. -/
lemma ofReal_re_cayleyInv {w : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) :
    (((Complex.I * (1 + w) / (1 - w)).re : ℝ) : ℂ) = Complex.I * (1 + w) / (1 - w) := by
  rw [← Complex.conj_eq_iff_re, map_div₀, map_mul, map_add, map_sub, map_one, Complex.conj_I,
    conj_eq_inv_of_norm_eq_one hw]
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  have h1' : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have h2 : 1 - w⁻¹ ≠ 0 := by
    rw [sub_ne_zero]; intro h; apply h1; rw [← inv_inv w, ← h, inv_one]
  field_simp
  ring

lemma denom_ne_zero {w z : ℂ} (hw : ‖w‖ = 1) (hz : z.im ≠ 0) : (Complex.I - z) + (Complex.I + z) * w ≠ 0 := by
  intro h
  have h2 : ‖Complex.I + z‖ = ‖z - Complex.I‖ := by
    rw [← mul_one ‖Complex.I + z‖, ← hw, ← norm_mul, show (Complex.I + z) * w = z - Complex.I by
      linear_combination h]
  have h3 : ‖Complex.I + z‖ ^ 2 = ‖z - Complex.I‖ ^ 2 := by rw [h2]
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply] at h3
  simp only [Complex.add_re, Complex.I_re, Complex.add_im, Complex.I_im, Complex.sub_re, Complex.sub_im] at h3
  apply hz
  nlinarith

/-- `(s - z)⁻¹` at `s = i(1 + w)/(1 - w)`. -/
lemma inv_cayleyInv_sub {w z : ℂ} (hw : ‖w‖ = 1) (h1 : w ≠ 1) (hz : z.im ≠ 0) :
    ((((Complex.I * (1 + w) / (1 - w)).re : ℝ) : ℂ) - z)⁻¹ =
      (1 - w) / ((Complex.I - z) + (Complex.I + z) * w) := by
  rw [ofReal_re_cayleyInv hw h1]
  have hd := denom_ne_zero hw hz
  have h1' : 1 - w ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have e : Complex.I * (1 + w) / (1 - w) - z = ((Complex.I - z) + (Complex.I + z) * w) / (1 - w) := by
    field_simp
    ring
  rw [e, inv_div]

/-- A vector identity: `c₁ (a + i b) + c₂ (a - i b) = (c₁ + c₂) a + ((c₁ - c₂) i) b`. -/
lemma smul_add_I_add_smul_sub_I {E : Type*} [AddCommGroup E] [Module ℂ E] (c₁ c₂ : ℂ) (a b : E) :
    c₁ • (a + Complex.I • b) + c₂ • (a - Complex.I • b) = (c₁ + c₂) • a + ((c₁ - c₂) * Complex.I) • b := by
  rw [smul_add, smul_sub, smul_smul, smul_smul, add_smul, sub_mul, sub_smul]
  abel

end Algebra

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  (hA : IsSelfAdjoint A)

/-- The inverse Cayley map `w ↦ i(1 + w)/(1 - w)`, read as a real number. -/
noncomputable def circleToReal (w : ℂ) : ℝ := (Complex.I * (1 + w) / (1 - w)).re

lemma measurable_circleToReal : Measurable circleToReal := by
  unfold circleToReal
  fun_prop

/-- The spectral measure of `x` on `ℝ`: the image of the spectral measure of the Cayley transform. -/
noncomputable def specMeasureReal (x : E) : Measure ℝ :=
  (specMeasure (isStarNormal_cayley hA) x).map (fun w : _root_.spectrum ℂ (cayley hA) => circleToReal (w : ℂ))

instance instIsFiniteMeasureSpecMeasureReal (x : E) : IsFiniteMeasure (specMeasureReal hA x) := by
  unfold specMeasureReal
  infer_instance

open Classical in
/-- The Borel functional calculus: `f(A)` is the operator `S` with `⟪x, S x⟫ = ∫ f(i(1 + w)/(1 - w)) dν x`. -/
noncomputable def borelCalc (f : ℝ → ℂ) : E →L[ℂ] E :=
  if h : ∃ S : E →L[ℂ] E, ∀ x, ⟪x, S x⟫_ℂ =
      ∫ w, f (circleToReal (w : ℂ)) ∂(specMeasure (isStarNormal_cayley hA) x) then h.choose else 0

lemma measurable_circleToReal_val :
    Measurable (fun w : _root_.spectrum ℂ (cayley hA) => circleToReal (w : ℂ)) :=
  measurable_circleToReal.comp measurable_subtype_coe

lemma inner_borelCalc (f : ℝ → ℂ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (x : E) :
    ⟪x, borelCalc hA f x⟫_ℂ = ∫ s, f s ∂(specMeasureReal hA x) := by
  obtain ⟨C, hC⟩ := hb
  have h := exists_op_integral_specMeasure (isStarNormal_cayley hA) (fun w => f (circleToReal (w : ℂ)))
    (hf.comp (measurable_circleToReal_val hA)) ⟨C, fun w => hC _⟩
  rw [borelCalc, dite_eq_left_of_eq_true (eq_true h), h.choose_spec x, specMeasureReal,
    integral_map (measurable_circleToReal_val hA).aemeasurable hf.aestronglyMeasurable]

/-- The resolvent property of `μ x`. -/
lemma integral_inv_sub (x : E) (z : ℂ) (hz : z.im ≠ 0) (φ : A.domain) (hφ : A φ - z • (φ : E) = x) :
    ∫ s, ((s : ℂ) - z)⁻¹ ∂(specMeasureReal hA x) = ⟪x, (φ : E)⟫_ℂ := by
  set U := cayley hA with hUdef
  set hU := isStarNormal_cayley hA
  have hcirc : ∀ w : _root_.spectrum ℂ U, ‖(w : ℂ)‖ = 1 := fun w => by
    have := spectrum.subset_circle_of_unitary (cayley_mem_unitary hA) w.prop
    simpa using this
  have hd : ∀ w : _root_.spectrum ℂ U, (Complex.I - z) + (Complex.I + z) * (w : ℂ) ≠ 0 := fun w =>
    denom_ne_zero (hcirc w) hz
  let r : C(_root_.spectrum ℂ U, ℂ) :=
    ⟨fun w => (1 - (w : ℂ)) / ((Complex.I - z) + (Complex.I + z) * (w : ℂ)),
      Continuous.div (by fun_prop) (by fun_prop) hd⟩
  have hmeas : Measurable (fun s : ℝ => ((s : ℂ) - z)⁻¹) := by fun_prop
  rw [specMeasureReal, integral_map (measurable_circleToReal_val hA).aemeasurable hmeas.aestronglyMeasurable]
  have hne : ∀ᵐ w : _root_.spectrum ℂ U ∂(specMeasure hU x), (w : ℂ) ≠ 1 := by
    rw [ae_iff]
    simpa using specMeasure_cayley_one hA x
  have hae : (fun w : _root_.spectrum ℂ U => ((circleToReal (w : ℂ) : ℂ) - z)⁻¹) =ᵐ[specMeasure hU x] r := by
    filter_upwards [hne] with w hw
    exact inv_cayleyInv_sub (hcirc w) hw hz
  rw [integral_congr_ae hae, integral_specMeasure hU x r]
  congr 1
  -- `r(U) x = φ`
  let idX : C(_root_.spectrum ℂ U, ℂ) := (ContinuousMap.id ℂ).restrict (_root_.spectrum ℂ U)
  let D : C(_root_.spectrum ℂ U, ℂ) := (Complex.I - z) • 1 + (Complex.I + z) • idX
  have hrD : r * D = 1 - idX := by
    ext w
    change (1 - (w : ℂ)) / ((Complex.I - z) + (Complex.I + z) * (w : ℂ)) *
      ((Complex.I - z) * 1 + (Complex.I + z) * (w : ℂ)) = 1 - (w : ℂ)
    rw [mul_one, div_mul_cancel₀ _ (hd w)]
  have hid : cfcHom hU idX = U := cfcHom_id hU
  have hUv : U (A φ + Complex.I • (φ : E)) = A φ - Complex.I • (φ : E) := cayley_apply hA φ
  have hDop : cfcHom hU D = (Complex.I - z) • (1 : E →L[ℂ] E) + (Complex.I + z) • U := by
    simp only [D, map_add, map_smul, map_one, hid]
  have hDv : cfcHom hU D (A φ + Complex.I • (φ : E)) = (2 * Complex.I) • x := by
    rw [hDop, add_apply, smul_apply, smul_apply, one_apply_eq_self, hUv, smul_add_I_add_smul_sub_I, ← hφ,
      smul_sub, smul_smul, show ∀ (a b : E) (α β : ℂ), α • a - β • b = α • a + (-β) • b from
        fun a b α β => by rw [neg_smul, sub_eq_add_neg]]
    congr 2 <;> ring
  have hKv : cfcHom hU (1 - idX) (A φ + Complex.I • (φ : E)) = (2 * Complex.I) • (φ : E) := by
    rw [map_sub, map_one, hid]
    exact one_sub_cayley_apply hA φ
  have h2 : (2 * Complex.I) • cfcHom hU r x = (2 * Complex.I) • (φ : E) := by
    rw [← map_smul, ← hDv, ← mul_apply_eq_comp, ← map_mul, hrD, hKv]
  exact smul_right_injective E (by simp : (2 * Complex.I) ≠ 0) h2

end UnboundedSpectral.BorelCalculusExists

/-- **The Borel functional calculus of a self-adjoint operator exists.** -/
theorem UnboundedSpectral.BorelCalculusExists.proof : UnboundedSpectral.BorelCalculusExists.Stmt := by
  intro E _ _ _ A hA
  refine ⟨UnboundedSpectral.BorelCalculusExists.borelCalc hA, hA, fun ψ =>
    ⟨UnboundedSpectral.BorelCalculusExists.specMeasureReal hA ψ, ⟨inferInstance, fun z hz φ hφ => ?_⟩,
      fun f hf hb => UnboundedSpectral.BorelCalculusExists.inner_borelCalc hA f hf hb ψ⟩⟩
  exact UnboundedSpectral.BorelCalculusExists.integral_inv_sub hA ψ z hz φ hφ
