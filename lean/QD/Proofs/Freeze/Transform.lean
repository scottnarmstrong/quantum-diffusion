module

public import QD.Proofs.Freeze.Norms
public import QD.Proofs.Freeze.Fourier
public import QD.Lib.PhaseNorm

/-!
# Proposition 20.2: `U_λ` as an inverse transform, and its transform

"integration of `U^j_λ` against `e^{iωλ/δ'}` gives `δ' f̂(ω) e^{-ir²(t - ω/(r²δ'))H} F_j(H)ψ_j`."
With `g(ω) = f̂(ω) e^{-i(r²t - ω/δ')H} F(H)ψ`:
* `U_λ = (2π)⁻¹ ∫ e^{-iωλ/δ'} g(ω) dω` (Fourier inversion of `f`, through the spectral Fubini identity);
* `∫ e^{iωλ/δ'} U_λ dλ = δ' g(ω)` (the transform of the window, through the spectral Fubini identity);
* `λ ↦ U_λ` is continuous and vanishes outside `E + δ supp χ + [-δ', δ']`, hence is integrable.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ContDiff ComplexConjugate

namespace QD.Freeze

open QD.Lib.FourierProfile

variable {M : ℕ} {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {f χ : ℝ → ℝ} {E δ δ' : ℝ}

lemma norm_cexp_I_mul (x : ℝ) : ‖cexp (I * x)‖ = 1 := by
  rw [mul_comm]
  exact Complex.norm_exp_ofReal_mul_I x

lemma inner_integral_left {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    {F : ℝ → X} (hF : Integrable F) (z : X) : ⟪∫ x, F x, z⟫_ℂ = ∫ x, ⟪F x, z⟫_ℂ := by
  rw [← inner_conj_symm, ← integral_inner hF, ← integral_conj]
  simp only [inner_conj_symm]

/-- The vector `g(ω) = f̂(ω) e^{-i(a - ω/δ')H} φ`. -/
noncomputable def gvec (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (f : ℝ → ℝ) (δ' a : ℝ) (φ : Hil M) (w : ℝ) : Hil M :=
  fhat f w • evol Φ (a - w / δ') φ

section Transform

variable (hA : BorelCalculusAlgebra.Stmt) (hM : BorelCalculusMeasures.Stmt) (hU : UnitaryGroup.Stmt)
  (hΦ : IsBorelCalculus A Φ) (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ Set.Ioo (-1) 1) (hδ' : 0 < δ')
  (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)

include hA hΦ hf hfs hδ' in
lemma continuous_calc_window : Continuous fun l => Φ (filterFn f l δ') := by
  have hfc := hasCompactSupport_of_tsupport hfs
  refine (LipschitzWith.of_dist_le' (K := (⨆ θ, |deriv f θ|) / δ') fun l l' => ?_).continuous
  rw [dist_eq_norm, ← calc_sub hA hΦ (measurable_filterFn hf.continuous l δ') (bdd_filterFn hf.continuous hfc l δ')
    (measurable_filterFn hf.continuous l' δ') (bdd_filterFn hf.continuous hfc l' δ')]
  refine norm_calc_le hA hΦ ((measurable_filterFn hf.continuous l δ').sub (measurable_filterFn hf.continuous l' δ'))
    fun u => ?_
  simp only [Pi.sub_apply, filterFn, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
  refine (abs_sub_le_profile hf hfc _ _).trans (le_of_eq ?_)
  rw [div_sub_div_same, sub_sub_sub_cancel_left, abs_div, abs_of_pos hδ', abs_sub_comm]
  ring

include hA hΦ hf hfs hδ' in
lemma continuous_freezeU (r t : ℝ) (ψ : Hil M) : Continuous (freezeU Φ χ f E δ δ' r t ψ) := by
  unfold freezeU
  exact (evol Φ (r ^ 2 * t)).continuous.comp
    ((continuous_calc_window hA hΦ hf hfs hδ').clm_apply continuous_const)

include hA hM hU hΦ hf hfs hδ' hχ hχc in
lemma freezeU_eq_zero (hδ : 0 < δ) (r t : ℝ) (ψ : Hil M) {l : ℝ} (hl : l ∉ enlargedSupport χ E δ δ') :
    freezeU Φ χ f E δ δ' r t ψ l = 0 := by
  obtain ⟨μ, hμ⟩ := exists_spectral hΦ ψ
  have h := norm_freezeU_sq (E := E) (δ := δ) (δ' := δ') hA hM hU hΦ hf.continuous (hasCompactSupport_of_tsupport hfs) hχ.continuous hχc hμ r t l
  have h0 : (fun u => f ((u - l) / δ') ^ 2 * χ ((u - E) / δ) ^ 2) = fun _ => 0 := by
    ext u
    by_cases hfz : f ((u - l) / δ') = 0
    · simp [hfz]
    by_cases hχz : χ ((u - E) / δ) = 0
    · simp [hχz]
    exfalso
    have hus := abs_sub_lt_of_window hfs hδ' hfz
    refine hl ⟨(u - E) / δ, subset_tsupport χ hχz, l - u, ?_, ?_⟩
    · rw [abs_sub_comm]
      exact hus.le
    · field_simp
      ring
  rw [h0, integral_zero, sq_eq_zero_iff, norm_eq_zero] at h
  exact h

lemma bdd_evolFn (s : ℝ) : ∃ C : ℝ, ∀ u : ℝ, ‖cexp (-(I * (s : ℂ) * (u : ℂ)))‖ ≤ C :=
  ⟨1, fun u => (QD.Lib.PhaseNorm.norm_phase s u).le⟩

include hU hΦ in
lemma inner_evol_sub (a b : ℝ) (y φ : Hil M) :
    ⟪y, evol Φ (a - b) φ⟫_ℂ =
      ⟪ContinuousLinearMap.adjoint (evol Φ a) y, Φ (fun u : ℝ => cexp (-(I * ((-b : ℝ) : ℂ) * (u : ℂ)))) φ⟫_ℂ := by
  rw [ContinuousLinearMap.adjoint_inner_left, sub_eq_add_neg, evol_add hU hΦ]
  rfl

include hU hΦ hf hfs in
lemma continuous_gvec (a : ℝ) (φ : Hil M) : Continuous (gvec Φ f δ' a φ) :=
  (continuous_fhat hf (hasCompactSupport_of_tsupport hfs)).smul ((continuous_evol hU hΦ φ).comp (by fun_prop))

include hU hΦ in
lemma norm_gvec (a : ℝ) (φ : Hil M) (w : ℝ) : ‖gvec Φ f δ' a φ w‖ = ‖fhat f w‖ * ‖φ‖ := by
  rw [gvec, norm_smul, norm_evol_apply hU hΦ]

include hU hΦ hf hfs in
lemma integrable_gvec (a : ℝ) (φ : Hil M) : Integrable (gvec Φ f δ' a φ) :=
  ((integrable_fhat hf (hasCompactSupport_of_tsupport hfs)).norm.mul_const ‖φ‖).mono'
    (continuous_gvec hU hΦ hf hfs a φ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun w => (norm_gvec hU hΦ a φ w).le)

include hU hΦ hf hfs in
lemma integrable_phase_smul_gvec (a l : ℝ) (φ : Hil M) :
    Integrable fun w : ℝ => cexp (-(I * w * l / δ')) • gvec Φ f δ' a φ w := by
  refine (integrable_gvec (δ' := δ') hU hΦ hf hfs a φ).norm.mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((by fun_prop : Continuous fun w : ℝ => cexp (-(I * w * l / δ'))).smul
      (continuous_gvec (δ' := δ') hU hΦ hf hfs a φ)).aestronglyMeasurable
  · rw [norm_smul, show -(I * (w : ℂ) * l / δ') = I * ((-(w * l / δ') : ℝ) : ℂ) by push_cast; ring,
      norm_cexp_I_mul, one_mul]

include hA hM hU hΦ hf hfs in
/-- **`U_λ` as an inverse transform**: `U_λ = (2π)⁻¹ ∫ e^{-iωλ/δ'} g(ω) dω`. -/
lemma freezeU_eq_inv (r t : ℝ) (ψ : Hil M) (l : ℝ) :
    freezeU Φ χ f E δ δ' r t ψ l =
      ((2 * Real.pi : ℂ)⁻¹) • ∫ w : ℝ, cexp (-(I * w * l / δ')) • gvec Φ f δ' (r ^ 2 * t) (Φ (filterFn χ E δ) ψ) w := by
  set a := r ^ 2 * t
  set φ := Φ (filterFn χ E δ) ψ
  have hfc := hasCompactSupport_of_tsupport hfs
  have hfh := continuous_fhat hf hfc
  refine ext_inner_left ℂ fun y => ?_
  set y' := ContinuousLinearMap.adjoint (evol Φ a) y
  set c : ℂ := (2 * Real.pi : ℂ)⁻¹
  set k : ℝ → ℝ → ℂ := fun w u =>
    (c * cexp (-(I * w * l / δ')) * fhat f w) * cexp (-(I * ((-(w / δ') : ℝ) : ℂ) * (u : ℂ))) with hkd
  have hkc : Continuous (uncurry k) := by
    simp only [hkd, uncurry_def]
    fun_prop
  have hknorm : ∀ w u, ‖k w u‖ = (2 * Real.pi)⁻¹ * ‖fhat f w‖ := fun w u => by
    simp only [hkd, norm_mul, QD.Lib.PhaseNorm.norm_phase, mul_one, c]
    rw [show -(I * (w : ℂ) * l / δ') = I * ((-(w * l / δ') : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul,
      mul_one, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, mul_inv]
  have hsf := integral_inner_calc k hM hΦ hkc.measurable (C := (2 * Real.pi)⁻¹ * ∫ θ, ‖fC f θ‖)
    (C' := (2 * Real.pi)⁻¹ * ∫ w, ‖fhat f w‖)
    (fun w u => by
      rw [hknorm]
      exact mul_le_mul_of_nonneg_left (norm_fhat_le w) (by positivity))
    (fun u => ((integrable_fhat hf hfc).norm.const_mul _).mono'
      (by simp only [hkd]; fun_prop : Continuous fun w => k w u).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => (hknorm w u).le))
    (fun u => by
      simp only [hknorm]
      rw [integral_const_mul]) y' φ
  have hkint : (fun u => ∫ w, k w u) = filterFn f l δ' := by
    ext u
    have hk_eq : ∀ w, k w u = c * (cexp (I * w * ((u - l) / δ' : ℝ)) * fhat f w) := fun w => by
      simp only [hkd]
      rw [show cexp (I * (w : ℂ) * (((u - l) / δ' : ℝ) : ℂ)) =
          cexp (-(I * w * l / δ')) * cexp (-(I * ((-(w / δ') : ℝ) : ℂ) * (u : ℂ))) by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring]
      ring
    simp only [hk_eq]
    rw [integral_const_mul, integral_exp_mul_fhat hf hfc, filterFn]
    simp only [c]
    field_simp
  have hLHS : ⟪y, freezeU Φ χ f E δ δ' r t ψ l⟫_ℂ = ⟪y', Φ (filterFn f l δ') φ⟫_ℂ := by
    rw [ContinuousLinearMap.adjoint_inner_left]
    rfl
  rw [hLHS, ← hkint, ← hsf, inner_smul_right, ← integral_inner (integrable_phase_smul_gvec hU hΦ hf hfs a l φ),
    ← integral_const_mul]
  congr 1
  ext w
  have hkw : k w = (c * cexp (-(I * w * l / δ')) * fhat f w) •
      (fun u : ℝ => cexp (-(I * ((-(w / δ') : ℝ) : ℂ) * (u : ℂ)))) := rfl
  rw [hkw, calc_smul hA hΦ (by fun_prop) (bdd_evolFn _), smul_apply, inner_smul_right, gvec, inner_smul_right,
    inner_smul_right, inner_evol_sub hU hΦ]
  ring

include hA hM hU hΦ hf hfs hδ' hχ hχc in
/-- **The transform of `U`**: `∫ e^{iωλ/δ'} U_λ dλ = δ' g(ω)`. -/
lemma integral_phase_freezeU (hδ : 0 < δ) (r t : ℝ) (ψ : Hil M) (w : ℝ) :
    ∫ l : ℝ, cexp (I * w * l / δ') • freezeU Φ χ f E δ δ' r t ψ l =
      (δ' : ℂ) • gvec Φ f δ' (r ^ 2 * t) (Φ (filterFn χ E δ) ψ) w := by
  set a := r ^ 2 * t
  set φ := Φ (filterFn χ E δ) ψ
  have hfc := hasCompactSupport_of_tsupport hfs
  have hUi : Integrable (freezeU Φ χ f E δ δ' r t ψ) :=
    (continuous_freezeU hA hΦ hf hfs hδ' r t ψ).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_enlargedSupport hχc E δ δ')
        fun l hl => freezeU_eq_zero hA hM hU hΦ hf hfs hδ' hχ hχc hδ r t ψ hl)
  have hnorm : ∀ l : ℝ, ‖cexp (I * w * l / δ')‖ = 1 := fun l => by
    rw [show I * (w : ℂ) * l / δ' = I * ((w * l / δ' : ℝ) : ℂ) by push_cast; ring, norm_cexp_I_mul]
  have hint : Integrable fun l : ℝ => cexp (I * w * l / δ') • freezeU Φ χ f E δ δ' r t ψ l := by
    refine hUi.norm.mono' (((by fun_prop : Continuous fun l : ℝ => cexp (I * w * l / δ')).smul
      (continuous_freezeU hA hΦ hf hfs hδ' r t ψ)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun l => ?_)
    rw [norm_smul, hnorm, one_mul]
  refine ext_inner_left ℂ fun y => ?_
  set y' := ContinuousLinearMap.adjoint (evol Φ a) y
  set k : ℝ → ℝ → ℂ := fun l u => cexp (I * w * l / δ') * (f ((u - l) / δ') : ℂ) with hkd
  have hfcont := hf.continuous
  have hkc : Continuous (uncurry k) := by
    simp only [hkd, uncurry_def]
    fun_prop
  obtain ⟨Cf, hCf⟩ := hfc.exists_bound_of_continuous hfcont
  have hknorm : ∀ l u, ‖k l u‖ = ‖fC f ((u - l) / δ')‖ := fun l u => by
    simp only [hkd, norm_mul, hnorm, one_mul, fC]
  have hwin : ∀ u, Integrable fun l : ℝ => fC f ((u - l) / δ') := fun u =>
    ((integrable_fC hf hfc).comp_div hδ'.ne').comp_sub_left u
  have hwin1 : ∀ u, ∫ l, ‖fC f ((u - l) / δ')‖ = δ' * ∫ θ, ‖fC f θ‖ := fun u => by
    rw [integral_sub_left_eq_self (fun x => ‖fC f (x / δ')‖) volume u,
      Measure.integral_comp_div (fun x => ‖fC f x‖) δ', abs_of_pos hδ', smul_eq_mul]
  have hsf := integral_inner_calc k hM hΦ hkc.measurable (C := Cf) (C' := δ' * ∫ θ, ‖fC f θ‖)
    (fun l u => by
      rw [hknorm]
      simpa [fC] using hCf ((u - l) / δ'))
    (fun u => ((hwin u).bdd_mul (c := 1) (by fun_prop : Continuous fun l : ℝ => cexp (I * w * l / δ')).aestronglyMeasurable
      (Filter.Eventually.of_forall fun l => (hnorm l).le)))
    (fun u => by
      simp only [hknorm]
      rw [hwin1]) y' φ
  have hkint : (fun u => ∫ l, k l u) =
      ((δ' : ℂ) * fhat f w) • (fun u : ℝ => cexp (-(I * ((-(w / δ') : ℝ) : ℂ) * (u : ℂ)))) := by
    ext u
    simp only [hkd]
    rw [integral_window_exp hδ' w u, Pi.smul_apply, smul_eq_mul]
    rw [show cexp (-(I * ((-(w / δ') : ℝ) : ℂ) * (u : ℂ))) = cexp (I * w * u / δ') by
      congr 1
      push_cast
      ring]
    ring
  rw [← integral_inner hint]
  have hterm : ∀ l : ℝ, ⟪y, cexp (I * w * l / δ') • freezeU Φ χ f E δ δ' r t ψ l⟫_ℂ = ⟪y', Φ (k l) φ⟫_ℂ := fun l => by
    have hkl : k l = cexp (I * w * l / δ') • filterFn f l δ' := rfl
    rw [hkl, calc_smul hA hΦ (measurable_filterFn hfcont l δ') (bdd_filterFn hfcont hfc l δ'), smul_apply,
      inner_smul_right, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
    rfl
  simp only [hterm]
  rw [hsf, hkint, calc_smul hA hΦ (by fun_prop) (bdd_evolFn _), smul_apply, inner_smul_right, inner_smul_right, gvec,
    inner_smul_right, inner_evol_sub hU hΦ]
  ring

end Transform

end QD.Freeze
