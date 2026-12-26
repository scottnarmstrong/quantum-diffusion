module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Lemma 10.9: derivatives of a transition of the ratio `c(t) F(Z)`

The ratio `Y/(C_mom f)` is `R(t, Z) = c(t) F(Z)` with `c = M^{-1/8}/(C_mom f_{h(t)})` and `F = ‖·‖²₁₆`. Itô's formula is applied to
`ψ ∘ R` for a smooth transition `ψ`, which vanishes near `Z = 0`. Its first derivative in a direction `(a, v)` and its second
derivative in a direction `(0, v)` of the noise are computed here at points where `c` and `F` are twice differentiable.
-/

public section

open ContinuousLinearMap

namespace QD.M6Moment

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The ratio `R(t, Z) = c(t) F(Z)`. -/
@[expose] def ratio (c : ℝ → ℝ) (F : V → ℝ) (p : ℝ × V) : ℝ := c p.1 * F p.2

/-- The derivative of the ratio. -/
@[expose] noncomputable def ratioDeriv (c : ℝ → ℝ) (F : V → ℝ) (p : ℝ × V) : ℝ × V →L[ℝ] ℝ :=
  (deriv c p.1 * F p.2) • fst ℝ ℝ V + c p.1 • (fderiv ℝ F p.2).comp (snd ℝ ℝ V)

lemma ratioDeriv_apply (c : ℝ → ℝ) (F : V → ℝ) (p : ℝ × V) (w : ℝ × V) :
    ratioDeriv c F p w = deriv c p.1 * w.1 * F p.2 + c p.1 * fderiv ℝ F p.2 w.2 := by
  simp only [ratioDeriv, add_apply, smul_apply, comp_apply, smul_eq_mul, coe_fst', coe_snd']
  ring

lemma hasFDerivAt_ratio {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V} (hc : DifferentiableAt ℝ c p.1)
    (hF : DifferentiableAt ℝ F p.2) : HasFDerivAt (ratio c F) (ratioDeriv c F p) p := by
  have h1 : HasFDerivAt (fun q : ℝ × V => c q.1) ((deriv c p.1) • fst ℝ ℝ V) p := by
    exact hc.hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have h2 : HasFDerivAt (fun q : ℝ × V => F q.2) ((fderiv ℝ F p.2).comp (snd ℝ ℝ V)) p :=
    hF.hasFDerivAt.comp p hasFDerivAt_snd
  have e : ratio c F = fun q : ℝ × V => c q.1 * F q.2 := rfl
  rw [e]
  convert h1.mul h2 using 1
  ext w <;> simp only [ratioDeriv, add_apply, smul_apply, comp_apply, smul_eq_mul, coe_fst', coe_snd'] <;> ring

/-- Near a point where `c` and `F` are twice differentiable, both are differentiable. -/
lemma eventually_differentiable {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V} (hc : ContDiffAt ℝ 2 c p.1)
    (hF : ContDiffAt ℝ 2 F p.2) :
    ∀ᶠ q in nhds p, DifferentiableAt ℝ c q.1 ∧ DifferentiableAt ℝ F q.2 ∧ ContDiffAt ℝ 2 F q.2 := by
  have hc' : ∀ᶠ q in nhds p, ContDiffAt ℝ 2 c q.1 :=
    continuous_fst.continuousAt.eventually (hc.eventually (by simp))
  have hF' : ∀ᶠ q in nhds p, ContDiffAt ℝ 2 F q.2 :=
    continuous_snd.continuousAt.eventually (hF.eventually (by simp))
  filter_upwards [hc', hF'] with q h1 h2
  exact ⟨h1.differentiableAt (by norm_num), h2.differentiableAt (by norm_num), h2⟩

/-- **First derivative** of `ψ ∘ R`. -/
theorem fderiv_comp_ratio {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V}
    (hc : DifferentiableAt ℝ c p.1) (hF : DifferentiableAt ℝ F p.2) (w : ℝ × V) :
    fderiv ℝ (ψ ∘ ratio c F) p w =
      deriv ψ (ratio c F p) * (deriv c p.1 * w.1 * F p.2 + c p.1 * fderiv ℝ F p.2 w.2) := by
  have h := (hψ (ratio c F p)).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_ratio hc hF)
  rw [h.fderiv, smul_apply, ratioDeriv_apply, smul_eq_mul]

/-- **Second derivative** of `ψ ∘ R` in a direction `(0, v)`. -/
theorem fderiv_fderiv_comp_ratio {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ1 : Differentiable ℝ ψ)
    (hψ2 : Differentiable ℝ (deriv ψ)) {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V} (hc : ContDiffAt ℝ 2 c p.1)
    (hF : ContDiffAt ℝ 2 F p.2) (v : V) :
    fderiv ℝ (fderiv ℝ (ψ ∘ ratio c F)) p ((0 : ℝ), v) ((0 : ℝ), v) =
      deriv (deriv ψ) (ratio c F p) * (c p.1 * fderiv ℝ F p.2 v) ^ 2 +
        deriv ψ (ratio c F p) * (c p.1 * fderiv ℝ (fderiv ℝ F) p.2 v v) := by
  set w : ℝ × V := ((0 : ℝ), v)
  set φ : ℝ × V → ℝ := ψ ∘ ratio c F
  -- `φ` is twice differentiable at `p`, so its derivative is differentiable there
  have hR2 : ContDiffAt ℝ 2 (ratio c F) p :=
    (hc.comp p contDiffAt_fst).mul (hF.comp p contDiffAt_snd)
  have hφ2 : ContDiffAt ℝ 2 φ p := hψ.contDiffAt.comp p hR2
  have hg : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  -- near `p` the derivative in the direction `w` is `ψ'(R) c DF v`
  have hev : (fun q => fderiv ℝ φ q w) =ᶠ[nhds p] fun q => deriv ψ (ratio c F q) * (c q.1 * fderiv ℝ F q.2 v) := by
    filter_upwards [eventually_differentiable hc hF] with q hq
    rw [fderiv_comp_ratio hψ1 hq.1 hq.2.1 w]
    simp [w]
  -- the derivative of the right side
  have hFd : DifferentiableAt ℝ (fderiv ℝ F) p.2 :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hA : HasFDerivAt (fun q : ℝ × V => deriv ψ (ratio c F q))
      (deriv (deriv ψ) (ratio c F p) • ratioDeriv c F p) p :=
    (hψ2 (ratio c F p)).hasDerivAt.comp_hasFDerivAt p
      (hasFDerivAt_ratio (hc.differentiableAt (by norm_num)) (hF.differentiableAt (by norm_num)))
  have hB1 : HasFDerivAt (fun q : ℝ × V => c q.1) ((deriv c p.1) • fst ℝ ℝ V) p := by
    exact (hc.differentiableAt (by norm_num)).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (p := p))
  have hB2 : HasFDerivAt (fun q : ℝ × V => fderiv ℝ F q.2 v)
      (((fderiv ℝ (fderiv ℝ F) p.2).flip v).comp (snd ℝ ℝ V)) p := by
    have h := (hFd.hasFDerivAt.comp p (hasFDerivAt_snd (p := p))).clm_apply (hasFDerivAt_const v p)
    refine h.congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
    simp
  have hK := hA.mul (hB1.mul hB2)
  have hk : HasFDerivAt (fun q => fderiv ℝ φ q w) _ p := hK.congr_of_eventuallyEq hev
  -- the derivative of `q ↦ g q w` is `(fderiv g p) · w`
  have hg' : HasFDerivAt (fun q => fderiv ℝ φ q w) ((fderiv ℝ (fderiv ℝ φ) p).flip w) p := by
    have h := hg.hasFDerivAt.clm_apply (hasFDerivAt_const w p)
    convert h using 1
    ext q <;> simp
  have huniq := hg'.unique hk
  have e : fderiv ℝ (fderiv ℝ φ) p w w = ((fderiv ℝ (fderiv ℝ φ) p).flip w) w := rfl
  rw [e, huniq]
  simp only [add_apply, smul_apply, comp_apply, coe_fst', coe_snd', flip_apply, smul_eq_mul, ratioDeriv_apply,
    Pi.mul_apply, w]
  ring

end QD.M6Moment
