module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Columns

/-!
# Lemma 13.10, Step 1: the function `b + C_f Q_f` of `(t, X)` and its derivatives

proof of Lemma 13.10. On the entries `Y : Λ → Λ → ℂ` of `X⁺` and the time `t`,
`phiV f c a (t, Y) = b(Y) + c (a - t) (‖Y f‖₂² + ‖Yᵀ f‖₂²)`, with `b(Y) = Re(fᵗ Y f)` (`massL`) and the symmetric real bilinear
form `sqForm f Y Z = Re⟨Y f, Z f⟩ + Re⟨Yᵀ f, Zᵀ f⟩`. With `a = 1 + η_j` this is `b + C_f Q_f` (`h_j⁻² = 1 - t + η_j`).

* `contDiff_phiV`, `fderiv_phiV`, `fderiv_fderiv_phiV`: the derivatives;
* `ito_drift_phiV`, `ito_noise_phiV`: the drift `driftV` and the noise of `φ(t, X_t)` in Itô's formula, for an Itô process `X`
  with drift `D` and noises `N ι`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Square

variable {Λ : Type*} [Fintype Λ]

/-- `b(Y) = Re(fᵗ Y f)` as a real linear map of the entries. -/
noncomputable def massL (f : Λ → ℂ) : (Λ → Λ → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (f ⬝ᵥ (Matrix.of Y *ᵥ f)).re
      map_add' := fun Y Z => by
        change (f ⬝ᵥ ((Matrix.of Y + Matrix.of Z) *ᵥ f)).re = _
        rw [Matrix.add_mulVec, dotProduct_add, Complex.add_re]
      map_smul' := fun r Y => by
        change (f ⬝ᵥ ((r • Matrix.of Y) *ᵥ f)).re = r • (f ⬝ᵥ (Matrix.of Y *ᵥ f)).re
        rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re] }

lemma massL_apply (f : Λ → ℂ) (Y : Λ → Λ → ℂ) : massL f Y = (f ⬝ᵥ (Matrix.of Y *ᵥ f)).re := by
  simp only [massL, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

/-- The real bilinear form `Re⟨Y f, Z f⟩ + Re⟨Yᵀ f, Zᵀ f⟩`, as a linear map. -/
noncomputable def sqForm₀ (f : Λ → ℂ) : (Λ → Λ → ℂ) →ₗ[ℝ] (Λ → Λ → ℂ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun Y Z => (star (Matrix.of Y *ᵥ f) ⬝ᵥ (Matrix.of Z *ᵥ f)).re +
      (star ((Matrix.of Y)ᵀ *ᵥ f) ⬝ᵥ ((Matrix.of Z)ᵀ *ᵥ f)).re)
    (fun Y Y' Z => by
      change (star ((Matrix.of Y + Matrix.of Y') *ᵥ f) ⬝ᵥ _).re +
        (star ((Matrix.of Y + Matrix.of Y')ᵀ *ᵥ f) ⬝ᵥ _).re = _
      rw [Matrix.transpose_add, Matrix.add_mulVec, Matrix.add_mulVec, star_add, star_add, add_dotProduct,
        add_dotProduct, Complex.add_re, Complex.add_re]
      ring)
    (fun r Y Z => by
      change (star ((r • Matrix.of Y) *ᵥ f) ⬝ᵥ _).re + (star ((r • Matrix.of Y)ᵀ *ᵥ f) ⬝ᵥ _).re = _
      rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, star_smul, star_smul,
        smul_dotProduct, smul_dotProduct, Complex.smul_re, Complex.smul_re, star_trivial, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
      ring)
    (fun Y Z Z' => by
      change (star (Matrix.of Y *ᵥ f) ⬝ᵥ ((Matrix.of Z + Matrix.of Z') *ᵥ f)).re +
        (star ((Matrix.of Y)ᵀ *ᵥ f) ⬝ᵥ ((Matrix.of Z + Matrix.of Z')ᵀ *ᵥ f)).re = _
      rw [Matrix.transpose_add, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, Complex.add_re,
        Complex.add_re]
      ring)
    (fun r Y Z => by
      change (star (Matrix.of Y *ᵥ f) ⬝ᵥ ((r • Matrix.of Z) *ᵥ f)).re +
        (star ((Matrix.of Y)ᵀ *ᵥ f) ⬝ᵥ ((r • Matrix.of Z)ᵀ *ᵥ f)).re = _
      rw [Matrix.transpose_smul, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_smul, dotProduct_smul,
        Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring)

/-- The real bilinear form `sqForm f Y Z = Re⟨Y f, Z f⟩ + Re⟨Yᵀ f, Zᵀ f⟩`. -/
noncomputable def sqForm (f : Λ → ℂ) : (Λ → Λ → ℂ) →L[ℝ] (Λ → Λ → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : ((Λ → Λ → ℂ) →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).toLinearMap ∘ₗ sqForm₀ f)

lemma sqForm_apply (f : Λ → ℂ) (Y Z : Λ → Λ → ℂ) :
    sqForm f Y Z = (star (Matrix.of Y *ᵥ f) ⬝ᵥ (Matrix.of Z *ᵥ f)).re +
      (star ((Matrix.of Y)ᵀ *ᵥ f) ⬝ᵥ ((Matrix.of Z)ᵀ *ᵥ f)).re := by
  simp only [sqForm, sqForm₀, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_comp, LinearEquiv.coe_coe,
    Function.comp_apply, LinearMap.mk₂_apply]

lemma re_star_dotProduct_comm (u v : Λ → ℂ) : (star u ⬝ᵥ v).re = (star v ⬝ᵥ u).re := by
  rw [Matrix.star_dotProduct, Complex.star_def, Complex.conj_re]

lemma sqForm_comm (f : Λ → ℂ) (Y Z : Λ → Λ → ℂ) : sqForm f Y Z = sqForm f Z Y := by
  rw [sqForm_apply, sqForm_apply, re_star_dotProduct_comm (Matrix.of Y *ᵥ f),
    re_star_dotProduct_comm ((Matrix.of Y)ᵀ *ᵥ f)]

lemma re_star_dotProduct_self (u : Λ → ℂ) : (star u ⬝ᵥ u).re = QD.M3.euclidNormSq u := by
  rw [QD.M3.euclidNormSq, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

lemma sqForm_self (f : Λ → ℂ) (Y : Λ → Λ → ℂ) :
    sqForm f Y Y = QD.M3.euclidNormSq (Matrix.of Y *ᵥ f) + QD.M3.euclidNormSq ((Matrix.of Y)ᵀ *ᵥ f) := by
  rw [sqForm_apply, re_star_dotProduct_self, re_star_dotProduct_self]

lemma sqForm_self_nonneg (f : Λ → ℂ) (Y : Λ → Λ → ℂ) : 0 ≤ sqForm f Y Y := by
  rw [sqForm_self]
  exact add_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- `φ(t, Y) = b(Y) + c (a - t) (‖Y f‖₂² + ‖Yᵀ f‖₂²)`. -/
noncomputable def phiV (f : Λ → ℂ) (c a : ℝ) (p : ℝ × (Λ → Λ → ℂ)) : ℝ :=
  massL f p.2 + c * ((a - p.1) * sqForm f p.2 p.2)

lemma contDiff_phiV (f : Λ → ℂ) (c a : ℝ) : ContDiff ℝ 2 (phiV f c a) :=
  ((massL f).contDiff.comp contDiff_snd).add (contDiff_const.mul ((contDiff_const.sub contDiff_fst).mul
    (((sqForm f).contDiff.comp contDiff_snd).clm_apply contDiff_snd)))

lemma fderiv_phiV (f : Λ → ℂ) (c a : ℝ) (p h : ℝ × (Λ → Λ → ℂ)) :
    fderiv ℝ (phiV f c a) p h = massL f h.2 +
      c * ((a - p.1) * (sqForm f p.2 h.2 + sqForm f h.2 p.2) - h.1 * sqForm f p.2 p.2) := by
  have h1 : HasFDerivAt (fun q : ℝ × (Λ → Λ → ℂ) => massL f q.2)
      ((massL f).comp (ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ))) p :=
    ((massL f).comp (ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ))).hasFDerivAt
  have h2 := (sqForm f).hasFDerivAt_of_bilinear (hasFDerivAt_snd (p := p)) (hasFDerivAt_snd (p := p))
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub a
  have h6 : HasFDerivAt (phiV f c a) _ p := h1.add ((h3.mul h2).const_mul c)
  rw [h6.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
    smul_apply, ContinuousLinearMap.precompR_apply, ContinuousLinearMap.precompL_apply,
    neg_apply, ContinuousLinearMap.coe_fst', smul_eq_mul, ContinuousLinearMap.compL_apply]
  ring

lemma fderiv_fderiv_phiV (f : Λ → ℂ) (c a : ℝ) (p : ℝ × (Λ → Λ → ℂ)) (V : Λ → Λ → ℂ) :
    fderiv ℝ (fderiv ℝ (phiV f c a)) p (0, V) (0, V) = c * ((a - p.1) * (2 * sqForm f V V)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ (phiV f c a)) p :=
    (((contDiff_phiV f c a).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) p
  have h1 := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const ((0 : ℝ), V) p)).fderiv
  have h2 : (fun q => fderiv ℝ (phiV f c a) q (0, V)) =
      fun q : ℝ × (Λ → Λ → ℂ) => massL f V + c * ((a - q.1) * (sqForm f q.2 V + sqForm f V q.2)) := by
    funext q
    rw [fderiv_phiV]
    ring
  have hl1 : HasFDerivAt (fun q : ℝ × (Λ → Λ → ℂ) => sqForm f q.2 V)
      (((sqForm f).flip V).comp (ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ))) p :=
    (((sqForm f).flip V).comp (ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ))).hasFDerivAt
  have hl2 : HasFDerivAt (fun q : ℝ × (Λ → Λ → ℂ) => sqForm f V q.2)
      ((sqForm f V).comp (ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ))) p :=
    ((sqForm f V).comp (ContinuousLinearMap.snd ℝ ℝ (Λ → Λ → ℂ))).hasFDerivAt
  have h3 := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).const_sub a
  have h4 : HasFDerivAt (fun q : ℝ × (Λ → Λ → ℂ) =>
      massL f V + c * ((a - q.1) * (sqForm f q.2 V + sqForm f V q.2))) _ p :=
    ((h3.mul (hl1.add hl2)).const_mul c).const_add _
  rw [h2, h4.fderiv] at h1
  have h5 := DFunLike.congr_fun h1 ((0 : ℝ), V)
  simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.flip_apply, neg_apply,
    ContinuousLinearMap.coe_fst', smul_eq_mul, add_zero, neg_zero, mul_zero] at h5
  rw [zero_apply, map_zero, zero_add] at h5
  rw [← h5]
  ring

/-- The drift of `φ(t, X_t)` for an Itô process `X` with drift `D` and noises `N ι` at time `s`, `X_s = Y`:
`b(D) + c ((a - s)(2 sqForm(Y, D) + ∑_ι sqForm(N ι, N ι)) - sqForm(Y, Y))`. -/
noncomputable def driftV {κ : Type*} [Fintype κ] (f : Λ → ℂ) (c a s : ℝ) (Y D : Λ → Λ → ℂ) (N : κ → Λ → Λ → ℂ) : ℝ :=
  massL f D + c * ((a - s) * (2 * sqForm f Y D + ∑ ι, sqForm f (N ι) (N ι)) - sqForm f Y Y)

/-- The noise of `φ(t, X_t)` in direction `ι`: `b(N) + 2c (a - s) sqForm(Y, N)`. -/
noncomputable def noiseV (f : Λ → ℂ) (c a s : ℝ) (Y N : Λ → Λ → ℂ) : ℝ :=
  massL f N + c * ((a - s) * (2 * sqForm f Y N))

lemma ito_drift_phiV {κ : Type*} [Fintype κ] (f : Λ → ℂ) (c a s : ℝ) (Y D : Λ → Λ → ℂ) (N : κ → Λ → Λ → ℂ) :
    fderiv ℝ (phiV f c a) (s, Y) (1, D) + (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ (phiV f c a)) (s, Y) (0, N ι) (0, N ι) =
      driftV f c a s Y D N := by
  simp only [fderiv_phiV, fderiv_fderiv_phiV, driftV, smul_eq_mul, sqForm_comm f D Y, Finset.mul_sum]
  have e : ∀ ι, 1 / 2 * (c * ((a - s) * (2 * sqForm f (N ι) (N ι)))) = c * ((a - s) * sqForm f (N ι) (N ι)) :=
    fun ι => by ring
  simp only [e, ← Finset.mul_sum]
  ring

lemma ito_noise_phiV (f : Λ → ℂ) (c a s : ℝ) (Y N : Λ → Λ → ℂ) :
    fderiv ℝ (phiV f c a) (s, Y) (0, N) = noiseV f c a s Y N := by
  rw [fderiv_phiV, noiseV, sqForm_comm f N Y]
  ring

end QD.M8Square
