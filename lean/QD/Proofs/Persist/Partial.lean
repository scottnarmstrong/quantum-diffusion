module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Persistence: derivatives in the first variable of a function with parameters

Proposition 8.11, §8.5 ((8.24)). Itô's formula with parameters known at `s_in`
(`QD.Persist.ito_param`) gives the drift and the noise of `φ(X, p)` through the derivatives of `φ` in the directions `(v, 0)`;
the drift lemmas Lemma 8.17, Lemma 8.19 state them for the function `Z ↦ φ(Z, p)`. They agree.
-/

public section

open Filter Topology

namespace QD.Persist

variable {E Pm F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Pm] [NormedSpace ℝ Pm]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The first derivative in the first variable. -/
lemma fderiv_partial_apply {φ : E × Pm → F} {Z : E} {p : Pm} (hφ : DifferentiableAt ℝ φ (Z, p)) (v : E) :
    fderiv ℝ (fun Z' => φ (Z', p)) Z v = fderiv ℝ φ (Z, p) (v, 0) := by
  have h : HasFDerivAt (fun Z' => φ (Z', p)) _ Z := hφ.hasFDerivAt.comp Z (hasFDerivAt_prodMk_left (𝕜 := ℝ) Z p)
  rw [h.fderiv]
  simp

/-- The second derivative in the first variable. -/
lemma fderiv_fderiv_partial_apply {φ : E × Pm → F} {Z : E} {p : Pm} (hφ : ContDiffAt ℝ 2 φ (Z, p)) (v w : E) :
    fderiv ℝ (fderiv ℝ fun Z' => φ (Z', p)) Z v w = fderiv ℝ (fderiv ℝ φ) (Z, p) (v, 0) (w, 0) := by
  -- near `Z`, the derivative of the partial function is that of `φ` composed with the inclusion
  have hev : ∀ᶠ Z' in 𝓝 Z, DifferentiableAt ℝ φ (Z', p) := by
    have h1 : ∀ᶠ q in 𝓝 (Z, p), ContDiffAt ℝ 2 φ q := hφ.eventually (by simp)
    have h2 : Tendsto (fun Z' : E => (Z', p)) (𝓝 Z) (𝓝 (Z, p)) :=
      (continuous_id.prodMk continuous_const).tendsto Z
    filter_upwards [h2.eventually h1] with Z' hZ'
    exact hZ'.differentiableAt (by norm_num)
  let ι : E →L[ℝ] E × Pm := ContinuousLinearMap.inl ℝ E Pm
  have heq : (fderiv ℝ fun Z' => φ (Z', p)) =ᶠ[𝓝 Z] fun Z' => (fderiv ℝ φ (Z', p)).comp ι := by
    filter_upwards [hev] with Z' hZ'
    have h : HasFDerivAt (fun Z'' => φ (Z'', p)) _ Z' :=
      hZ'.hasFDerivAt.comp Z' (hasFDerivAt_prodMk_left (𝕜 := ℝ) Z' p)
    exact h.fderiv
  rw [heq.fderiv_eq]
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) (Z, p) :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomp : HasFDerivAt (fun Z' => fderiv ℝ φ (Z', p)) ((fderiv ℝ (fderiv ℝ φ) (Z, p)).comp ι) Z :=
    hd.hasFDerivAt.comp Z (hasFDerivAt_prodMk_left (𝕜 := ℝ) Z p)
  have hcl : HasFDerivAt (fun Z' => (fderiv ℝ φ (Z', p)).comp ι)
      ((ContinuousLinearMap.compL ℝ E (E × Pm) F).flip ι ∘L ((fderiv ℝ (fderiv ℝ φ) (Z, p)).comp ι)) Z :=
    ((ContinuousLinearMap.compL ℝ E (E × Pm) F).flip ι).hasFDerivAt.comp Z hcomp
  rw [hcl.fderiv]
  simp [ι]

end QD.Persist
