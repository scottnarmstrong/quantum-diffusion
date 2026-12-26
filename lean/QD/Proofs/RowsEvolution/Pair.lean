module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# First and second derivatives of a pair of functions
-/

@[expose] public section

open Filter
open scoped Topology

namespace QD.RowsEvolution

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma fderiv_pair_apply {f₁ : E → F} {f₂ : E → G} {x : E} (h₁ : DifferentiableAt ℝ f₁ x)
    (h₂ : DifferentiableAt ℝ f₂ x) (v : E) :
    fderiv ℝ (fun y => (f₁ y, f₂ y)) x v = (fderiv ℝ f₁ x v, fderiv ℝ f₂ x v) := by
  rw [h₁.fderiv_prodMk h₂]
  rfl

lemma differentiableAt_of_contDiffOn {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ 2 f U) {x : E}
    (hx : x ∈ U) : DifferentiableAt ℝ f x ∧ DifferentiableAt ℝ (fderiv ℝ f) x := by
  refine ⟨(hf.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx), ?_⟩
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by norm_num)
  exact (h1.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hx)

lemma fderiv_fderiv_flip {f : E → F} {x : E} (hd : DifferentiableAt ℝ (fderiv ℝ f) x) (v : E) :
    fderiv ℝ (fun y => fderiv ℝ f y v) x v = fderiv ℝ (fderiv ℝ f) x v v := by
  rw [fderiv_clm_apply hd (differentiableAt_const v)]
  simp

lemma fderiv_fderiv_pair_apply {U : Set E} (hU : IsOpen U) {f₁ : E → F} {f₂ : E → G} (hf₁ : ContDiffOn ℝ 2 f₁ U)
    (hf₂ : ContDiffOn ℝ 2 f₂ U) {x : E} (hx : x ∈ U) (v : E) :
    fderiv ℝ (fderiv ℝ (fun y => (f₁ y, f₂ y))) x v v =
      (fderiv ℝ (fderiv ℝ f₁) x v v, fderiv ℝ (fderiv ℝ f₂) x v v) := by
  have dd₁ := (differentiableAt_of_contDiffOn hU hf₁ hx).2
  have dd₂ := (differentiableAt_of_contDiffOn hU hf₂ hx).2
  have ddΦ := (differentiableAt_of_contDiffOn hU (hf₁.prodMk hf₂) hx).2
  have hev : (fun y => fderiv ℝ (fun y => (f₁ y, f₂ y)) y v) =ᶠ[𝓝 x]
      fun y => (fderiv ℝ f₁ y v, fderiv ℝ f₂ y v) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact fderiv_pair_apply (differentiableAt_of_contDiffOn hU hf₁ hy).1
      (differentiableAt_of_contDiffOn hU hf₂ hy).1 v
  rw [← fderiv_fderiv_flip ddΦ, hev.fderiv_eq, fderiv_pair_apply (dd₁.clm_apply (differentiableAt_const v))
    (dd₂.clm_apply (differentiableAt_const v)), fderiv_fderiv_flip dd₁, fderiv_fderiv_flip dd₂]

end QD.RowsEvolution
