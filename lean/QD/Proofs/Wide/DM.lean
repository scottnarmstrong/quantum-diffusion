module

public import QD.Lib.HolderContinuity
public import QD.Lib.VStarQuad
public import QD.Defs.M12.Coefficients
public import QD.Defs.Model.Semicircle
public import QD.Lib.RandomLocalCore
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Proposition 22.3: a measurable diffusion matrix

proof of Proposition 22.2 (the mixture `Π_t` integrates `N(x₀/r, 2|t|𝒟_M(s))` against the spectral measure). The limit
coefficients `a_M(E)`, `ρ_M(E)` of Proposition 17.2 are Hölder on `[lo, hi]`, hence continuous; composed with the clamp
`s ↦ proj_{[lo,hi]} s`
they give a measurable `𝒟_M` on `ℝ`, equal to `diffusionMatrixOf (v_*(s)) (ρ_M(s)) (a_M(s))` on `[lo, hi]`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD.Wide

/-- A Hölder matrix map in the operator norm is continuous on its set. -/
lemma continuousOn_matrix_of_holder {I : Set ℝ} {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {K α : ℝ} (hα : 0 < α)
    (h : ∀ a ∈ I, ∀ b ∈ I, matOpNorm (F a - F b) ≤ K * |a - b| ^ α) : ContinuousOn F I := by
  set e := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin 3)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv with he
  have h1 : ContinuousOn (fun s => e (F s)) I := by
    refine QD.Lib.HolderContinuity.continuousOn_of_norm_sub_le_rpow (K := K) hα fun a ha b hb => ?_
    rw [← map_sub]
    exact h a ha b hb
  have h2 := e.symm.continuous.comp_continuousOn h1
  convert h2 using 1
  funext s
  simp

/-- The clamp `s ↦ proj_{[lo,hi]} s`. -/
noncomputable def clampIcc {lo hi : ℝ} (h : lo ≤ hi) (s : ℝ) : ℝ :=
  (Set.projIcc lo hi h s : ℝ)

lemma continuous_clampIcc {lo hi : ℝ} (h : lo ≤ hi) : Continuous (clampIcc h) :=
  continuous_subtype_val.comp continuous_projIcc

lemma clampIcc_mem {lo hi : ℝ} (h : lo ≤ hi) (s : ℝ) : clampIcc h s ∈ Set.Icc lo hi :=
  (Set.projIcc lo hi h s).2

lemma clampIcc_of_mem {lo hi : ℝ} (h : lo ≤ hi) {s : ℝ} (hs : s ∈ Set.Icc lo hi) : clampIcc h s = s := by
  rw [clampIcc, Set.projIcc_of_mem h hs]

/-- **The clamped diffusion matrix** from the limit coefficients. -/
noncomputable def clampDM {lo hi : ℝ} (h : lo ≤ hi) (aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ → ℝ) (s : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  diffusionMatrixOf (vStarReal (clampIcc h s)) (ρM (clampIcc h s)) (aM (clampIcc h s))

lemma clampDM_of_mem {lo hi : ℝ} (h : lo ≤ hi) (aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (ρM : ℝ → ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc lo hi) : clampDM h aM ρM s = diffusionMatrixOf (vStarReal s) (ρM s) (aM s) := by
  rw [clampDM, clampIcc_of_mem h hs]

lemma measurable_clampDM {lo hi : ℝ} (h : lo ≤ hi) {aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ → ℝ} {K α : ℝ}
    (hα : 0 < α)
    (hH : ∀ E ∈ Set.Icc lo hi, ∀ E' ∈ Set.Icc lo hi, matOpNorm (aM E - aM E') + |ρM E - ρM E'| ≤ K * |E - E'| ^ α) :
    Measurable (clampDM h aM ρM) := by
  have ha : Continuous fun s => aM (clampIcc h s) :=
    (continuousOn_matrix_of_holder hα fun a ha b hb =>
      (le_add_of_nonneg_right (abs_nonneg _)).trans (hH a ha b hb)).comp_continuous (continuous_clampIcc h)
      (clampIcc_mem h)
  have hρ : Continuous fun s => ρM (clampIcc h s) :=
    (QD.Lib.HolderContinuity.continuousOn_of_norm_sub_le_rpow (V := ℝ) hα fun a ha b hb => by
      rw [Real.norm_eq_abs]
      exact (le_add_of_nonneg_left (by unfold matOpNorm; positivity)).trans (hH a ha b hb)).comp_continuous
      (continuous_clampIcc h) (clampIcc_mem h)
  have hv : Continuous fun s => vStarReal (clampIcc h s) := QD.Lib.VStarQuad.continuous_vStarReal.comp (continuous_clampIcc h)
  have hsc : Measurable fun s => 2 * vStarReal (clampIcc h s) / ρM (clampIcc h s) :=
    (measurable_const.mul hv.measurable).div hρ.measurable
  exact hsc.smul ha.measurable

end QD.Wide
