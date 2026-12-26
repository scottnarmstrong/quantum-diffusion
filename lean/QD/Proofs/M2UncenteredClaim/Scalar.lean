module

public import QD.Defs.M1.Shifted
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Operator.Asymptotics
public import Mathlib.Analysis.Normed.Ring.Lemmas

/-!
# `M2UncenteredClaim` (b): the scalar equations along the direction `P_x`

§6.2: at a site-diagonal input `diag(u)` the shifted equation is the system of scalar equations
`g_y (u_y - z - τ(Sg)_y) = 1`. Along `u = r e_x` the upper solutions are bounded by `1/Im z`, and they converge to the solution at
`r = 0` as `r → 0` (compactness and uniqueness). Writing `g = γ𝟙 + δ`, the equations give
`(1 - τγ²S)δ = -γ² r e_x - γ δ (r e_x - τSδ)`, hence `ġ = -γ²(1 - τγ²S)⁻¹e_x` ("At zero input (6.6) gives
`ġ = -g_x²(Id - τg_x²S)^{-1}e_x`").
-/

public section

open scoped Matrix
open Filter Topology Asymptotics

namespace QD.M2UncenteredClaim

variable {σ : Type*} [Fintype σ]

/-- `Im (Sg)_y = ∑ S_{yy'} Im g_{y'}`. -/
lemma im_cplx_mulVec (S : Matrix σ σ ℝ) (g : σ → ℂ) (y : σ) :
    ((cplx S *ᵥ g) y).im = ∑ y', S y y' * (g y').im := by
  simp [Matrix.mulVec, dotProduct, cplx, Complex.im_sum]

/-- A solution of the scalar equations with `Im g ≥ 0`, a nonnegative `S`, `τ ≥ 0` and a real `u` is bounded by `1/Im z`. -/
lemma norm_le_of_eqn {S : Matrix σ σ ℝ} (hS : ∀ y y', 0 ≤ S y y') {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 < z.im)
    {u g : σ → ℂ} (hu : ∀ y, (u y).im = 0) (hg : ∀ y, g y * (u y - z - (τ : ℂ) * (cplx S *ᵥ g) y) = 1)
    (him : ∀ y, 0 ≤ (g y).im) : ‖g‖ ≤ 1 / z.im := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
  set d : ℂ := u y - z - (τ : ℂ) * (cplx S *ᵥ g) y with hd
  have hdim : d.im ≤ -z.im := by
    have h0 : 0 ≤ ∑ y', S y y' * (g y').im := Finset.sum_nonneg fun y' _ => mul_nonneg (hS y y') (him y')
    have e : d.im = (u y).im - z.im - τ * ((cplx S *ᵥ g) y).im := by
      simp [hd, Complex.sub_im]
    rw [e, hu y, im_cplx_mulVec]
    nlinarith [mul_nonneg hτ h0]
  have hdn : z.im ≤ ‖d‖ := by
    have := Complex.abs_im_le_norm d
    rw [abs_of_neg (by linarith)] at this
    linarith
  have hgd : ‖g y‖ * ‖d‖ = 1 := by rw [← norm_mul, hg y, norm_one]
  rw [le_div_iff₀ hz]
  calc ‖g y‖ * z.im ≤ ‖g y‖ * ‖d‖ := mul_le_mul_of_nonneg_left hdn (norm_nonneg _)
    _ = 1 := hgd

/-- Continuity at `r = 0` of the upper solutions along `u = r e`, from the bound, compactness and uniqueness at `r = 0`. -/
lemma tendsto_of_unique {S : Matrix σ σ ℝ} (hS : ∀ y y', 0 ≤ S y y') {τ : ℝ} (hτ : 0 ≤ τ) {z : ℂ} (hz : 0 < z.im)
    {e : σ → ℂ} (he : ∀ y, (e y).im = 0) {g : ℝ → σ → ℂ}
    (hg : ∀ r y, g r y * ((r : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ g r) y) = 1) (him : ∀ r y, 0 ≤ (g r y).im)
    (huniq : ∀ g' : σ → ℂ, (∀ y, g' y * (((0 : ℝ) : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ g') y) = 1) →
      (∀ y, 0 ≤ (g' y).im) → g' = g 0) :
    Tendsto g (𝓝 0) (𝓝 (g 0)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hb : ∀ k, g (ns k) ∈ Metric.closedBall (0 : σ → ℂ) (1 / z.im) := fun k => by
    rw [mem_closedBall_zero_iff]
    refine norm_le_of_eqn hS hτ hz (fun y => ?_) (hg (ns k)) (him (ns k))
    simp [he y]
  obtain ⟨a, -, φ, hφ, ha⟩ := (isCompact_closedBall (0 : σ → ℂ) (1 / z.im)).tendsto_subseq hb
  refine ⟨φ, ?_⟩
  have hr : Tendsto (fun k => ns (φ k)) atTop (𝓝 0) := hns.comp hφ.tendsto_atTop
  have hpair : Tendsto (fun k => (ns (φ k), g (ns (φ k)))) atTop (𝓝 ((0 : ℝ), a)) := hr.prodMk_nhds ha
  have hga : a = g 0 := by
    refine huniq a (fun y => ?_) (fun y => ?_)
    · have hc : Continuous fun p : ℝ × (σ → ℂ) =>
          p.2 y * ((p.1 : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ p.2) y) := by
        have hmv : Continuous fun p : ℝ × (σ → ℂ) => (cplx S *ᵥ p.2) y :=
          (continuous_apply y).comp ((Continuous.matrix_mulVec continuous_const continuous_snd))
        fun_prop
      have h1 := (hc.tendsto _).comp hpair
      refine tendsto_nhds_unique h1 ?_
      refine tendsto_const_nhds.congr fun k => ?_
      exact (hg (ns (φ k)) y).symm
    · have h1 : Tendsto (fun k => (g (ns (φ k)) y).im) atTop (𝓝 (a y).im) :=
        (Complex.continuous_im.tendsto _).comp (((continuous_apply y).tendsto _).comp ha)
      exact ge_of_tendsto h1 (Eventually.of_forall fun k => him _ y)
  rw [← hga]
  exact ha

end QD.M2UncenteredClaim
