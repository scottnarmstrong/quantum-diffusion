module

public import QD.Proofs.M2UncenteredClaim.Scalar

/-!
# `M2UncenteredClaim` (b): the derivative of the trace field along `P_x` at zero input

With `g = γ𝟙 + δ` and `γ(-z - τγ) = 1`, the scalar equations at `u = r e` give
`(1 - τγ²S)δ = -γ² r e - γ δ (r e - τSδ)` (`deviation_eq`). Since `δ → 0`, the quadratic term is `o(δ)`, so `δ = O(r)` and
`δ - r ġ = o(r)` with `ġ = -γ²(1 - τγ²S)⁻¹e` (§6.2).
-/

public section

open scoped Matrix
open Filter Topology Asymptotics

namespace QD.M2UncenteredClaim

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The equation of the deviation `δ = g - γ𝟙` from the constant solution. -/
lemma deviation_eq {S : Matrix σ σ ℝ} (hS1 : cplx S *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) {τ : ℝ} {z γ : ℂ}
    (hγ : γ * (-z - (τ : ℂ) * γ) = 1) {u g : σ → ℂ}
    (hg : ∀ y, g y * (u y - z - (τ : ℂ) * (cplx S *ᵥ g) y) = 1) :
    (1 - ((τ : ℂ) * γ ^ 2) • cplx S) *ᵥ (g - fun _ => γ) =
      -(γ ^ 2) • u - γ • ((g - fun _ => γ) * (u - (τ : ℂ) • (cplx S *ᵥ (g - fun _ => γ)))) := by
  have hSγ : cplx S *ᵥ (fun _ => γ) = fun _ => γ := by
    have e : (fun _ => γ : σ → ℂ) = γ • (fun _ => (1 : ℂ)) := by
      funext y
      simp
    rw [e, Matrix.mulVec_smul, hS1]
  funext y
  have E := hg y
  have hSg : (cplx S *ᵥ g) y = γ + (cplx S *ᵥ (g - fun _ => γ)) y := by
    rw [Matrix.mulVec_sub, hSγ, Pi.sub_apply]
    ring
  rw [hSg] at E
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    smul_eq_mul]
  rw [Matrix.mulVec_sub, hSγ] at E ⊢
  simp only [Pi.sub_apply] at E ⊢
  linear_combination γ * E - g y * hγ

/-- The derivative at `r = 0` of the solutions along `u = r e`, given their continuity there. -/
lemma hasDerivAt_of_tendsto {S : Matrix σ σ ℝ} (hS1 : cplx S *ᵥ (fun _ => (1 : ℂ)) = fun _ => 1) {τ : ℝ}
    {z γ : ℂ} (hγ : γ * (-z - (τ : ℂ) * γ) = 1) {e : σ → ℂ} {g : ℝ → σ → ℂ}
    (hg : ∀ r y, g r y * ((r : ℂ) * e y - z - (τ : ℂ) * (cplx S *ᵥ g r) y) = 1)
    (hg0 : g 0 = fun _ => γ) (hlim : Tendsto g (𝓝 0) (𝓝 (g 0)))
    (hK : IsUnit (1 - ((τ : ℂ) * γ ^ 2) • cplx S)) :
    HasDerivAt g (-(γ ^ 2) • ((1 - ((τ : ℂ) * γ ^ 2) • cplx S)⁻¹ *ᵥ e)) 0 := by
  set K : Matrix σ σ ℂ := 1 - ((τ : ℂ) * γ ^ 2) • cplx S with hKdef
  set gdot : σ → ℂ := -(γ ^ 2) • (K⁻¹ *ᵥ e) with hgdot
  set δ : ℝ → σ → ℂ := fun r => g r - fun _ => γ with hδ
  set w : ℝ → σ → ℂ := fun r => (r : ℂ) • e - (τ : ℂ) • (cplx S *ᵥ δ r) with hw
  set ρ : ℝ → σ → ℂ := fun r => γ • (δ r * w r) with hρ
  set F : ℝ → σ → ℂ := fun r => K⁻¹ *ᵥ ρ r with hF
  have hKd := (Matrix.isUnit_iff_isUnit_det K).1 hK
  have hsplit : ∀ r : ℝ, δ r = r • gdot - F r := by
    intro r
    have h1 : K *ᵥ δ r = -(γ ^ 2) • ((r : ℂ) • e) - ρ r :=
      deviation_eq hS1 hγ (u := (r : ℂ) • e) (g := g r) fun y => by
        rw [Pi.smul_apply, smul_eq_mul]
        exact hg r y
    have h2 : δ r = K⁻¹ *ᵥ (K *ᵥ δ r) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul K hKd, Matrix.one_mulVec]
    rw [h2, h1, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    congr 1
    funext y
    simp only [hgdot, Pi.smul_apply, smul_eq_mul, Complex.real_smul]
    ring
  have hδ0 : Tendsto δ (𝓝 0) (𝓝 0) := by
    have h := hlim.sub (tendsto_const_nhds (x := fun _ : σ => γ))
    rwa [hg0, sub_self] at h
  have hw0 : Tendsto w (𝓝 0) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ => (r : ℂ) • e) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun r : ℝ => (r : ℂ) • e := by fun_prop
      simpa using hc.tendsto 0
    have h2 : Tendsto (fun r => (τ : ℂ) • (cplx S *ᵥ δ r)) (𝓝 0) (𝓝 0) := by
      have hc : Continuous fun v : σ → ℂ => (τ : ℂ) • (cplx S *ᵥ v) :=
        (Continuous.matrix_mulVec continuous_const continuous_id).const_smul (τ : ℂ)
      have h4 := (hc.tendsto 0).comp hδ0
      rw [Matrix.mulVec_zero, smul_zero] at h4
      exact h4
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    exact h3
  have hρo : ρ =o[𝓝 0] δ := by
    refine isLittleO_iff.2 fun c hc => ?_
    have hε : 0 < c / (‖γ‖ + 1) := by positivity
    have hev := hw0.eventually (Metric.closedBall_mem_nhds 0 hε)
    filter_upwards [hev] with r hr
    rw [dist_zero_right] at hr
    have hfrac : ‖γ‖ / (‖γ‖ + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    calc ‖ρ r‖ = ‖γ‖ * ‖δ r * w r‖ := norm_smul _ _
      _ ≤ ‖γ‖ * (‖δ r‖ * (c / (‖γ‖ + 1))) := by
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left hr (norm_nonneg _)
      _ = c * ‖δ r‖ * (‖γ‖ / (‖γ‖ + 1)) := by ring
      _ ≤ c * ‖δ r‖ * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = c * ‖δ r‖ := mul_one _
  have hFo : F =o[𝓝 0] δ := by
    let L : (σ → ℂ) →L[ℂ] (σ → ℂ) := LinearMap.toContinuousLinearMap (Matrix.mulVecLin K⁻¹)
    have h := (L.isBigO_comp ρ (𝓝 0)).trans_isLittleO hρo
    exact h
  have hδO : δ =O[𝓝 0] fun r : ℝ => r := by
    have h1 : δ =O[𝓝 0] fun r => F r + δ r := hFo.right_isBigO_add
    have h2 : (fun r => F r + δ r) = fun r => r • gdot := by
      funext r
      rw [hsplit r]
      abel
    rw [h2] at h1
    refine h1.trans (IsBigO.of_bound ‖gdot‖ (Eventually.of_forall fun r => ?_))
    rw [norm_smul, mul_comm]
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have h3 : (fun h : ℝ => g (0 + h) - g 0 - h • gdot) = fun h => -F h := by
    funext h
    have := hsplit h
    rw [zero_add, hg0]
    simp only [hδ] at this
    rw [this]
    abel
  rw [h3]
  exact hFo.neg_left.trans_isBigO hδO

end QD.M2UncenteredClaim
