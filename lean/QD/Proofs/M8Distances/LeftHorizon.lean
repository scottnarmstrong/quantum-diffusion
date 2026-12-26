module

public import QD.Proofs.M8Distances.DistClosed

/-!
# Lemma 13.8: Step 3's bound at the horizon `c'` passes to the left limit at `c'` (proof of Lemma 13.8)

`CIntervalBound` bounds, for `t ∈ [c, c')` and the horizon `c'`, `dist_{1-c'}(cont_{c'-c}X_c, cont_{c'-t}X_t)`. As `t ↑ c'`, the
data `(v_t, X_t)` tend to the left values `(v_{c'⁻}, X_{c'⁻})` (`tendsto_upper_left`) and `cont_{c'-t} → id`
(`tendsto_continuation_zero`), so the chain error `dist_{1-c'}(cont_{c'-c}X_c, X_{c'⁻})` of the interval obeys the same bound:
`distOpp_horizon_left` (conjugate pair, through `distOpp_le_of_tendsto`) and `distSame_horizon_left` (repeated pair).
-/

@[expose] public section

open Filter Topology
open QD.Lib.DistOppLimit QD.Lib.BranchRegularity
open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} {l : Filter α}

/-- `cont_δ X → X` as `(δ, X) → (0, X)`. -/
lemma tendsto_continuation_zero (S : Matrix n n ℝ) {δf : α → ℝ} {Xf : α → Matrix n n ℂ} {X : Matrix n n ℂ}
    (hδ : Tendsto δf l (𝓝 0)) (hX : Tendsto Xf l (𝓝 X)) :
    Tendsto (fun a => continuation S (δf a) (Xf a)) l (𝓝 X) := by
  have hA : Tendsto (fun a => 1 - ((δf a : ℝ) : ℂ) • (Xf a * cplx S)) l
      (𝓝 (1 - ((0 : ℝ) : ℂ) • (X * cplx S))) :=
    tendsto_const_nhds.sub (((Complex.continuous_ofReal.tendsto 0).comp hδ).smul (hX.mul tendsto_const_nhds))
  rw [Complex.ofReal_zero, zero_smul, sub_zero] at hA
  have hinv := QD.Lib.DistOppLimit.tendsto_inv_of_isUnit hA isUnit_one
  rw [inv_one] at hinv
  have h := hinv.mul hX
  rw [one_mul] at h
  exact h

/-- **The conjugate pair at the left limit.** -/
lemma distOpp_horizon_left [l.NeBot] {S : Matrix n n ℝ} {B : Matrix n n ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B))
    (hB : ‖B‖ ≤ 1) (𝒬 : Matrix n n ℂ) (Δ vs : ℂ) {τ : ℝ} (v₀ : n → ℂ) (Y₀ : Matrix n n ℂ) {vf : α → n → ℂ}
    {Xf : α → Matrix n n ℂ} {δf : α → ℝ} {v : n → ℂ} {X : Matrix n n ℂ} (hv : Tendsto vf l (𝓝 v))
    (hX : Tendsto Xf l (𝓝 X)) (hδ : Tendsto δf l (𝓝 0)) (hpos : 0 < ‖Δ‖ + τ) (hne : Δ + τ * vs ≠ 0) {ε : ℝ≥0∞}
    (h : ∀ᶠ a in l, distOpp S 𝒬 τ Δ vs v₀ Y₀ (vf a) (continuation S (δf a) (Xf a)) ≤ ε) :
    distOpp S 𝒬 τ Δ vs v₀ Y₀ v X ≤ ε :=
  distOpp_le_of_tendsto hSB hB 𝒬 Δ vs tendsto_const_nhds tendsto_const_nhds hv tendsto_const_nhds
    (tendsto_continuation_zero S hδ hX) hpos hne h

/-- **The repeated pair at the left limit.** -/
lemma distSame_horizon_left [l.NeBot] (S : Matrix n n ℝ) {τ η : ℝ} (Y₀ : Matrix n n ℂ) {Xf : α → Matrix n n ℂ}
    {δf : α → ℝ} {X : Matrix n n ℂ} (hX : Tendsto Xf l (𝓝 X)) (hδ : Tendsto δf l (𝓝 0)) {ε : ℝ}
    (h : ∀ᶠ a in l, distSame τ η Y₀ (continuation S (δf a) (Xf a)) ≤ ε) : distSame τ η Y₀ X ≤ ε := by
  have hc := tendsto_continuation_zero S hδ hX
  have ht : Tendsto (fun a => distSame τ η Y₀ (continuation S (δf a) (Xf a))) l (𝓝 (distSame τ η Y₀ X)) :=
    tendsto_const_nhds.mul ((continuous_matOpNorm.tendsto _).comp (tendsto_const_nhds.sub hc))
  exact le_of_tendsto ht h

end QD.M8Distances
