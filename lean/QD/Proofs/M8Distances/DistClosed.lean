module

public import QD.Lib.DistOppLimit

/-!
# Lemma 13.8, the left-limit step: the distance bound is a closed condition

The distance `dist_τ` of (5.28) (`QD.distOpp`) is `‖diag(v - v')𝒬‖ + (τ + |Δ|)‖X - X'‖ + ‖C_τ - C'_τ‖_{ℰ_{τ,|Δ|}}`.
The library `QD.Lib.DistOppLimit` (moved from Proposition 11.1) gives the pieces: the sum is lower semicontinuous
(`lowerSemicontinuous_distSum`), the energy form, the transform and `C_τ` are continuous (`tendsto_energyForm`,
`tendsto_transformT`, `tendsto_centredC`). Here they are applied along any filter and with a moving second argument `X'`
(the walk kernel at the moving time): a bound `dist_τ ≤ ε` passes to limits of `(τ, v, X, X')` (`distOpp_le_of_tendsto`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.M8Distances

open QD.Lib.DistOppLimit QD.Lib.BranchRegularity

variable {n : Type*} [Fintype n] [DecidableEq n] {α : Type*} {l : Filter α}

/-- **The distance bound is closed.** A bound `dist_τ ≤ ε` between `(v, X)` and `(v', X')` passes to limits of `(τ, v, X, X')`
along any filter, for `S = (1 + B)/2` with `‖B‖ ≤ 1`, where `|Δ| + τ > 0` and `Δ + τ v_* ≠ 0`. -/
lemma distOpp_le_of_tendsto [l.NeBot] {S : Matrix n n ℝ} {B : Matrix n n ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B))
    (hB : ‖B‖ ≤ 1) (𝒬 : Matrix n n ℂ) (Δ vs : ℂ) {τf : α → ℝ} {vf v'f : α → n → ℂ} {Xf X'f : α → Matrix n n ℂ} {τ : ℝ}
    {v v' : n → ℂ} {X X' : Matrix n n ℂ} (hτ : Tendsto τf l (𝓝 τ)) (hv : Tendsto vf l (𝓝 v)) (hv' : Tendsto v'f l (𝓝 v'))
    (hX : Tendsto Xf l (𝓝 X)) (hX' : Tendsto X'f l (𝓝 X')) (hpos : 0 < ‖Δ‖ + τ) (hne : Δ + τ * vs ≠ 0) {ε : ℝ≥0∞}
    (h : ∀ᶠ x in l, distOpp S 𝒬 (τf x) Δ vs (vf x) (Xf x) (v'f x) (X'f x) ≤ ε) :
    distOpp S 𝒬 τ Δ vs v X v' X' ≤ ε := by
  have hY := (tendsto_centredC S hτ hX (tendsto_transformT 𝒬 hτ hne hv)).sub
    (tendsto_centredC S hτ hX' (tendsto_transformT 𝒬 hτ hne hv'))
  have hΦ := tendsto_energyForm hSB hB (a := ‖Δ‖) hτ hpos
  have hsub : Continuous fun p : (n → ℂ) × (n → ℂ) => fun x => p.1 x - p.2 x :=
    continuous_pi fun x => ((continuous_apply x).comp continuous_fst).sub ((continuous_apply x).comp continuous_snd)
  have hdiag : Continuous fun p : (n → ℂ) × (n → ℂ) => matOpNorm (Matrix.diagonal (fun x => p.1 x - p.2 x) * 𝒬) :=
    continuous_matOpNorm.comp (hsub.matrix_diagonal.matrix_mul continuous_const)
  have hu := (hdiag.tendsto (v, v')).comp (hv.prodMk_nhds hv')
  have hw : Tendsto (fun x => (τf x + ‖Δ‖) * matOpNorm (Xf x - X'f x)) l (𝓝 ((τ + ‖Δ‖) * matOpNorm (X - X'))) :=
    (hτ.add tendsto_const_nhds).mul ((continuous_matOpNorm.tendsto _).comp (hX.sub hX'))
  exact le_of_tendsto_of_lsc lowerSemicontinuous_distSum (hu.prodMk_nhds (hw.prodMk_nhds (hΦ.prodMk_nhds hY))) h

end QD.M8Distances
