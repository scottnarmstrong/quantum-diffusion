module

public import QD.Defs.Setting.Inputs
public import QD.Lib.RelNorm
public import QD.Lib.PairBounds
public import QD.Lib.HeightLength
public import QD.Lib.MomentKernel

/-!
# Lemma 13.8: the jump of the distances at a correction, the elementary terms (proof of Lemma 13.8)

"Integrate the derivative and use (13.18) for the uncorrected terms. ... Thus both distances change by at most `ℓ_in^{-700}`."

* `distSame_jump_le`: `dist_τ(X') ≤ dist_τ(X) + ε` for the repeated pair when `‖X' - X‖ ≤ εh²` (`(τ + η)h² = 1`); with
  (13.18), `ε = ℓ_in^{-900}`.
* `distOpp_jump_le`: the distance of (5.28) from a fixed reference changes by at most the three changes of its terms,
  `‖diag(v' - v)𝒬‖ + (τ + |Δ|)‖X' - X‖ + ‖C_τ(v', X') - C_τ(v, X)‖_τ`.
* `norm_diag_traceGap_sub_le`: the first is at most `max_x |g'ₓ - gₓ|` for `v = (g - ḡ)/(2i)` and the cell average `𝒬`; with
  the second clause of `M3DistanceboundClaim` (`|g'ₓ - gₓ| ≤ ‖(G' - G)_{xx}‖`) and the block jump this is `≤ ℓ_in^{-1000}`.

The third term, the comparison matrices, is the group-derivative argument with Corollary 6.11 (not here).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.M8Distances

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- **The jump of the repeated-pair distance**: with `‖X' - X‖ ≤ εh²`, `h = (τ + η)^{-1/2}`, the distance from any `K` grows by
at most `ε`. -/
lemma distSame_jump_le {τ η ε : ℝ} (htot : 0 < τ + η) (X X' K : Matrix σ σ ℂ)
    (hX : ‖X' - X‖ ≤ ε * heightLength τ η ^ 2) : distSame τ η X' K ≤ distSame τ η X K + ε := by
  have hsq := QD.Lib.HeightLength.heightLength_sq htot
  have e : X' - K = (X - K) + (X' - X) := by abel
  have h1 : (τ + η) * ‖X' - X‖ ≤ ε := by
    rw [hsq] at hX
    have := mul_le_mul_of_nonneg_left hX htot.le
    rwa [mul_comm ε, ← mul_assoc, mul_inv_cancel₀ htot.ne', one_mul] at this
  change (τ + η) * ‖X' - K‖ ≤ (τ + η) * ‖X - K‖ + ε
  rw [e]
  nlinarith [norm_add_le (X - K) (X' - X)]

/-- **The jump of the distance (5.28)** from a fixed reference `(w, K)`: at most the changes of its three terms. -/
lemma distOpp_jump_le (S : Matrix σ σ ℝ) (𝒬 : Matrix σ σ ℂ) (τ : ℝ) (Δ vs : ℂ) (v v' w : σ → ℂ) (X X' K : Matrix σ σ ℂ) :
    distOpp S 𝒬 τ Δ vs v' X' w K ≤ distOpp S 𝒬 τ Δ vs v X w K +
      (ENNReal.ofReal ‖Matrix.diagonal (fun x => v' x - v x) * 𝒬‖ + ENNReal.ofReal ((τ + ‖Δ‖) * ‖X' - X‖) +
        relNorm (energyForm S τ ‖Δ‖)
          (centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredC S τ X (transformT 𝒬 τ Δ vs v))) := by
  have ha : ENNReal.ofReal ‖Matrix.diagonal (fun x => v' x - w x) * 𝒬‖ ≤
      ENNReal.ofReal ‖Matrix.diagonal (fun x => v x - w x) * 𝒬‖ +
        ENNReal.ofReal ‖Matrix.diagonal (fun x => v' x - v x) * 𝒬‖ := by
    have e : Matrix.diagonal (fun x => v' x - w x) * 𝒬 =
        Matrix.diagonal (fun x => v x - w x) * 𝒬 + Matrix.diagonal (fun x => v' x - v x) * 𝒬 := by
      rw [← Matrix.add_mul, Matrix.diagonal_add]
      congr 2
      funext x
      ring
    rw [e]
    exact (ENNReal.ofReal_le_ofReal (norm_add_le _ _)).trans (ENNReal.ofReal_add_le)
  have hb : ENNReal.ofReal ((τ + ‖Δ‖) * ‖X' - K‖) ≤
      ENNReal.ofReal ((τ + ‖Δ‖) * ‖X - K‖) + ENNReal.ofReal ((τ + ‖Δ‖) * ‖X' - X‖) := by
    refine le_trans ?_ ENNReal.ofReal_add_le
    rcases le_or_gt 0 (τ + ‖Δ‖) with hp | hn
    · refine ENNReal.ofReal_le_ofReal ?_
      have e : X' - K = (X - K) + (X' - X) := by abel
      rw [e, ← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hp
    · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hn.le (norm_nonneg _))]
      exact zero_le
  have hc : relNorm (energyForm S τ ‖Δ‖)
        (centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredC S τ K (transformT 𝒬 τ Δ vs w)) ≤
      relNorm (energyForm S τ ‖Δ‖)
          (centredC S τ X (transformT 𝒬 τ Δ vs v) - centredC S τ K (transformT 𝒬 τ Δ vs w)) +
        relNorm (energyForm S τ ‖Δ‖)
          (centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredC S τ X (transformT 𝒬 τ Δ vs v)) := by
    have e : centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredC S τ K (transformT 𝒬 τ Δ vs w) =
        (centredC S τ X (transformT 𝒬 τ Δ vs v) - centredC S τ K (transformT 𝒬 τ Δ vs w)) +
          (centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredC S τ X (transformT 𝒬 τ Δ vs v)) := by abel
    rw [e]
    exact QD.Lib.RelNorm.relNorm_add_le _ _ _
  simp only [distOpp, QD.Lib.Moment.matOpNorm_eq_norm]
  calc _ ≤ (ENNReal.ofReal ‖Matrix.diagonal (fun x => v x - w x) * 𝒬‖ +
          ENNReal.ofReal ‖Matrix.diagonal (fun x => v' x - v x) * 𝒬‖) +
        (ENNReal.ofReal ((τ + ‖Δ‖) * ‖X - K‖) + ENNReal.ofReal ((τ + ‖Δ‖) * ‖X' - X‖)) +
        (relNorm (energyForm S τ ‖Δ‖)
          (centredC S τ X (transformT 𝒬 τ Δ vs v) - centredC S τ K (transformT 𝒬 τ Δ vs w)) +
        relNorm (energyForm S τ ‖Δ‖)
          (centredC S τ X' (transformT 𝒬 τ Δ vs v') - centredC S τ X (transformT 𝒬 τ Δ vs v))) :=
        add_le_add (add_le_add ha hb) hc
    _ = _ := by ring

/-- **The trace term of the jump**: for `v = (g - ḡ)/(2i)` and the cell average `𝒬`, `‖diag(v' - v)𝒬‖ ≤ δ` when
`|g'ₓ - gₓ| ≤ δ` at every site. -/
lemma norm_diag_traceGap_sub_le {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ) {g g' : Λ → ℂ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hg : ∀ x, ‖g' x - g x‖ ≤ δ) :
    ‖Matrix.diagonal (fun x => traceGap g' (fun y => conj (g' y)) x - traceGap g (fun y => conj (g y)) x) *
      cellAverage 𝒢‖ ≤ δ := by
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (QD.Lib.PairBounds.norm_cellAverage_le 𝒢) (norm_nonneg _)).trans ?_
  rw [mul_one, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hδ).2 fun x => ?_
  have e : traceGap g' (fun y => conj (g' y)) x - traceGap g (fun y => conj (g y)) x =
      ((g' x - g x) - conj (g' x - g x)) / (2 * Complex.I) := by
    simp only [traceGap, map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  calc ‖(g' x - g x) - conj (g' x - g x)‖ ≤ ‖g' x - g x‖ + ‖conj (g' x - g x)‖ := norm_sub_le _ _
    _ = 2 * ‖g' x - g x‖ := by rw [Complex.norm_conj]; ring
    _ ≤ δ * 2 := by linarith [hg x]

end QD.M8Distances
