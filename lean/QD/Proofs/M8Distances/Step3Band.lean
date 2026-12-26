module

public import QD.Proofs.M8Distances.Band
public import QD.Proofs.M8Distances.Localize
public import QD.Proofs.M8Distances.SegBand
public import QD.Lib.BranchRegularity.Thresholds

/-!
# Lemma 13.8, Step 3: the band clause of the stop of Step 3

(13.19) holds at every unstopped side (`Band.band_of_stopClauses`). The stop of Step 3 (`Step3StopQ.stopQ`) carries it as
a closed clause, so that the band approximations required by Lemma 7.10 hold at every time up to the stop and for every
sample (the far coefficient hypotheses of `circLoc_tail` are quantified over all `ω`).

* `BandClause L q u G`: for `u < 1`, both `G` and `G^*` have `‖Z_{xy}‖ ≤ L^{-10⁻⁸q}` at every pair with a coordinate difference
  `|xᵢ - yᵢ| > h̃L^{3·10⁻⁸}`, `h̃ = (1 - u)^{-1/2}` (the time `u = 1` is excluded, where `h̃` is not defined).
* `bandClause_of_tendsto`: the clause passes to limits (strict inequality in the threshold, continuity of `h̃` at `u < 1`).
* `bandClause_of_tests`: the jump tests at order `q eᵢ` (`q` tested) give the clause (`Band.band_of_test`).
* `bandApprox_of_bandClause`: the band approximations `M3.HasBlockSumBandApprox b' (|Λ|L^{-10⁻⁸q})` of `G` and `G^*` for every
  `b' ≥ h̃L^{3·10⁻⁸}` (`Localize.hasBlockSumBandApprox_of_coord`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The band clause of the stop** ((13.19) at time `u < 1`, for `G` and `G^*`). -/
def BandClause (L : ℝ) (q : ℕ) (u : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  u < 1 → ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
    heightLength (1 - u) 0 * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| → ‖block G' x y‖ ≤ L ^ (-(1 / 10 ^ 8 : ℝ) * q)

/-- Blocks pass to limits of matrices. -/
lemma tendsto_norm_block {Zk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : Tendsto Zk atTop (𝓝 Z)) (x y : Λ) : Tendsto (fun k => ‖block (Zk k) x y‖) atTop (𝓝 ‖block Z x y‖) := by
  refine (continuous_norm.tendsto _).comp ?_
  refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
  exact ((continuous_apply (y, b)).tendsto _).comp (((continuous_apply (x, a)).tendsto _).comp h)

/-- **The band clause is closed.** -/
lemma bandClause_of_tendsto {L : ℝ} {q : ℕ} {uk : ℕ → ℝ} {u : ℝ} {Gk : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hu : Tendsto uk atTop (𝓝 u)) (hG : Tendsto Gk atTop (𝓝 G))
    (h : ∀ k, BandClause L q (uk k) (Gk k)) : BandClause L q u G := by
  intro hu1 G' hG' i x y hfar
  have hpos : 0 < 1 - u + 0 := by linarith
  have hh : Tendsto (fun k => heightLength (1 - uk k) 0 * L ^ (3 / 10 ^ 8 : ℝ)) atTop
      (𝓝 (heightLength (1 - u) 0 * L ^ (3 / 10 ^ 8 : ℝ))) :=
    ((QD.Lib.BranchRegularity.continuousAt_heightLength hpos).tendsto.comp hu).mul_const _
  have ev : ∀ᶠ k in atTop, uk k < 1 ∧ heightLength (1 - uk k) 0 * L ^ (3 / 10 ^ 8 : ℝ) < |((x.1 i - y.1 i : ℤ) : ℝ)| :=
    (hu.eventually (gt_mem_nhds hu1)).and (hh.eventually (gt_mem_nhds hfar))
  rcases hG' with rfl | hG'
  · refine le_of_tendsto (tendsto_norm_block hG x y) ?_
    filter_upwards [ev] with k hk
    exact h k hk.1 _ (Set.mem_insert _ _) i x y hk.2
  · rw [Set.mem_singleton_iff.1 hG', norm_block_conjTranspose]
    refine le_of_tendsto (tendsto_norm_block hG y x) ?_
    filter_upwards [ev] with k hk
    have e := h k hk.1 _ (Set.mem_insert_of_mem _ rfl) i x y hk.2
    rwa [norm_block_conjTranspose] at e

/-- **The jump tests give the band clause**: if the block tests at order `q eᵢ` hold with threshold `≤ 1` for `G` and `G^*`
at every coordinate, the band clause holds (`L ≥ 1`). -/
lemma bandClause_of_tests {L b : ℝ} {q : ℕ} {u : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hL : 1 ≤ L) (hb : b ≤ 1)
    (htest : u < 1 → ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)), ∀ (i : Fin 3) (x y : Λ),
      ‖block (orbDisplaceNorm (QD.M3.jumpDenominators L (heightLength (1 - u) 0) q) (Pi.single i q) G') x y‖ < b) :
    BandClause L q u G := fun hu G' hG' i x y hfar =>
  band_of_test hL (QD.Lib.BranchRegularity.heightLength_pos (by linarith)) hb i (htest hu G' hG' i x y) hfar

/-- **Band approximations from the band clause** (the hypothesis `M3.HasBlockSumBandApprox` of Lemma 7.10), for every
width `b' ≥ h̃L^{3·10⁻⁸}`. -/
lemma bandApprox_of_bandClause {L b' : ℝ} {q : ℕ} {u : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hL : 0 ≤ L)
    (hcl : BandClause L q u G) (hu : u < 1) (hb' : heightLength (1 - u) 0 * L ^ (3 / 10 ^ 8 : ℝ) ≤ b') :
    ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
      M3.HasBlockSumBandApprox b' (Fintype.card Λ * L ^ (-(1 / 10 ^ 8 : ℝ) * q)) G' := fun G' hG' =>
  hasBlockSumBandApprox_of_coord (Real.rpow_nonneg hL _) fun i x y hxy =>
    hcl hu G' hG' i x y (hb'.trans_lt hxy)

end QD.M8Distances
