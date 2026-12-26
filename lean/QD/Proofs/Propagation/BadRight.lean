module

public import QD.Proofs.Propagation.TrackedFacts

/-!
# Proposition 11.1: the resolvent is right-continuous before the common stop

Source: ("Within each interval the maxima in the tests are continuous") and (the
common stop is not after the exit of Proposition 8.11). Along a continuous input whose state stays in the set of the stop on
`[s_J, σ]`, the branch at a time `u` is the one of Proposition 5.1, with the bounds of the evolution (`core_branchOf`), and
the
resolvent of the branch is right-continuous at every `t < σ` (`tendsto_res_right`): every sequence `u_k ↓ t` has a subsequence
along which the resolvents converge to the one of the branch at `t` (`QD.Lib.BranchRegularity.branch_limit_eq`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix NNReal

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0} {R R' ε₂ εd : ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- At a state of the set of the stop the canonical branch is a branch with the bounds of the evolution. -/
lemma core_branchOf (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {u : ℝ≥0} (hu : u ≤ sF)
    (hx : pathState sJ u H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) :
    M4.IsStabilityBranch (H u) (walkMatrix c Λ) u z (branchOf (walkMatrix c Λ) (H u) u z) ∧
      M4.EvolutionCore (walkMatrix c Λ) u η (mscOf z) n R ε₂ (resOf (walkMatrix c Λ) (H u) u z)
        (branchOf (walkMatrix c Λ) (H u) u z) := by
  obtain ⟨-, -, g, -, hg, -, hcore, -⟩ := mem_stopSet_branchOf hy hst hM hu hx
  have h := hcore z hz
  rw [hg z hz] at h
  exact h

/-- **Right-continuity of the resolvent of the branch before the stop.** -/
theorem tendsto_res_right (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {δ : ℝ}
    (hR : 0 < R) (hδ : 0 < δ) (hε : 2 * ε₂ < δ)
    (hU : ∀ z ∈ U, z.re ^ 2 ≤ 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary z.re * mscBoundary z.re)⁻¹ - 1 / 2‖)
    (hHc : Continuous H) {σ t : ℝ≥0} (hσF : σ ≤ sF) (hJt : sJ ≤ t) (htσ : t < σ)
    (hF : ∀ u, sJ ≤ u → u ≤ σ → pathState sJ u H ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢)
    {z : ℂ} (hz : z ∈ U) :
    Tendsto (fun u : ℝ => resOf (walkMatrix c Λ) (H u.toNNReal) u z) (𝓝[>] (t : ℝ))
      (𝓝 (resOf (walkMatrix c Λ) (H t) t z)) := by
  set S := walkMatrix c Λ
  have hz' : z = ⟨z.re, η⟩ := Complex.ext rfl (hst.im_eq z hz)
  obtain ⟨hE, hlam⟩ := hU z hz
  have hm : η = 0 → mscOf z = mscBoundary z.re := fun h0 => by
    simp only [mscOf, hst.im_eq z hz, h0, lt_irrefl, ite_false]
  have htF : t ≤ sF := htσ.le.trans hσF
  have hHt : (H t).IsHermitian := (mem_stopSet_branchOf hy hst hM htF (hF t hJt htσ.le)).1
  have ht1 : η = 0 → (t : ℝ) < 1 := fun h0 =>
    (NNReal.coe_le_coe.2 htF).trans_lt (hst.sF_lt_one h0)
  have hσ1 : (σ : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hσF).trans hst.sF_le_one
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  have hev : ∀ᶠ k in atTop, (t : ℝ) < ns k ∧ ns k < σ := by
    have h1 := tendsto_nhdsWithin_iff.1 hns
    filter_upwards [h1.2, h1.1.eventually (gt_mem_nhds (NNReal.coe_lt_coe.2 htσ))] with k hk1 hk2
    exact ⟨hk1, hk2⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  set q : ℕ → ℝ := fun k => ns (k + N)
  have hq : ∀ k, (t : ℝ) < q k ∧ q k < σ := fun k => hN (k + N) (Nat.le_add_left N k)
  have hq0 : ∀ k, 0 ≤ q k := fun k => (NNReal.coe_nonneg t).trans (hq k).1.le
  have hqt : Tendsto q atTop (𝓝 (t : ℝ)) :=
    (tendsto_nhdsWithin_iff.1 hns).1.comp (tendsto_add_atTop_nat N)
  have hcore : ∀ k, M4.IsStabilityBranch (H (q k).toNNReal) S (q k) z (branchOf S (H (q k).toNNReal) (q k) z) ∧
      M4.EvolutionCore S (q k) η (mscOf z) n R ε₂ (resOf S (H (q k).toNNReal) (q k) z)
        (branchOf S (H (q k).toNNReal) (q k) z) := by
    intro k
    have hu1 : sJ ≤ (q k).toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hq0 k)]
      exact (NNReal.coe_le_coe.2 hJt).trans (hq k).1.le
    have hu2 : (q k).toNNReal ≤ σ := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hq0 k)]
      exact (hq k).2.le
    have h := core_branchOf hy hst hM (hu2.trans hσF) (hF _ hu1 hu2) hz
    rwa [Real.coe_toNNReal _ (hq0 k)] at h
  have hHq : Tendsto (fun k => H (q k).toNNReal) atTop (𝓝 (H t)) := by
    have : Tendsto (fun k => (q k).toNNReal) atTop (𝓝 t) := by
      have := (continuous_real_toNNReal.tendsto (t : ℝ)).comp hqt
      rwa [Real.toNNReal_coe] at this
    exact (hHc.tendsto t).comp this
  rw [hz'] at hcore hm ⊢
  obtain ⟨-, φ, hφ, -, hG⟩ := branch_limit_eq hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hR
    hst.eta_nonneg hE hδ hlam hε hm hqt
    (fun k => ⟨hq0 k, (hq k).2.le.trans hσ1⟩) ht1 hHq hHt (branchOf_spec (S := S))
    (fun k => (hcore k).1) (fun k => (hcore k).2)
  exact ⟨fun k => φ k + N, hG⟩

end QD.Propagation
