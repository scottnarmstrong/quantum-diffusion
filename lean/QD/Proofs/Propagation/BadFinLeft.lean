module

public import QD.Proofs.Propagation.BadFinBranch
public import QD.Proofs.Propagation.BadRight
public import QD.Proofs.Propagation.Jacobian
public import QD.Lib.ContinuationMap

/-!
# Proposition 11.1: the resolvent of the branch is continuous on the window, endpoint `s_fin = 1` included

proof of Proposition 11.1 (the branch extends through first contact by the implicit function theorem) and
  (Step 2 reads the resolvents on `[s_a, τ]`). The two-sided `continuousAt_res_path` asks `t < 1`, because a
real parameter needs `s < 1`; at `t = s_fin = 1` (`η > 0`) the window only needs continuity from the left. The canonical branch
is continuous within any set `A ⊆ [0, 1]` on which the input is Hermitian (`continuousWithinAt_branchOf_path`), and so is its
resolvent (`continuousWithinAt_res_path`): uniqueness (Proposition 5.1) is used only at the times of `A`. At a state of the set
of
the stop the hypotheses hold (`stop_branch_hyps`; the Jacobian by `jacobian_clause`, as in `clause_jacobian`), so along a path
in the stop set on `[s_J, σ]` the resolvent is continuous on `[s_a, σ]` (`continuousOn_resOf_stop`) and both Jacobians of
`noiseOK_resOf` are invertible (`jacobian_pair_stop`; at `Rᴴ` by `QD.Lib.ContinuationMap.isUnit_one_sub_conjTranspose`).
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The canonical branch is continuous within a set of times in `[0, 1]`** at a nondegenerate branch, along an input that
is continuous within the set and Hermitian on it. -/
theorem continuousWithinAt_branchOf_path (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {z : ℂ} {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ}
    (hH : ContinuousWithinAt H A t) (hHerm : ∀ u ∈ A, (H u).IsHermitian)
    (hb : M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
    (him : 0 < z.im → ∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
        (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) * cplx (walkMatrix c Λ)))) :
    ContinuousWithinAt (fun u => branchOf (walkMatrix c Λ) (H u) u z) A t := by
  obtain ⟨φ, hφc, hφ₀, hev⟩ := exists_branch_nhds hb him hjac
  have hp : ContinuousWithinAt (fun u : ℝ => ((u, Matrix.of.symm (H u)) : QD.Lib.TraceCalculus.State Λ M)) A t :=
    continuousWithinAt_id.prodMk hH
  have hgc : ContinuousWithinAt (fun u => φ (u, Matrix.of.symm (H u))) A t :=
    ContinuousAt.comp_continuousWithinAt (f := fun u : ℝ => ((u, Matrix.of.symm (H u)) : QD.Lib.TraceCalculus.State Λ M))
      hφc hp
  have hev' : ∀ᶠ u in 𝓝[A] t, M4.IsStabilityBranch (H u) (walkMatrix c Λ) u z (φ (u, Matrix.of.symm (H u))) :=
    hp.tendsto.eventually hev
  have hloc : ∀ᶠ u in 𝓝[A] t, branchOf (walkMatrix c Λ) (H u) u z = φ (u, Matrix.of.symm (H u)) := by
    filter_upwards [hev', self_mem_nhdsWithin] with u hu huA
    exact branchOf_eq hstab hc0 hc1 hbox hc hdeg hM (hHerm u huA) (hA huA).1 (hA huA).2 hu
  exact hgc.congr_of_eventuallyEq hloc hφ₀.symm

/-- **The resolvent of the canonical branch is continuous within a set of times in `[0, 1]`** at a nondegenerate branch. -/
theorem continuousWithinAt_res_path (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 0 < M) {z : ℂ} {A : Set ℝ} (hA : A ⊆ Set.Icc 0 1) {H : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ}
    (hH : ContinuousWithinAt H A t) (hHerm : ∀ u ∈ A, (H u).IsHermitian)
    (hb : M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
    (him : 0 < z.im → ∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im)
    (hjac : IsUnit (1 - ((1 - t : ℝ) : ℂ) •
      (twoRes (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z))
        (shiftedResolvent (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) * cplx (walkMatrix c Λ)))) :
    ContinuousWithinAt (fun u => resOf (walkMatrix c Λ) (H u) u z) A t := by
  have hg := continuousWithinAt_branchOf_path hstab hc0 hc1 hbox hc hdeg hM hA hH hHerm hb him hjac
  have hunit : IsUnit (shiftedArg (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z)) := by
    rcases hb with h | ⟨h0, h⟩
    · exact h.2.1.1
    · have e : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [h0])
      have := h.2.1.1
      rwa [e] at this
  have hq : ContinuousWithinAt (fun u => (H u, u, branchOf (walkMatrix c Λ) (H u) u z)) A t :=
    hH.prodMk (continuousWithinAt_id.prodMk hg)
  exact ContinuousAt.comp_continuousWithinAt (f := fun u => (H u, u, branchOf (walkMatrix c Λ) (H u) u z))
    (QD.Lib.BranchRegularity.continuousAt_shiftedResolvent (q := (H t, t, branchOf (walkMatrix c Λ) (H t) t z)) hunit) hq

variable {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}
  {R' ε₂ εd : ℝ} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- **The hypotheses of the continuity of the branch at a state of the set of the stop**: the branch, `Im g > 0` and the
invertible Jacobian (`jacobian_clause`, as in `clause_jacobian`). -/
theorem stop_branch_hyps [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {t : ℝ≥0} (hJt : sJ ≤ t) (htF : t ≤ sF)
    (hx : pathState sJ t H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢) {z : ℂ} (hz : z ∈ U) :
    M4.IsStabilityBranch (H t) (walkMatrix c Λ) t z (branchOf (walkMatrix c Λ) (H t) t z) ∧
      (∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resOf (walkMatrix c Λ) (H t) t z) (resOf (walkMatrix c Λ) (H t) t z) *
        cplx (walkMatrix c Λ))) := by
  have hH := (mem_stopSet_branchOf hy hst hM htF hx).1
  obtain ⟨hbr, hev⟩ := core_branchOf hy hst hM htF hx hz
  have hR2 : 0 < ((J ^ ν₀) ^ 2)⁻¹ := inv_pos.2 (pow_pos (lt_of_lt_of_le one_pos hst.one_le_R) 2)
  have him : ∀ x, 0 < (branchOf (walkMatrix c Λ) (H t) t z x).im := fun x => hR2.trans_le (hev.2.1 x).1
  have hs1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 htF).trans hst.sF_le_one
  have hzim := hst.im_eq z hz
  obtain ⟨hm, hmc⟩ := msc_bulk (z := z) Standing.max_abs_lt_two (hst.re_abs_le z hz) (hzim ▸ hst.eta_nonneg)
    (hzim ▸ hst.eta_le_one)
  have hlog := ceil_logb_card_le hst.cube hst.one_le_n hM hst.log_le_R
  have hτ := hst.one_sub_le (NNReal.coe_le_coe.2 hJt)
  have hsm : (1 - (t : ℝ)) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right hτ (inv_nonneg.2 (bulkC_pos B).le)
    linarith only [this, hsmall]
  obtain ⟨hu, -⟩ := jacobian_clause hy.inverse B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hH t.2 hs1
    hst.eta_nonneg (hst.pos_of_le (NNReal.coe_le_coe.2 htF)) hbr hst.one_le_R hε hev hm (bulkC_pos B) (bulkC_le B)
    hmc hlog hsm
  exact ⟨hbr, him, hu⟩

/-- **The resolvent of the branch is continuous on `[s_a, σ]`** along a path continuous there whose state is in the set of
the stop on `[s_J, σ]` (`σ ≤ s_fin`; at `σ = 1` only from the left). This is `hres` of `noiseOK_resOf`. -/
theorem continuousOn_resOf_stop [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {sa σ : ℝ≥0} (hJa : sJ ≤ sa) (hσF : σ ≤ sF)
    (hHc : ContinuousOn H (Set.Icc sa σ))
    (hF : ∀ u, sJ ≤ u → u ≤ σ → pathState sJ u H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢)
    {z : ℂ} (hz : z ∈ U) :
    ContinuousOn (fun t => resOf (walkMatrix c Λ) (H t) t z) (Set.Icc sa σ) := by
  set A : Set ℝ := Set.Icc (sa : ℝ) σ
  have hσ1 : (σ : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hσF).trans hst.sF_le_one
  have hA : A ⊆ Set.Icc 0 1 := fun r hr => ⟨sa.2.trans hr.1, hr.2.trans hσ1⟩
  have hmem : ∀ r ∈ A, sa ≤ r.toNNReal ∧ r.toNNReal ≤ σ := fun r hr => by
    have hr0 : 0 ≤ r := sa.2.trans hr.1
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal r hr0]; exact hr.2
  have hH' : ContinuousOn (fun r : ℝ => H r.toNNReal) A :=
    hHc.comp continuous_real_toNNReal.continuousOn fun r hr => hmem r hr
  have hF' : ∀ r ∈ A, pathState sJ r.toNNReal H ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 :=
    fun r hr => hF _ (hJa.trans (hmem r hr).1) (hmem r hr).2
  have hcont : ContinuousOn (fun r : ℝ => resOf (walkMatrix c Λ) (H r.toNNReal) r z) A := by
    intro r hr
    have hr0 : 0 ≤ r := (hA hr).1
    have hk := stop_branch_hyps hy hst hM hε hsmall (hJa.trans (hmem r hr).1) ((hmem r hr).2.trans hσF) (hF' r hr) hz
    rw [Real.coe_toNNReal r hr0] at hk
    exact continuousWithinAt_res_path (H := fun r : ℝ => H r.toNNReal) hy.stability B.hc0 B.hc1 hst.isBox hst.hc
      hst.hdeg hM hA (hH' r hr)
      (fun u hu => (mem_stopSet_branchOf hy hst hM ((hmem u hu).2.trans hσF) (hF' u hu)).1) hk.1 (fun _ => hk.2.1) hk.2.2
  have e : (fun t : ℝ≥0 => resOf (walkMatrix c Λ) (H t) t z) =
      (fun r : ℝ => resOf (walkMatrix c Λ) (H r.toNNReal) r z) ∘ (fun t : ℝ≥0 => (t : ℝ)) := by
    funext t
    simp only [Function.comp_apply, Real.toNNReal_coe]
  rw [e]
  exact hcont.comp NNReal.continuous_coe.continuousOn fun t ht => ⟨NNReal.coe_le_coe.2 ht.1, NNReal.coe_le_coe.2 ht.2⟩

end QD.Propagation
