module

public import QD.Proofs.M8PersistClaim.TestsOk
public import QD.Proofs.M8PersistClaim.Clauses
public import QD.Lib.PersistShared2

/-!
# A failing strict test at a reached side is an exception of Proposition 8.11 (§13.5)

`PBad` is the exceptional event of Proposition 8.11 at one sample (a time `t ∈ [s_in, s_ex]` where the tests with factor
`3/4`
fail), for the data `g₀`, `G₀`, `H'`. `pbad_of_badTests`: if the strict tests fail at a reached side of a time in
`[s₀, s_fin]` for some `z_j` and `Ĥ` is continuous, then `PBad` holds at `z_j` for the comparison path. At a right side
`t ≤ s_ex` (step 4) and the tests with factor `3/4` would give the strict tests; at a left side at `s₀` the strict tests are
those of Lemma 13.4; at a left side at `t > s₀` the tests with factor `3/4` at the earlier times pass to the left limit.
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal

namespace QD.M8PersistClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The exceptional event of Proposition 8.11 at one sample: the tests with factor `3/4` fail at a time of
`[s_in, s_ex]`. -/
def PBad (c : Cond) (n : ℕ) (ℓin R μ : ℝ) (z : ℂ) (sIn sF : ℝ≥0) (qpol qstar : ℕ) (T : Finset ℝ≥0) (g0 : Λ → ℂ)
    (G0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ t : ℝ≥0, sIn ≤ t ∧ (t : ℝ) ≤ M4.exitTime sIn sF (QD.Lib.BranchRegularity.okAt false n ℓin R μ z.im
      (if 0 < z.im then scStieltjes z else mscBoundary z.re) z (walkMatrix c Λ) 0 sIn sF qpol qstar 0 []
      (qmaxP qstar T) g0 G0 H' (fun v => QD.Lib.BranchSel.branchSel (walkMatrix c Λ) v z (H' v))) ∧
    ¬ M4.JumpTests (3 / 4) (walkMatrix c Λ) g0 G0
      (shiftedResolvent (H' t) (walkMatrix c Λ) t z (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t z (H' t)))
      ℓin z.im t qpol qstar (qmaxP qstar T t)

/-- **A failing strict test at a reached side is an exception of Proposition 8.11.** -/
theorem pbad_of_badTests (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin R δ : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar n : ℕ}
    {Hh Y : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} (hL : 256 ≤ ℓin) (hLℓ : ℓin ≤ ℓ)
    (hF1 : M8.finTime ℓ < 1) (hqpol : 0 < qpol) (hR : 0 < R) (hδ : 0 < δ) (hε : 2 * μ < δ)
    (hE : ∀ j, (M8.param E ℓ j).re ^ 2 ≤ 4)
    (hlam : ∀ j, 1 / 2 + δ ≤ ‖(mscBoundary (M8.param E ℓ j).re * mscBoundary (M8.param E ℓ j).re)⁻¹ - 1 / 2‖)
    (hcont : Continuous Hh) (hHh : ∀ u, (Hh u).IsHermitian)
    (hYH : ∀ s, M8.IsCorrectionTime ℓ ℓin s → (Y s).IsHermitian)
    (hB : (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
      (M8.param E ℓ i) (g₀ i)) → BasicFrom (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar n R (Hh (M8.startTime ℓin)) g₀)
    (hIS : (∀ i ≤ M8.jFin ℓ ℓin, IsUpperSolution (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin)
      (M8.param E ℓ i) (g₀ i)) → M8.StopClausesAt (walkMatrix c Λ) 𝒬 E ℓ ℓin μ qpol qstar (Hh (M8.startTime ℓin)) g₀
        (M8.startTime ℓin) (Hh (M8.startTime ℓin)) (M8.qMax qstar (M8.correctionsFrom ℓ ℓin (M8.startTime ℓin))))
    {sIn sF : ℝ≥0} (hsIn : (sIn : ℝ) = M8.startTime ℓin) (hsFe : (sF : ℝ) = M8.finTime ℓ) {T : Finset ℝ≥0}
    (hT : ∀ u : ℝ≥0, u ∈ T ↔ M8.IsCorrectionTime ℓ ℓin u ∧ M8.startTime ℓin < u)
    (hbad : badTests (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ (M8.finTime ℓ)) :
    ∃ j ≤ M8.jFin ℓ ℓin, PBad c n ℓin R μ (M8.param E ℓ j) sIn sF qpol qstar T (g₀ j)
      (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
      (fun t => M8.comparisonPath ℓ ℓin Hh Y t) := by
  obtain ⟨t, ht0, htF, side, hRs, j, hj, g, hg, hng⟩ := hbad
  refine ⟨j, hj, ?_⟩
  have hRL : M8.IsReachedLeft (walkMatrix c Λ) 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hh Y g₀ t := by
    cases side
    · exact hRs
    · exact hRs.1
  have hup := hRL.2.1
  have hL1 : 1 ≤ ℓin := by linarith
  have hL0 : (0 : ℝ) < ℓin := by linarith
  have hℓ : 0 < ℓ := by linarith
  have hcge : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hs0 := QD.Lib.M8Stretch.startTime_nonneg hL1
  have ht1 : t < 1 := lt_of_le_of_lt htF hF1
  have hη : 0 < (M8.param E ℓ j).im := by rw [param_im]; exact QD.Lib.PersistShared2.eta_pos hℓ j
  have hh : 0 < heightLength (1 - t) (M8.param E ℓ j).im := QD.Lib.BranchRegularity.heightLength_pos (by linarith)
  have hHerm := QD.Lib.M8Stretch.isHermitian_comparisonPath hL1 hHh hYH
  have hUpos := fun x₀ ψ (hψ : M3.IsUnitVec ψ) => testU_pos (hHh (M8.startTime ℓin))
    (QD.Lib.Walk.walkMatrix_nonneg hcge hdeg) (by linarith [ht0]) (hup j hj) x₀ hψ
  have hok : ∀ u : ℝ, M8.startTime ℓin ≤ u → u < t → QD.Lib.BranchRegularity.okAt false n ℓin R μ (M8.param E ℓ j).im
      (if 0 < (M8.param E ℓ j).im then scStieltjes (M8.param E ℓ j) else mscBoundary (M8.param E ℓ j).re)
      (M8.param E ℓ j) (walkMatrix c Λ) 0 sIn sF qpol qstar 0 [] (qmaxP qstar T) (g₀ j)
      (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
      (fun v => M8.comparisonPath ℓ ℓin Hh Y v)
      (fun v => QD.Lib.BranchSel.branchSel (walkMatrix c Λ) v (M8.param E ℓ j) (M8.comparisonPath ℓ ℓin Hh Y v)) u :=
    fun u hu hut => okAt_of_reached hcge hdeg hM hℓ hs0 hF1.le hHerm (hB hup) hT (fun _ => rfl) hj hRL htF hu hut
  have hexit := le_exitTime (sIn := (sIn : ℝ)) (sFin := (sF : ℝ)) (by rw [hsFe]; exact htF)
    fun u hu hut => hok u (by rwa [← hsIn]) hut
  have et : ((t.toNNReal : ℝ≥0) : ℝ) = t := Real.coe_toNNReal _ (hs0.trans ht0)
  cases side
  · change IsUpperSolution (M8.comparisonPathLeft ℓ ℓin Hh Y t) _ _ _ _ at hg
    change ¬ M8.JumpTestsStrict (walkMatrix c Λ) (g₀ j) _ (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Y t)
      (walkMatrix c Λ) t (M8.param E ℓ j) g) ℓin (M8.param E ℓ j).im t qpol qstar
      (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t)) at hng
    have hHl := QD.Lib.M8Path.isHermitian_comparisonPathLeft hL1 hHh hYH t
    rcases ht0.eq_or_lt with heq | hlt
    · exfalso
      rw [← heq, QD.Lib.M8Path.comparisonPathLeft_startTime hL1 hLℓ] at hg hng
      obtain ⟨g', hg', -, -, -, -, htest, -, -⟩ := hIS hup j hj
      rw [QD.Lib.UpperUniqueHermitian.upperSolution_unique hM (hHh _) hcge hdeg hs0 (by linarith) hg' hg] at htest
      exact hng htest
    · by_contra hnot
      unfold PBad at hnot
      push Not at hnot
      have h2 := tendsto_coe_nhdsLT t.toNNReal
      rw [et] at h2
      have key := jumpTests_left hstab hc0 hc1 hbox hc hdeg hM (E := (M8.param E ℓ j).re) (η := (M8.param E ℓ j).im)
        (θ := 3 / 4) hR hη (hE j) hδ (hlam j) hε hqpol hL0 hT hs0 (t := t.toNNReal) (by rw [et]; exact hlt)
        (by rw [et]; exact ht1) ((tendsto_comparisonPath_left hL1 hcont t).comp h2) hHl
        (fun u hu hut => hok u hu ((NNReal.coe_lt_coe.2 hut).trans_eq et))
        (fun u hu hut => hnot u (by rw [← NNReal.coe_le_coe, hsIn]; exact hu)
          (((NNReal.coe_lt_coe.2 hut).trans_eq et).le.trans hexit))
      have key' : M4.JumpTests (3 / 4) (walkMatrix c Λ) (g₀ j)
          (shiftedResolvent (Hh (M8.startTime ℓin)) (walkMatrix c Λ) (M8.startTime ℓin) (M8.param E ℓ j) (g₀ j))
          (shiftedResolvent (M8.comparisonPathLeft ℓ ℓin Hh Y t) (walkMatrix c Λ) t (M8.param E ℓ j)
            (QD.Lib.BranchSel.branchSel (walkMatrix c Λ) t (M8.param E ℓ j) (M8.comparisonPathLeft ℓ ℓin Hh Y t)))
          ℓin (M8.param E ℓ j).im t qpol qstar (M8.qMax qstar (M8.correctionsFrom ℓ ℓin t)) := by
        rw [et] at key
        exact key
      rw [branchSel_of_upper hcge hdeg hM hHl (hs0.trans ht0) ht1.le hg] at key'
      exact hng (jumpTestsStrict_of_factor (by norm_num) hL0 hh hUpos key')
  · change IsUpperSolution (M8.comparisonPath ℓ ℓin Hh Y t) _ _ _ _ at hg
    change ¬ M8.JumpTestsStrict (walkMatrix c Λ) (g₀ j) _ (shiftedResolvent (M8.comparisonPath ℓ ℓin Hh Y t)
      (walkMatrix c Λ) t (M8.param E ℓ j) g) ℓin (M8.param E ℓ j).im t qpol qstar
      (M8.qMax qstar (M8.correctionsAfter ℓ ℓin t)) at hng
    have hq := qmaxP_eq_qMax hT qstar (t := t.toNNReal) (by rw [et]; exact ht0)
    rw [et] at hq
    refine ⟨t.toNNReal, by rw [← NNReal.coe_le_coe, hsIn, et]; exact ht0, by rw [et]; exact hexit, fun h34 => hng ?_⟩
    beta_reduce at h34
    rw [hq, et, branchSel_of_upper hcge hdeg hM (hHerm t) (hs0.trans ht0) ht1.le hg] at h34
    exact jumpTestsStrict_of_factor (by norm_num) hL0 hh hUpos h34

end QD.M8PersistClaim
