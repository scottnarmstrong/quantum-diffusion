module

public import QD.Proofs.Propagation.AssembleTrack
public import QD.Proofs.Propagation.AssembleNoise
public import QD.Proofs.Propagation.BadFinContact
public import QD.Proofs.Propagation.BadStep2
public import QD.Proofs.Propagation.BadAssembleEvents
public import QD.Proofs.Propagation.BadAssembleSum
public import QD.Proofs.Propagation.BadNum
public import QD.Proofs.Propagation.CommonStop

/-!
# Proposition 11.1: the exceptional event

Outside an event of conditional probability at most `exp(-J^{0.00003})` given `ℱ_{s_J}`,
every path on the initial event is tracked up to `s_fin`. The event is the union of the null set of the regularization, the
event of Proposition 11.5 (with `B` = the paths off the patch set whose tests hold up to the common stop), the events of
Proposition 8.11 (one for each upper parameter, with a patched start) and the event of Lemma 11.2 for the path norms;
on its complement the common stop is `s_fin` (Steps 1-3, strict inequalities and continuity).

The stop is taken at the threshold `ε₂ = stopEps` (`AssembleStop.lean`), the damped moments along it come from
`exists_dampedFamily_common`, Step 2 from `step2_disp`, `σ = s_fin` from `sigma_eq_sF`, and the tracked estimates up to the
stop from `tracked_upto`; they pass to the threshold `εStop` (`Tracked.mono_eps`) and to the original input off the null set
(`tracked_congr`). The conditional bound is `bad_bound` with `failure_sum_le`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Propagation

open QD.Lib.RegularStop

/-- `M₀ ≥ 1`. -/
lemma one_le_mZero (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (further : List (ℕ × ℝ)) (ν₀ : ℝ) :
    1 ≤ mZero hy B qStar Cd q₀ further ν₀ :=
  le_rfl

/-- **The exceptional event.** -/
theorem exists_bad (hy : Hyps) (hward : QD.WardPairClaim.Stmt) (hm2c : QD.M2Continuation.Stmt) (B : Base) {qStar : ℕ}
    (hq0 : qStar0 hy B ≤ qStar)
    (hq : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar) {Cd : ℝ}
    (hCd0 : max (cd0 hy B qStar) (persistCfam hy B qStar) ≤ Cd) (hCd : 100 ≤ Cd)
    {q₀ : ℕ} (hq₀ : (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀) {further : List (ℕ × ℝ)}
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ cfam0 hy B qStar Cd F.1 ≤ F.2) {ν₀ : ℝ}
    (hν1 : ν₀ ≤ 10 ^ (-16 : ℝ)) {M : ℕ} (hM : mZero hy B qStar Cd q₀ further ν₀ ≤ M) {J : ℝ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} [Nonempty Λ] {c : Cond}
    {𝒢 : Finpartition Λ} {η : ℝ} {U : List ℂ} {sJ sF : ℝ≥0} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {μ : ℝ}
    (hμ : 0 < μ) (hμ0 : μ ≤ mu0 hy B qStar Cd) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF)
    (hrk : ∀ ω, IsRangeOne (H' sJ ω)) :
    ∃ Bad : Set Ω,
      (∀ A : Set Ω, MeasurableSet[ℱ sJ] A → P (A ∩ Bad) ≤ ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) * P A) ∧
      ∀ ω ∉ Bad, initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H' sJ ω) →
        Tracked c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) (εStop hy B qStar Cd) (εDist hy B qStar Cd) μ 𝒢 qStar Cd
          further (deltaFn hy B qStar Cd) (mOneFn hy B qStar Cd) sJ sF sF (fun t => H' t ω) := by
  classical
  set S := walkMatrix c Λ with hS
  have hM0 : 0 < M := by
    have := one_le_mZero hy B qStar Cd q₀ further ν₀
    exact_mod_cast (show (0 : ℝ) < M by linarith only [this, hM])
  have hJ1 : (1 : ℝ) ≤ J := by linarith only [hst.two_le]
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have hRR : J ^ ν₀ ≤ J ^ (10 ^ (-16 : ℝ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hν1
  have hJF : sJ ≤ sF := NNReal.coe_le_coe.1 (sJ_lt_sF hst).le
  have hCdp : 0 < Cd := by linarith only [hCd]
  have hfurp : ∀ F ∈ further, 0 < F.2 := fun F hF => hCdp.trans_le (hfur F hF).2.1
  -- the threshold and the set of the stop
  set ε₂ := stopEps hy B qStar Cd μ J with hε₂
  have hε0 : 0 < ε₂ := stopEps_pos hy B qStar Cd q₀ further ν₀ hJ hμ.le hμ0
  have hεS : ε₂ ≤ εStop hy B qStar Cd := stopEps_le hy B qStar Cd μ J
  have hsmall := small_stopEps (μ := μ) hy B qStar Cd q₀ further ν₀ hJ
  set F := stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) ε₂ (εDist hy B qStar Cd) sJ sF 𝒢 with hFdef
  have hFc : IsClosed F := isClosed_stop hy hst hM0 hεS
  -- the regularized input and the common stop
  obtain ⟨N, W', σ, hNm, hN0, hW', -, hH₂, hHeqN, hcont, hσ, hσJ, hσN, hσex, hσF⟩ :=
    exists_commonStop hy.augment hy.rightCont hy.exitStopping hW hJF hH hFc
  set H := regInput S W' H' sJ with hHdef
  have hH₀ : Measurable[filt₂ P ℱ sJ] (H' sJ) := hH.1.mono (le_filt₂ P ℱ sJ) le_rfl
  have hHm : ∀ t, sJ ≤ t → Measurable[filt₂ P ℱ t] (H t) := fun t ht => measurable_regInput hH₀ hW'.2.2.2.1 ht
  have hHerm : ∀ t ω, (H t ω).IsHermitian := isHermitian_regInput hH.2.1
  have hHeq : ∀ ω s t, H t ω = H s ω + ∑ ι : CubeDirection Λ M,
      ((W' ι.toLattice t ω - W' ι.toLattice s ω : ℝ) : ℂ) • direction S ι := fun ω s t => regInput_eq_from S W' H' sJ s t ω
  have hstart : ∀ ω, H sJ ω = H' sJ ω := fun ω => congrFun (regInput_start S W' H' sJ) ω
  have hlive : ∀ ω, sJ < σ ω → ∀ t, sJ ≤ t → t ≤ σ ω → pathState sJ t (fun u => H u ω) ∈ F := by
    intro ω hlt
    refine hσF ω (by_contra fun h => ?_)
    exact hlt.ne' (hσN ω (Or.inr h))
  obtain ⟨Y, hY⟩ := exists_dampedFamily_common hy hst hM0 hε0.le hsmall hW' hHm hHerm hcont hJF hσ
    (fun ω => (hσJ ω).2) hlive
  -- Step 2 and `σ = s_fin`, almost surely
  have hS2 := step2_disp hy hm2c hst hM0 hJ hε0 hεS (stopEps_le_two hy B qStar Cd μ J) hFc hW' hHm hHerm hHeq hcont hNm
    hN0 hσ hσJ hσN hσF hY
  have hfin := sigma_eq_sF hy hward hst hM0 hJ hμ.le hμ0 (dist_lt_stopEps hy B qStar Cd q₀ further ν₀ hJ hμ.le hμ0)
    (stopEps_le_three hy B qStar Cd μ J) hsmall hJF hFc hcont hHerm hσex hS2
  obtain ⟨V, hV, hVp⟩ := (hS2.and hfin).exists_mem
  have hV0 : P Vᶜ = 0 := mem_ae_iff.1 hV
  -- the events of Proposition 8.11, of the path norms and of Proposition 11.5
  obtain ⟨C, k, hC, hk, hJk, Ep, En, hEp, hEn, hside⟩ := side_events hy hq0 hq ((le_max_left _ _).trans hCd0) hCd hq₀
    hfur hJ hst hM0 hμ hμ0 hW' hH₂ hrk hε0 hεS
  have hq14 : (10 : ℝ) ^ (14 : ℕ) < qStar := by
    have e1 : (10 : ℝ) ^ (-6 : ℤ) = 1 / 1000000 := by norm_num
    have e2 : (10 : ℝ) ^ (14 : ℕ) = 100000000000000 := by norm_num
    have e3 : (10 : ℝ) ^ (8 : ℕ) = 100000000 := by norm_num
    rw [e1, e3] at hq
    rw [e2]
    linarith only [hq]
  set Ef := fcB c U η n J ν₀ (εStop hy B qStar Cd) (εDist hy B qStar Cd) 𝒢 sJ sF qStar Cd H σ ∩
    {ω | ¬ FCGood c U η J 𝒢 sJ sF H σ Y ω} with hEf
  obtain ⟨⟨z₀, hz₀⟩, hU2⟩ := length_params hst
  refine ⟨(N ∪ Vᶜ) ∪ Ef ∪ ⋃ z ∈ U, (Ep z ∪ En z), fun A hA => ?_, fun ω hω hI => ?_⟩
  · have hA₂ : MeasurableSet[filt₂ P ℱ sJ] A := le_filt₂ P ℱ sJ A hA
    have hn : (n : ℝ) ≤ Real.exp (J ^ ν₀) := by
      have h1 : (0 : ℝ) < n + M := by have := hst.one_le_n; positivity
      have h2 := (Real.log_le_iff_le_exp h1).1 hst.log_le_R
      have h3 : (0 : ℝ) ≤ M := M.cast_nonneg
      linarith only [h2, h3]
    refine bad_bound P hU2 Ep En (Real.exp_pos _).le (by positivity)
      (failure_sum_le hC hk hJk (big_of_jZero hy B qStar Cd q₀ further ν₀ hJ) (by exact_mod_cast hM0) hst.one_le_R
        n.cast_nonneg hn) (measure_union_null hN0 hV0) ?_ (fun z hz => hEp z hz A hA₂) (fun z hz => hEn z hz A hA₂)
    rw [hEf, ← Set.inter_assoc]
    exact fc_event hy hst hM0 ⟨hq14, hCd⟩ (fcJ0_le_jZero.trans hJ) hW' hH₂ (fun ω => by rw [hstart]; exact hrk ω) hσ
      hσJ (dampedFamily_fc hY) A hA₂
  · simp only [Set.mem_union, Set.mem_iUnion, not_or, exists_prop, not_exists, not_and] at hω
    obtain ⟨⟨⟨hωN, hωV⟩, hωEf⟩, hωE⟩ := hω
    have hωV' : ω ∈ V := by simpa using hωV
    have hI' : initAt S B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ ω) := by rw [hstart]; exact hI
    obtain ⟨hok, hnorm⟩ := hside ω hI
    have hnormω := hnorm z₀ hz₀ (hωE z₀ hz₀).2
    have hok' := fun z hz => hok z hz (hωE z hz).1
    have hst0 : state sJ H sJ ω ∈ F :=
      init_mem_stopEps (H := fun t => H t ω) hy hward hst hM0 hJF hJ hI' hμ.le hμ0 hRR (hnormω sJ le_rfl hJF)
    have hFω := hσF ω hst0
    have hgood : FCGood c U η J 𝒢 sJ sF H σ Y ω := by_contra fun h => hωEf
      ⟨mem_fcB hy hst hM0 hCdp hfurp hεS (hcont ω) (hσJ ω).1 (hσJ ω).2 hFω hok', h⟩
    have hd0 := fun z hz i => ((init_data hy hst hM0 hI').2 z hz).2.2.2.1 i
    have hTr := fun h => tracked_upto (δ := deltaFn hy B qStar Cd) (M₁ := mOneFn hy B qStar Cd) (μ := μ) hy hst hM0 hCdp
      hfurp hεS (hcont ω) (hσJ ω).1 (hσJ ω).2 hFω hok' hgood hnormω (And.left h) (And.right h)
    have hσsF : σ ω = sF := (hVp ω hωV').2 hωN hI' hst0 hgood hd0 hTr
    have hT := hTr ((hVp ω hωV').1 hωN hst0 hgood hd0)
    rw [hσsF] at hT
    exact tracked_congr (hT.mono_eps hR hεS) hJF fun t h1 h2 => (hHeqN ω hωN t h1 h2).symm

end QD.Propagation
