module

public import QD.Proofs.Persist.PieceGen
public import QD.Proofs.Persist.Setup

/-!
# Persistence: one test on one piece up to the exit time, abstract in the test

Proposition 8.11, Definition 8.10 and the proof of Proposition 8.11 (Steps 2 and 4). `QD.Persist.piece_gen`
instantiated under `QD.Persist.Setup` as `QD.Persist.piece_inst` instantiates `QD.Persist.piece_bound`: the filtration
`ℱ.rightCont`, the stopping time of `QD.Persist.exists_isStoppingTime_exit`, `ok` of the statement, the exit time. The test
enters only through the hypothesis `QD.Persist.ChainBound` (for `ℱ.rightCont`, needed only if some path has the bounds at `a`);
the drift and bracket conditions are needed at the times of the piece where the bounds hold.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity QD.Lib.BranchMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {cstar a₀ b₀ : ℝ} {n : ℕ} {c : Cond} {E η : ℝ} {cont : Bool}
  {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {T : Finset ℝ≥0}
  {qmax : ℝ≥0 → ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
  {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}

/-- **One test on one piece, up to the exit time of the statement, abstract in the test.** -/
theorem Setup.piece_gen (hS : Setup cstar a₀ b₀ n c E η cont L R ε₂ δ J s₀ sIn sFin qpol qstar qmaxIn Cd further T qmax
      P ℱ W H₀ g₀ H' Hpre g gpre)
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    {A : Set Ω} {K : ℝ≥0∞} {X : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Ω → ℝ} {Bd : ℝ≥0 → Ω → ℝ}
    {Dr Va : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop} :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    ((∃ ωo, ok ωo a) → ChainBound P ℱ.rightCont W S z a b A K X Bd Dr Va) →
    (∀ ω (s : ℝ≥0), a < s → s < b → ok ω s → Dr s ω (G s ω)) →
    (∀ ω (s : ℝ≥0), a ≤ s → s < b → ok ω s → Va s ω (G s ω)) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        X (G a ω) ω + Bd t ω < X (Gpc t ω) ω}) ≤ K * P A := by
  classical
  intro S z G Gpc ok hchain hD hB
  have hM0 : 0 < M := hS.hM
  have hE2 : E ^ 2 ≤ 4 := by nlinarith [hS.hE.1, hS.hE.2, hS.ha₀, hS.hb₀]
  have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith [hS.hlam, hS.hδ]
  have hWc : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hS.hW.2.1 ι.toLattice).cont
  obtain ⟨σ, hσs, hσ⟩ := exists_isStoppingTime_exit hS.hstab hS.hc0 hS.hc1 hS.hbox hS.hc hS.hdeg hM0 hS.hR hS.hη hE2
    hS.hδ hS.hlam hS.hε hS.hL hS.hcont hS.hjump hS.hsIF hS.hsF1 hS.hsFη hS.hs₀ hS.hH₀m hS.hH₀ hS.hg₀ hS.hpath hWc hS.hg
  have hsIF' : (sIn : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hS.hsIF
  have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
  have haF : (a : ℝ) ≤ sFin := NNReal.coe_le_coe.2 (hab.le.trans hb)
  have hsEx : ∀ ω, (sIn : ℝ) ≤ M4.exitTime sIn sFin (ok ω) := fun ω => QD.Lib.RegularStop.le_exitTime_self hsIF'
  have hokEx : ∀ ω (u : ℝ), (sIn : ℝ) ≤ u → u < M4.exitTime sIn sFin (ok ω) → ok ω u :=
    fun ω u h1 h2 => QD.Lib.RegularStop.ok_of_lt_exitTime h1 h2
  have hnot : ∀ ω, ¬ ok ω a → M4.exitTime sIn sFin (ok ω) ≤ a := fun ω hn => exitTime_le_of_not_ok ha' haF hn
  have hokLive : ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t → LiveOK S z (H' t ω) t (g t ω) :=
    fun ω t h1 h2 hok => liveOK_of_okAt hok fun hbr hcore =>
      hS.hunit t _ _ h1 h2 ((hS.hpath.2.1 t h1 h2).2 ω) hbr hcore
  have hleft : ∀ ω (t : ℝ≥0) (Hl : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gl : Λ → ℂ), sIn < t → t ≤ sFin →
      Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 Hl) →
      ((∃ g', M4.IsStabilityBranch Hl S t z g') → M4.IsStabilityBranch Hl S t z gl) →
      (∀ᶠ u : ℝ≥0 in 𝓝[<] t, ok ω u) → LiveOK S z Hl t gl := by
    intro ω t Hl gl h1 h2 hH hgl hev
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨sIn, h1⟩
    have hevH : ∀ᶠ u in 𝓝[<] t, (H' u ω).IsHermitian := by
      filter_upwards [Ioo_mem_nhdsLT h1] with u hu
      exact (hS.hpath.2.1 u hu.1.le (hu.2.le.trans h2)).2 ω
    have hHerm : Hl.IsHermitian :=
      (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).mem_of_tendsto hH hevH
    have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 h2).trans hS.hsF1
    exact liveOK_of_left hS.hstab hS.hc0 hS.hc1 hS.hbox hS.hc hS.hdeg hM0 hS.hR hS.hη hE2 hS.hδ hS.hlam hS.hε
      (hS.hsIn0.trans h1) ht1 (fun h0 => (NNReal.coe_le_coe.2 h2).trans_lt (hS.hsFη h0)) hH hHerm hgl hev
      (hS.hunit t Hl gl h1.le h2 hHerm)
  have hokm : MeasurableSet[ℱ.rightCont a] {ω | ok ω a} := by
    have hq1 : (a : ℝ) ≤ 1 := haF.trans hS.hsF1
    have h := (measurableSet_not_okAt hS.hstab hS.hc0 hS.hc1 hS.hbox hS.hc hS.hdeg hM0 (cont := cont) (n := n)
      (L := L) (R := R) (ε₂ := ε₂) (J := J) (sIn := sIn) (sFin := sFin) (qpol := qpol) (qstar := qstar) (Cd := Cd)
      (further := further) (qmax := qmax) hS.hη hE2 hlam' hS.hcont (fun h => ⟨(hS.hjump h).1, (hS.hjump h).2.1⟩) hq1
      (fun h => haF.trans_lt (hS.hsFη h)) (fun h => haF.trans_lt (NNReal.coe_lt_coe.2 (hS.hjump h).2.2.1)) hS.hs₀
      (hS.hH₀m.mono (ℱ.mono ha) le_rfl) hS.hH₀ hS.hg₀ (hS.hpath.2.1 a ha (hab.le.trans hb)).1
      (hS.hpath.2.1 a ha (hab.le.trans hb)).2 (hS.hg a)).compl
    simp only [Set.compl_ofPred, not_not] at h
    exact ℱ.le_rightCont a _ h
  have hW' : IsBrownianFamily P ℱ.rightCont W := hS.hBRC Ω mΩ P ℱ _ W hS.hW
  have key := QD.Persist.piece_gen (ok := ok) (sEx := fun ω => M4.exitTime sIn sFin (ok ω)) (z := z) hW' hσs hS.hpath.2.2 hS.hpre
    hσ hsEx hokEx hokLive hleft hS.hg hS.hgpre ha hab hb hT hnot hokm
    (((hS.hpath.2.1 a ha (hab.le.trans hb)).1).mono (ℱ.le_rightCont a) le_rfl)
    (hS.hpath.2.1 a ha (hab.le.trans hb)).2 hchain ?_ ?_
  · refine le_trans (measure_mono_ae ?_) key
    filter_upwards [hσ] with ω hσω
    rintro ⟨hωA, t, h1, h2, h3, hbad⟩
    refine ⟨hωA, t, h1, h2, ?_, hbad⟩
    rw [hσω, WithTop.coe_le_coe, ← Real.toNNReal_coe (r := t)]
    exact Real.toNNReal_le_toNNReal h3
  · filter_upwards [hσ] with ω hσω s h1 h2 h3
    refine hD ω s h1 h2 (hokEx ω s (ha'.trans (NNReal.coe_le_coe.2 h1.le)) ?_)
    rw [hσω, WithTop.coe_lt_coe, ← Real.toNNReal_coe (r := s)] at h3
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg s.2).1 h3
  · filter_upwards [hσ] with ω hσω s h1 h2 h3
    refine hB ω s h1 h2 (hokEx ω s (ha'.trans (NNReal.coe_le_coe.2 h1)) ?_)
    rw [hσω, WithTop.coe_lt_coe, ← Real.toNNReal_coe (r := s)] at h3
    exact (Real.toNNReal_lt_toNNReal_iff_of_nonneg s.2).1 h3

end QD.Persist
