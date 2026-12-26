module

public import QD.Proofs.Persist.PieceBound
public import QD.Proofs.Persist.ExitStop
public import QD.Statements.Background.BrownianRightCont

/-!
# Persistence: `piece_bound` for the exit time of the statement

Proposition 8.11, Definition 8.10 and the proof of Proposition 8.11 (Steps 2 and 4). `QD.Persist.piece_bound`
with its abstract data instantiated: the filtration `ℱ.rightCont` (`BrownianRightCont`), the stopping time of
`QD.Persist.exists_isStoppingTime_exit`, `ok` = `QD.Lib.BranchRegularity.okAt` of the statement, `s_ex` = its exit time; the live
condition from `QD.Persist.liveOK_of_okAt` and `QD.Persist.liveOK_of_left`, with the invertibility `hunit` (`M4InputsClaim`). The
drift and the bracket of the test are needed only at the times `s` of the piece at which the bounds hold, and the event is read
with `t ≤ s_ex`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Matrix NNReal ENNReal

namespace QD.Persist

open QD.Lib.BranchRegularity QD.Lib.BranchMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One smooth test on one piece, up to the exit time of the statement.** -/
theorem piece_inst (hstab : QD.Stability.Stmt) (hM2 : QD.M2Ito.Stmt) (hIto : QD.ItoFormula.Stmt)
    (hMax : QD.M2Maximal.Stmt) (hEx : QD.ItoIntegralExists.Stmt) (hBRC : QD.BrownianRightCont.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a₀ b₀ : ℝ}
    (ha₀ : -2 < a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E η : ℝ} (hE : E ∈ Icc a₀ b₀)
    (hη : 0 ≤ η) (hη1 : η ≤ 1)
    {cont : Bool} {L R ε₂ δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ}
    (hR : 0 < R) (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    (hL : 1 < L) (hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2)
    (hjump : cont = false → 0 < L ∧ 0 < qpol ∧ sFin < 1 ∧ ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card)
    (hsIn0 : 0 < sIn) (hsIF : sIn ≤ sFin) (hsF1 : (sFin : ℝ) ≤ 1) (hsFη : η = 0 → (sFin : ℝ) < 1)
    (hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
    {H' Hpre : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g gpre : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀m : Measurable[ℱ sIn] H₀) (hH₀ : ∀ ω, (H₀ ω).IsHermitian)
    (hg₀ : ∀ ω, M4.IsStabilityBranch (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω))
    (hpath : M4.IsInputPath ℱ (walkMatrix c Λ) W H' sIn sFin T)
    (hg : ∀ t ω, (∃ g', M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))
    (hpre : ∀ᵐ ω ∂P, ∀ t ∈ T, Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 (Hpre t ω)))
    (hgpre : ∀ t ∈ T, ∀ ω, (∃ g', M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch (Hpre t ω) (walkMatrix c Λ) t ⟨E, η⟩ (gpre t ω))
    (hunit : ∀ (t : ℝ≥0) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gg : Λ → ℂ), sIn ≤ t → t ≤ sFin → H.IsHermitian →
      M4.IsStabilityBranch H (walkMatrix c Λ) t ⟨E, η⟩ gg →
      M4.EvolutionCore (walkMatrix c Λ) t η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) n R ε₂
        (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ gg) gg →
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ gg)
        (shiftedResolvent H (walkMatrix c Λ) t ⟨E, η⟩ gg) * cplx (walkMatrix c Λ))))
    {a b : ℝ≥0} (ha : sIn ≤ a) (hab : a < b) (hb : b ≤ sFin) (hT : ∀ u ∈ T, ¬ (a < u ∧ u < b))
    (adj : Bool) {Pm : Type} [NormedAddCommGroup Pm] [NormedSpace ℝ Pm] [FiniteDimensional ℝ Pm]
    {φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × Pm → ℝ} (hφ : ContDiff ℝ 2 φ) {p : Ω → Pm}
    (hp : @StronglyMeasurable _ _ _ (ℱ.rightCont a) p)
    {cn : Ω → ℝ} (hcn : Measurable[ℱ.rightCont a] cn) (hcn0 : ∀ ω, 0 < cn ω) {A : Set Ω}
    (hA : MeasurableSet[ℱ.rightCont a] A) {ξ r e v : ℝ → ℝ} {cf V x : ℝ} (hcf : 0 ≤ cf) (hV0 : 0 < V) (hx0 : 0 < x)
    (hx : 16 * V ≤ x ^ 2) :
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gpc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => by
      classical exact if t = b ∧ b ∈ T then shiftedResolvent (Hpre b ω) S b z (gpre b ω) else G t ω
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes z else mscBoundary E) z S J
      sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω)) (fun t => H' t ω)
      (fun t => g t ω) t
    ((∃ ωo, ok ωo a) → (∀ t ∈ Icc (a : ℝ) b, 0 < ξ t) ∧ (∀ t ∈ Icc (a : ℝ) b, 0 ≤ r t) ∧
      ContinuousOn r (Icc (a : ℝ) b) ∧
      (∀ t₁ t₂, (a : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ b → ∫ t in t₁..t₂, r t ≤ Real.log (ξ t₂) - Real.log (ξ t₁)) ∧
      IntervalIntegrable e volume a b ∧ IntervalIntegrable v volume a b ∧ (∀ s ∈ Icc (a : ℝ) b, 0 ≤ v s) ∧
      ∫ s in (a : ℝ)..b, v s ≤ V) →
    (∀ ω (s : ℝ≥0), a < s → s < b → ok ω s →
      fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventDrift S s (G s ω))) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ fun Z => φ (Z, p ω)) (oriL adj (G s ω))
            (oriL adj (resolventNoise S s (G s ω) ι)) (oriL adj (resolventNoise S s (G s ω) ι)) ≤
        cn ω * ξ s * (cf * r s + e s)) →
    (∀ ω (s : ℝ≥0), a ≤ s → s < b → ok ω s →
      ∑ ι, fderiv ℝ (fun Z => φ (Z, p ω)) (oriL adj (G s ω)) (oriL adj (resolventNoise S s (G s ω) ι)) ^ 2 ≤
        (cn ω * ξ s) ^ 2 * v s) →
    P (A ∩ {ω | ∃ t : ℝ≥0, a < t ∧ t ≤ b ∧ (t : ℝ) ≤ M4.exitTime sIn sFin (ok ω) ∧
        φ (oriL adj (G a ω), p ω) + cf * (cn ω * ξ t - cn ω * ξ a) + cn ω * ξ t * (∫ s in (a : ℝ)..t, max (e s) 0) +
          2 * x * (cn ω * ξ t) < φ (oriL adj (Gpc t ω), p ω)}) ≤
      ENNReal.ofReal (2 * Real.exp (-(x ^ 2 / (16 * V)))) * P A := by
  classical
  intro S z G Gpc ok hdet hD hB
  have hM0 : 0 < M := hM
  have hE2 : E ^ 2 ≤ 4 := by nlinarith [hE.1, hE.2]
  have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith
  have hWc : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hW.2.1 ι.toLattice).cont
  obtain ⟨σ, hσs, hσ⟩ := exists_isStoppingTime_exit hstab hc0 hc1 hbox hc hdeg hM0 hR hη hE2 hδ hlam hε hL hcont hjump
    hsIF hsF1 hsFη hs₀ hH₀m hH₀ hg₀ hpath hWc hg
  have hsIF' : (sIn : ℝ) ≤ sFin := NNReal.coe_le_coe.2 hsIF
  have ha' : (sIn : ℝ) ≤ a := NNReal.coe_le_coe.2 ha
  have haF : (a : ℝ) ≤ sFin := NNReal.coe_le_coe.2 (hab.le.trans hb)
  have hsEx : ∀ ω, (sIn : ℝ) ≤ M4.exitTime sIn sFin (ok ω) := fun ω => QD.Lib.RegularStop.le_exitTime_self hsIF'
  have hokEx : ∀ ω (u : ℝ), (sIn : ℝ) ≤ u → u < M4.exitTime sIn sFin (ok ω) → ok ω u :=
    fun ω u h1 h2 => QD.Lib.RegularStop.ok_of_lt_exitTime h1 h2
  have hnot : ∀ ω, ¬ ok ω a → M4.exitTime sIn sFin (ok ω) ≤ a := fun ω hn => exitTime_le_of_not_ok ha' haF hn
  have hokLive : ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin → ok ω t → LiveOK S z (H' t ω) t (g t ω) :=
    fun ω t h1 h2 hok => liveOK_of_okAt hok fun hbr hcore => hunit t _ _ h1 h2 ((hpath.2.1 t h1 h2).2 ω) hbr hcore
  have hleft : ∀ ω (t : ℝ≥0) (Hl : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (gl : Λ → ℂ), sIn < t → t ≤ sFin →
      Tendsto (fun u => H' u ω) (𝓝[<] t) (𝓝 Hl) →
      ((∃ g', M4.IsStabilityBranch Hl S t z g') → M4.IsStabilityBranch Hl S t z gl) →
      (∀ᶠ u : ℝ≥0 in 𝓝[<] t, ok ω u) → LiveOK S z Hl t gl := by
    intro ω t Hl gl h1 h2 hH hgl hev
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨sIn, h1⟩
    have hevH : ∀ᶠ u in 𝓝[<] t, (H' u ω).IsHermitian := by
      filter_upwards [Ioo_mem_nhdsLT h1] with u hu
      exact (hpath.2.1 u hu.1.le (hu.2.le.trans h2)).2 ω
    have hHerm : Hl.IsHermitian :=
      (isClosed_eq continuous_id.matrix_conjTranspose continuous_id).mem_of_tendsto hH hevH
    have ht1 : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 h2).trans hsF1
    exact liveOK_of_left hstab hc0 hc1 hbox hc hdeg hM0 hR hη hE2 hδ hlam hε (hsIn0.trans h1) ht1
      (fun h0 => (NNReal.coe_le_coe.2 h2).trans_lt (hsFη h0)) hH hHerm hgl hev
      (hunit t Hl gl h1.le h2 hHerm)
  have hokm : MeasurableSet[ℱ.rightCont a] {ω | ok ω a} := by
    have hq1 : (a : ℝ) ≤ 1 := haF.trans hsF1
    have h := (measurableSet_not_okAt hstab hc0 hc1 hbox hc hdeg hM0 (cont := cont) (n := n) (L := L) (R := R)
      (ε₂ := ε₂) (J := J) (sIn := sIn) (sFin := sFin) (qpol := qpol) (qstar := qstar) (Cd := Cd) (further := further)
      (qmax := qmax) hη hE2 hlam' hcont (fun h => ⟨(hjump h).1, (hjump h).2.1⟩) hq1
      (fun h => haF.trans_lt (hsFη h)) (fun h => haF.trans_lt (NNReal.coe_lt_coe.2 (hjump h).2.2.1)) hs₀
      (hH₀m.mono (ℱ.mono ha) le_rfl) hH₀ hg₀ (hpath.2.1 a ha (hab.le.trans hb)).1 (hpath.2.1 a ha (hab.le.trans hb)).2
      (hg a)).compl
    simp only [Set.compl_ofPred, not_not] at h
    exact ℱ.le_rightCont a _ h
  by_cases hgood : ∃ ωo, ok ωo a
  swap
  · -- no path satisfies the bounds at `a`: the event is empty
    refine le_trans (measure_mono fun ω hω => ?_) (by simp : P ∅ ≤ _)
    obtain ⟨-, t, h1, -, h3, -⟩ := hω
    by_cases hω : ok ω a
    · exact (hgood ⟨ω, hω⟩).elim
    · have := hnot ω hω
      have : (a : ℝ) < t := h1
      linarith
  obtain ⟨hξ0, hr0, hr, hrate, he, hv, hv0, hV⟩ := hdet hgood
  have hW' : IsBrownianFamily P ℱ.rightCont W := hBRC Ω mΩ P ℱ _ W hW
  have key := piece_bound (ok := ok) (sEx := fun ω => M4.exitTime sIn sFin (ok ω)) hM2 hIto hMax hEx hc0 hc1 ha₀
    hab₀ hb₀ hcube (fun x j => hc x j) hdeg hM (z := z) hE hη hη1 hW' hσs hpath.2.2 hpre hσ hsEx hokEx hokLive hleft
    hg hgpre (hsIn0.trans_le ha) ha hab hb ((NNReal.coe_le_coe.2 hb).trans hsF1) hT hnot hokm
    (((hpath.2.1 a ha (hab.le.trans hb)).1).mono (ℱ.le_rightCont a) le_rfl)
    (hpath.2.1 a ha (hab.le.trans hb)).2 adj hφ hp hcn hcn0 hξ0 hr0 hr hrate hcf he hv hv0 hV hV0 hx0 hx hA ?_ ?_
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
