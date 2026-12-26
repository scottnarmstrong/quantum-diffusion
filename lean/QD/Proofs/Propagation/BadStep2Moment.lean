module

public import QD.Proofs.Propagation.BadMomentApply

/-!
# Proposition 11.1, Step 2: Lemma 7.12 on one doubling interval

proof of Proposition 11.1 ("(7.49) and (7.48) at a full doubling, for each coordinate"). The same data
as `momentcons_live` (`BadMomentApply.lean`), with Lemma 7.12 at `C₀ = 1` (`momentEps`, `momC200`): (7.49) on the live
window, for every upper bound `mstar` of the displacement error there.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- **Lemma 7.12 ((7.49)) on the live window of a doubling interval** (`C₀ = 1`). -/
theorem moment_live (hy : Hyps) (hm2c : QD.M2Continuation.Stmt) (B : Base) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, B.cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E η : ℝ}
    (hE : E ∈ Set.Icc B.a B.b) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂' : ε₂ ≤ momentEps hy B)
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (hnull : ∀ N : Set Ω, MeasurableSet N → P N = 0 → ∀ t, MeasurableSet[ℱ t] N) {sa sF : ℝ≥0} (hsF : sa ≤ sF)
    (hF1 : (sF : ℝ) ≤ 1) {τ : Ω → ℝ≥0} (hτ : IsStoppingTime ℱ fun ω => (τ ω : WithTop ℝ≥0)) (hτa : ∀ ω, sa ≤ τ ω)
    (hτF : ∀ ω, τ ω ≤ sF) {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H t)) (hHerm : ∀ t ω, (H t ω).IsHermitian)
    (hHeq : ∀ t ω, sa ≤ t → H t ω = H sa ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hbr : ∀ ω t, sa ≤ t → t ≤ τ ω → LiveAt (walkMatrix c Λ) (H t ω) t ⟨E, η⟩)
    (hres : ∀ ω, sa < τ ω → ContinuousOn (fun t => resOf (walkMatrix c Λ) (H t ω) t ⟨E, η⟩) (Set.Icc sa (τ ω)))
    (hg : ∀ ω, sa < τ ω → ContinuousOn (fun t => branchOf (walkMatrix c Λ) (H t ω) t ⟨E, η⟩) (Set.Icc sa (τ ω)))
    (hh0 : 1 ≤ heightLength (1 - sa) η)
    (hdata : ∀ t ω, sa ≤ t → t ≤ τ ω → heightLength (1 - t) η ≤ 2 * heightLength (1 - sa) η ∧
      heightLength (1 - t) η ≤ n ∧
      matOpNorm (twoRes (resLive (walkMatrix c Λ) H ⟨E, η⟩ sa τ t ω) (resLive (walkMatrix c Λ) H ⟨E, η⟩ sa τ t ω)ᴴ -
        walkKernel (walkMatrix c Λ) t (mOf E η) (starRingEnd ℂ (mOf E η))) ≤ ε₂ * heightLength (1 - t) η ^ 2 ∧
      ∀ i, dispLive (walkMatrix c Λ) H E η sa τ i t ω ≤ 1)
    (i : Fin 3) {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hY : M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) (walkMatrix c Λ) η i sa τ
      (resLive (walkMatrix c Λ) H ⟨E, η⟩ sa τ) (fun t ω => (resLive (walkMatrix c Λ) H ⟨E, η⟩ sa τ t ω)ᴴ) Y) :
    ∀ᵐ ω ∂P, ∀ mstar : ℝ, (∀ t, sa ≤ t → t ≤ τ ω → dispLive (walkMatrix c Λ) H E η sa τ i t ω ≤ mstar) →
      ∀ t, sa ≤ t → t ≤ τ ω → ENNReal.ofReal (dispLive (walkMatrix c Λ) H E η sa τ i t ω) ≤
        ENNReal.ofReal (dispLive (walkMatrix c Λ) H E η sa τ i sa ω + 10 / 101 * mstar +
          1 / 101 * (momC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + (heightLength (1 - sa) η)⁻¹))) + M3.dampedSup Y sa τ ω := by
  set S := walkMatrix c Λ
  have hM0 : 0 < M := hM
  have h1 : ∀ ω (t : ℝ≥0), t ≤ τ ω → (t : ℝ) ≤ 1 := fun ω t ht => (NNReal.coe_le_coe.2 (ht.trans (hτF ω))).trans hF1
  have hzre : (⟨E, η⟩ : ℂ).re ∈ Set.Icc B.a B.b := hE
  have hgA := stronglyAdapted_branchLive hy.stability B.hc0 B.hc1 hbox hc hdeg hM0 hτ hHm h1 hHerm hbr
  have hgC := continuousOn_branchLive (S := S) hτa hg
  have hint := intervalIntegrable_live (fun x j => B.hc0.le.trans (hc x j)) hdeg hτa hbr hres
  have hpair := isPairIncrement_live hy.itoExists hm2c hy.stability B.hc0 B.hc1 B.ha B.hab B.hb hΛ hbox hc
    hdeg hM hzre hη0 hη1 hW hnull hsF hF1 hτ hτa hτF hHm hHerm hHeq hbr hres
  have hlive : ∀ t ω, sa ≤ t ∧ t ≤ τ ω →
      M4.IsStabilityBranch (H t ω) S t ⟨E, η⟩ (branchLive S H ⟨E, η⟩ sa τ t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (resLive S H ⟨E, η⟩ sa τ t ω) (resLive S H ⟨E, η⟩ sa τ t ω) * cplx S)) ∧
      heightLength (1 - t) η ≤ 2 * heightLength (1 - sa) η ∧ heightLength (1 - t) η ≤ 1 * n ∧
      matOpNorm (twoRes (resLive S H ⟨E, η⟩ sa τ t ω) (resLive S H ⟨E, η⟩ sa τ t ω)ᴴ -
        walkKernel S t (mOf E η) (starRingEnd ℂ (mOf E η))) ≤ ε₂ * heightLength (1 - t) η ^ 2 ∧
      ∀ i, dispLive S H E η sa τ i t ω ≤ 1 := by
    intro t ω hl
    obtain ⟨hd1, hd2, hd3, hd4⟩ := hdata t ω hl.1 hl.2
    have hb := hbr ω t hl.1 hl.2
    refine ⟨?_, ?_, hd1, by rw [one_mul]; exact hd2, hd3, hd4⟩
    · simp only [branchLive, hl.1, hl.2, and_self, ite_true]
      exact hb.1
    · rw [resLive_eq hl.1 hl.2]
      exact hb.2
  have hst := (hy.moment B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1 le_rfl).choose_spec.choose_spec.2.2
  filter_upwards [hst ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 Ω mΩ P ℱ W hW sa τ hτ hτa H
    (branchLive S H ⟨E, η⟩ sa τ) (hHm sa le_rfl) (fun ω => hHerm sa ω) hHeq hgA hgC hh0 hlive
    (fun ω t hl => hint ω t hl.1 hl.2) hpair i Y hY] with ω hω
  intro mstar hm t ht1 ht2
  exact (hω mstar (fun t hl => hm t hl.1 hl.2) t ⟨ht1, ht2⟩).2.1

end QD.Propagation
