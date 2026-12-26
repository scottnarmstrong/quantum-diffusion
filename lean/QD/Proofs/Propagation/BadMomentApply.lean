module

public import QD.Proofs.Propagation.BadMomentLive
public import QD.Proofs.Propagation.Consts
public import QD.Lib.RegularStop

/-!
# Proposition 11.1, Step 2: `M3MomentconsClaim` on one doubling interval

Source: ("The stop gives the hypotheses of Lemma 7.12 … From `Y_in ≤ 1/4` the lemma gives
`m_i < 3/10` on the interval, and `Y_end < 1/16`"; "`Y_end ≤ (2^{-202} + 10/91) Y_in + o_M(1)`"). On the live window `[s_a, τ]` of
a doubling interval, with `C₀ = 1`, for the input `H` (patched at `s_a`), the branch `branchLive` and its resolvent `resLive`:
the hypotheses of `M3MomentconsClaim` that are not data of the stop are proved in `BadMomentLive.lean`; the data of the stop
(`h ≤ 2h₀`, `h ≤ n`, (7.46), `m_i ≤ 1`) are the hypothesis `hdata`. `momentcons_live` gives (a) and (b) at every
`δ > 0` with the thresholds `mcEps2`, `mcH0`, `mcDelta` of `ConstInputs.lean`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- `m` of Lemma 7.12 and `M3MomentconsClaim` at `z = E + iη`. -/
noncomputable def mOf (E η : ℝ) : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E

/-- The displacement error `m_i` of `M3MomentconsClaim` along `G = resLive`. -/
noncomputable def dispLive (S : Matrix Λ Λ ℝ) (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (E η : ℝ) (sa : ℝ≥0)
    (τ : Ω → ℝ≥0) (i : Fin 3) (t : ℝ≥0) (ω : Ω) : ℝ :=
  displacementError (1 - t) η i (twoRes (resLive S H ⟨E, η⟩ sa τ t ω) (resLive S H ⟨E, η⟩ sa τ t ω)ᴴ)
    (walkKernel S t (mOf E η) (starRingEnd ℂ (mOf E η)))

/-- **`M3MomentconsClaim` (a) and (b) on the live window of a doubling interval** (`C₀ = 1`). -/
theorem momentcons_live (hy : Hyps) (hm2c : QD.M2Continuation.Stmt) (B : Base) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond}
    (hc : ∀ x j, B.cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E η : ℝ} (hE : E ∈ Set.Icc B.a B.b)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {ε₂ : ℝ} (hε₂ : 0 < ε₂) (hε₂' : ε₂ ≤ mcEps hy B)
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
      (resLive (walkMatrix c Λ) H ⟨E, η⟩ sa τ) (fun t ω => (resLive (walkMatrix c Λ) H ⟨E, η⟩ sa τ t ω)ᴴ) Y)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᵐ ω ∂P,
      (mcC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + (heightLength (1 - sa) η)⁻¹) ≤ 1 →
        dispLive (walkMatrix c Λ) H E η sa τ i sa ω ≤ 1 / 4 → M3.dampedSup Y sa τ ω ≤ ENNReal.ofReal (1 / 10) →
        ∀ t, sa ≤ t → t ≤ τ ω → dispLive (walkMatrix c Λ) H E η sa τ i t ω < 1 / 2 ∧
          (heightLength (1 - t) η = 2 * heightLength (1 - sa) η → dispLive (walkMatrix c Λ) H E η sa τ i t ω < 1 / 4)) ∧
      (ε₂ ≤ mcEps2 hy B δ → mcH0 hy B δ ≤ heightLength (1 - sa) η →
        M3.dampedSup Y sa τ ω ≤ ENNReal.ofReal (mcDelta hy B δ) →
        ∀ t, sa ≤ t → t ≤ τ ω → heightLength (1 - t) η = 2 * heightLength (1 - sa) η →
          dispLive (walkMatrix c Λ) H E η sa τ i t ω ≤
              ((2 : ℝ) ^ (-202 : ℤ) + 10 / 91) * dispLive (walkMatrix c Λ) H E η sa τ i sa ω + δ ∧
            dispLive (walkMatrix c Λ) H E η sa τ i t ω ≤ 1 / 4 * dispLive (walkMatrix c Λ) H E η sa τ i sa ω + δ) := by
  set S := walkMatrix c Λ
  have hM0 : 0 < M := hM
  have h1 : ∀ ω (t : ℝ≥0), t ≤ τ ω → (t : ℝ) ≤ 1 := fun ω t ht => (NNReal.coe_le_coe.2 (ht.trans (hτF ω))).trans hF1
  have hzre : (⟨E, η⟩ : ℂ).re ∈ Set.Icc B.a B.b := hE
  have hgA := stronglyAdapted_branchLive hy.stability B.hc0 B.hc1 hbox hc hdeg hM0 hτ hHm h1 hHerm hbr
  have hgC := continuousOn_branchLive (S := S) hτa hg
  have hint := intervalIntegrable_live (fun x j => B.hc0.le.trans (hc x j)) hdeg hτa hbr hres
  have hpair := isPairIncrement_live hy.itoExists hm2c hy.stability B.hc0 B.hc1 B.ha B.hab B.hb hΛ hbox hc
    hdeg hM hzre hη0 hη1 hW hnull hsF hF1 hτ hτa hτF hHm hHerm hHeq hbr hres
  obtain ⟨-, -, -, hst, -⟩ := ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1
    le_rfl).choose_spec.choose_spec.2.2 δ hδ).choose_spec.choose_spec.choose_spec
  have e2 : mcEps2 hy B δ = ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1
      le_rfl).choose_spec.choose_spec.2.2 δ hδ).choose := by rw [mcEps2, dite_eq_left hδ]
  have e3 : mcH0 hy B δ = ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1
      le_rfl).choose_spec.choose_spec.2.2 δ hδ).choose_spec.choose := by rw [mcH0, dite_eq_left hδ]
  have e4 : mcDelta hy B δ = ((hy.momentcons B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb 1
      le_rfl).choose_spec.choose_spec.2.2 δ hδ).choose_spec.choose_spec.choose := by rw [mcDelta, dite_eq_left hδ]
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
  filter_upwards [hst ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη0 hη1 Ω mΩ P ℱ W hW sa τ hτ hτa H
    (branchLive S H ⟨E, η⟩ sa τ) (hHm sa le_rfl) (fun ω => hHerm sa ω) hHeq hgA hgC hh0 hlive
    (fun ω t hl => hint ω t hl.1 hl.2) hpair i Y hY] with ω hω
  exact ⟨fun h1' h2' h3' t ht1 ht2 => hω.1 h1' h2' h3' t ⟨ht1, ht2⟩,
    fun h1' h2' h3' t ht1 ht2 => hω.2 (by rw [← e2]; exact h1') (by rw [← e3]; exact h2') (by rw [← e4]; exact h3') t
      ⟨ht1, ht2⟩⟩

/-- **The damped moment of `exists_dampedFamily` at the patched resolvents**: the solution for the resolvents `resOf` of the
input `H` is one for `resLive` of an input `Hp` which agrees with `H` on `[s_a, τ]` on the paths with `s_a < τ` (the patched
input; (7.47) only reads `(s_a, τ]`). -/
lemma isDampedMoment_resLive {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ}
    {S : Matrix Λ Λ ℝ} {η : ℝ} {i : Fin 3} {sa : ℝ≥0} {τ : Ω → ℝ≥0} {z : ℂ}
    {H Hp : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hHp : ∀ ω t, sa < τ ω → sa ≤ t → t ≤ τ ω → Hp t ω = H t ω)
    (hY : M3.IsDampedMoment P ℱ W S η i sa τ (fun t ω => resOf S (H t ω) t z) (fun t ω => (resOf S (H t ω) t z)ᴴ) Y) :
    M3.IsDampedMoment P ℱ W S η i sa τ (resLive S Hp z sa τ) (fun t ω => (resLive S Hp z sa τ t ω)ᴴ) Y := by
  refine isDampedMoment_congr_res (fun ω t ht1 ht2 => ?_) hY
  have e : resOf S (H t ω) t z = resLive S Hp z sa τ t ω := by
    rw [resLive_eq ht1.le ht2, hHp ω t (ht1.trans_le ht2) ht1.le ht2]
  exact ⟨e, by rw [e]⟩

end QD.Propagation
