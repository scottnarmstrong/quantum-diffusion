module

public import QD.Proofs.Propagation.BadStep2Data
public import QD.Proofs.Propagation.BadStep2Patch
public import QD.Proofs.Propagation.BadMomentRes

/-!
# Proposition 11.1: the damped moments along the common stop

Source: ("We work up to `σ` on the event of Proposition 11.5"; (7.47)). On
each doubling interval `[s_a, s_b]` the noise of (7.47) at the resolvents of the canonical branch, stopped at the window
`s_a ∨ (s_b ∧ σ)` of the common stop, is progressive and locally square integrable (`noiseOK_common`): on the paths with
`s_a < τ` the state is in the set of the stop up to `σ`, which gives the branch, the Jacobians at `R` and `Rᴴ`
(`stop_live_data`) and the continuity of the resolvent (`continuousOn_resOf_stop`); a window beyond `s_fin` is empty
(`noiseOK_of_le`). Hence the damped moments `Y` of `exists_dampedFamily` (`exists_dampedFamily_common`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Propagation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}
  {B : Base} {c : Cond} {n : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {sJ sF : ℝ≥0}

/-- The noise on an empty window vanishes. -/
lemma noiseOK_of_le {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} (S : Matrix Λ Λ ℝ) (η : ℝ) (i : Fin 3) {sIn : ℝ≥0}
    {τ : Ω → ℝ≥0} (hτ : ∀ ω, τ ω ≤ sIn) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    NoiseOK P ℱ S η i sIn τ G₁ G₂ := by
  have e : dampedNoise S η i sIn τ G₁ G₂ = fun _ _ _ => 0 := by
    funext ι t ω
    unfold dampedNoise
    exact ite_eq_right fun h => absurd (h.1.trans_le h.2) (not_lt.2 (hτ ω))
  rw [NoiseOK, e]
  refine ⟨fun ι => isStronglyProgressive_const ℱ 0, Filter.Eventually.of_forall fun ω ι t p q => ?_⟩
  simp only [Matrix.zero_apply, norm_zero]
  exact intervalIntegrable_const

/-- **The noise of (7.47) along the common stop** on every doubling interval. -/
theorem noiseOK_common [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    {ε₂ R' εd : ℝ} (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : ∀ t, sJ ≤ t → Measurable[ℱ t] (H t)) (hHerm : ∀ t ω, (H t ω).IsHermitian)
    (hcont : ∀ ω, Continuous fun t => H t ω) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0))
    (hσF : ∀ ω, σ ω ≤ sF)
    (hF : ∀ ω, sJ < σ ω → ∀ t, sJ ≤ t → t ≤ σ ω →
      pathState sJ t (fun u => H u ω) ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢)
    {k : ℕ} {sa sb : ℝ≥0} (hd : IsDoubling η sJ sF k sa sb) {z : ℂ} (hz : z ∈ U) (i : Fin 3) :
    NoiseOK P ℱ (walkMatrix c Λ) η i sa (window sa sb σ) (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z)
      (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ) := by
  by_cases hsF : sa ≤ sF
  swap
  · refine noiseOK_of_le _ η i (fun ω => max_le le_rfl ?_) _ _
    exact (min_le_right _ _).trans ((hσF ω).trans (not_le.1 hsF).le)
  have hJ0 : 0 < heightLength (1 - (sJ : ℝ)) η :=
    heightLength_pos' (hst.pos_of_le (NNReal.coe_le_coe.2 (hd.1.trans hsF)))
  have hτF : ∀ ω, window sa sb σ ω ≤ sF := fun ω => max_le hsF ((min_le_left _ _).trans hd.2.1)
  -- on a live window the state is in the set of the stop up to the window
  have hlive : ∀ ω, sa < window sa sb σ ω → ∀ u, sJ ≤ u → u ≤ window sa sb σ ω →
      pathState sJ u (fun u => H u ω) ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢 := by
    intro ω hlt u hu1 hu2
    have hw : window sa sb σ ω = min sb (σ ω) := window_eq (le_of_lt (by simpa [window] using hlt))
    have hτσ : window sa sb σ ω ≤ σ ω := hw ▸ min_le_right _ _
    exact hF ω (hd.1.trans_lt (hlt.trans_le hτσ)) u hu1 (hu2.trans hτσ)
  have hdat : ∀ ω, sa < window sa sb σ ω → ∀ t, sa ≤ t → t ≤ window sa sb σ ω →
      LiveAt (walkMatrix c Λ) (H t ω) t z := fun ω hlt t h1 h2 =>
    (stop_live_data (H := fun u => H u ω) hy hst hM hε hsmall (hd.1.trans h1) (h2.trans (hτF ω))
      (hlive ω hlt t (hd.1.trans h1) h2) hz).1
  refine noiseOK_resOf hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM i (isStoppingTime_window hσ sa sb)
    (fun t ht => hHm t (hd.1.trans ht))
    (fun ω t ht => (NNReal.coe_le_coe.2 (ht.trans (hτF ω))).trans hst.sF_le_one)
    (window_pos (hst.pos_of_le le_rfl) hd hJ0 σ) (fun ω hlt t h1 h2 => ⟨hHerm t ω, _, (hdat ω hlt t h1 h2).1⟩)
    (fun ω hlt => continuousOn_resOf_stop (H := fun u => H u ω) hy hst hM hε hsmall hd.1 (hτF ω)
      (hcont ω).continuousOn (hlive ω hlt) hz)
    (fun ω hlt t h1 h2 => ⟨(hdat ω hlt t h1 h2).2, (hdat ω hlt t h1 h2).adj⟩)

/-- **The damped moments along the common stop** (`exists_dampedFamily` at the resolvents of the canonical branch). -/
theorem exists_dampedFamily_common [Nonempty Λ] (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF)
    (hM : 0 < M) {ε₂ R' εd : ℝ} (hε : 0 ≤ ε₂) (hsmall : J ^ (-2 : ℝ) * (bulkC B)⁻¹ + ε₂ ≤ 1 / 2) {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hHm : ∀ t, sJ ≤ t → Measurable[ℱ t] (H t)) (hHerm : ∀ t ω, (H t ω).IsHermitian)
    (hcont : ∀ ω, Continuous fun t => H t ω) (hJF : sJ ≤ sF) {σ : Ω → ℝ≥0}
    (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0)) (hσF : ∀ ω, σ ω ≤ sF)
    (hF : ∀ ω, sJ < σ ω → ∀ t, sJ ≤ t → t ≤ σ ω →
      pathState sJ t (fun u => H u ω) ∈ stopSet (M := M) c U η n J (J ^ ν₀) R' ε₂ εd sJ sF 𝒢) :
    ∃ Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ, ∀ k sa sb, IsDoubling η sJ sF k sa sb → ∀ z ∈ U, ∀ i,
      M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) (walkMatrix c Λ) η i sa (window sa sb σ)
          (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z) (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
          (Y k z i) ∧
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) (walkMatrix c Λ) η i sa (fun ω => min sb (σ ω))
          (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z) (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
          (Y k z i) :=
  exists_dampedFamily hy hW (walkMatrix c Λ) U (heightLength_pos' (hst.pos_of_le (NNReal.coe_le_coe.2 hJF)))
    (hst.pos_of_le le_rfl) σ (fun z t ω => resOf (walkMatrix c Λ) (H t ω) t z)
    fun _ _ _ hd _ hz i => noiseOK_common hy hst hM hε hsmall hHm hHerm hcont hσ hσF hF hd hz i

end QD.Propagation
