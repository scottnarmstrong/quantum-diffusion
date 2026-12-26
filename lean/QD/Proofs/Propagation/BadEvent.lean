module

public import QD.Proofs.Propagation.Consts

/-!
# Proposition 11.1: the event of Proposition 11.5

proof of Proposition 11.1 ("We work up to `σ` on the event of Proposition 11.5"). Proposition 11.5 is
applied with no further families and `ν₀' = 10⁻¹⁶` (its `R = J^{10⁻¹⁶}` is the larger constant `R'` of the common stop), the
threshold `ε₂` of the common stop, a Brownian family and input (in the proof, the regularized ones of `exists_commonStop`), a
stop `σ`, the branches `branchOf`, and the event `B` of the paths whose state is in the set of the common stop and whose tests
hold up to `σ` (`fcB`). The conditions of Proposition 11.5 on `B` are those of the set of the common stop
(`fcont_conds_of_mem`) and the tests. Its conclusions along a path are `FCGood`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.Propagation

variable {B : Base} {c : Cond} {Λ : Finset (Fin 3 → ℤ)} {n M : ℕ} {J ν₀ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ}
  {sJ sF : ℝ≥0} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- The event `B` of Proposition 11.5: up to `σ` the state is in the set of the common stop and the tests hold. -/
def fcB (c : Cond) (U : List ℂ) (η : ℝ) (n : ℕ) (J ν₀ εs εd : ℝ) (𝒢 : Finpartition Λ) (sJ sF : ℝ≥0) (qStar : ℕ) (Cd : ℝ)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (σ : Ω → ℝ≥0) : Set Ω :=
  {ω | ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω →
    pathState sJ t (fun u => H u ω) ∈
      stopSet (M := M) c U η n J (J ^ ν₀) (J ^ (10 ^ (-16 : ℝ) : ℝ)) εs εd sJ sF 𝒢 ∧
    ∀ z ∈ U, M4.ContinuationTests 1 (walkMatrix c Λ) (branchOf (walkMatrix c Λ) (H sJ ω) sJ z)
      (resOf (walkMatrix c Λ) (H sJ ω) sJ z) (resOf (walkMatrix c Λ) (H t ω) t z) n J η t sJ sF qStar Cd []}

/-- The conclusions (a)-(c) of Proposition 11.5 along `ω`, up to `σ`. -/
def FCGood (c : Cond) (U : List ℂ) (η J : ℝ) (𝒢 : Finpartition Λ) (sJ sF : ℝ≥0)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (σ : Ω → ℝ≥0) (Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ)
    (ω : Ω) : Prop :=
  ∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF → heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η →
    heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η) →
    ∀ s₁ s₂ : ℝ≥0, sa ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sb → s₂ ≤ σ ω →
      FCStep (walkMatrix c Λ) (cellAverage 𝒢) U η J (fun t => H t ω) sa s₁ s₂ ∧
      ∀ z ∈ U, ∀ i : Fin 3,
        M3.dampedSup (Y k z i) sa (fun ω' => min sb (σ ω')) ω ≤ ENNReal.ofReal (heightLength (1 - sa) η ^ (-0.2 : ℝ))

/-- **The event of Proposition 11.5.** -/
theorem fc_event (hy : Hyps) (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {qStar : ℕ} {Cd : ℝ}
    (hqC : (10 : ℝ) ^ (14 : ℕ) < qStar ∧ 100 ≤ Cd) (hJ : fcJ0 hy B qStar Cd ≤ J) {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : IsBrownianInterval ℱ (walkMatrix c Λ) W H sJ sF)
    (hrk : ∀ ω, IsRangeOne (H sJ ω)) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)))
    (hσJ : ∀ ω, sJ ≤ σ ω ∧ σ ω ≤ sF) {Y : ℕ → ℂ → Fin 3 → ℝ≥0 → Ω → Matrix Λ Λ ℂ}
    (hY : ∀ k : ℕ, ∀ sa sb : ℝ≥0, sJ ≤ sa → sb ≤ sF → heightLength (1 - sa) η = 2 ^ k * heightLength (1 - sJ) η →
      heightLength (1 - sb) η = min (2 * heightLength (1 - sa) η) (heightLength (1 - sF) η) → ∀ z ∈ U, ∀ i : Fin 3,
        M3.IsDampedMoment P ℱ (fun ι => W ι.toLattice) (walkMatrix c Λ) η i sa (fun ω' => min sb (σ ω'))
          (fun t ω => resOf (walkMatrix c Λ) (H t ω) t z) (fun t ω => (resOf (walkMatrix c Λ) (H t ω) t z)ᴴ)
          (Y k z i))
    (A : Set Ω) (hA : MeasurableSet[ℱ sJ] A) :
    P (A ∩ fcB c U η n J ν₀ (εStop hy B qStar Cd) (εDist hy B qStar Cd) 𝒢 sJ sF qStar Cd H σ ∩
        {ω | ¬ FCGood c U η J 𝒢 sJ sF H σ Y ω}) ≤
      ENNReal.ofReal (Real.exp (-(J ^ (0.00004 : ℝ)))) * P A := by
  have hJ1 : 1 ≤ J := by linarith only [hst.two_le]
  have hR : 0 < J ^ ν₀ := lt_of_lt_of_le one_pos hst.one_le_R
  have hRR : J ^ ν₀ ≤ J ^ (10 ^ (-16 : ℝ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 hst.setup.2.2.1
  have h2 := ((hy.fCont B.cstar B.hc0 B.hc1 B.a B.b B.ha B.hab B.hb B.Cgrid B.hCgrid qStar hqC.1 Cd hqC.2 []
    (fun _ hF => absurd hF List.not_mem_nil) (10 ^ (-16 : ℝ)) (by positivity) le_rfl).choose_spec.2
    (εStop hy B qStar Cd) (εStop_pos hy B qStar Cd) (εStop_le_fc hy B hqC)).choose_spec
  have h4 := h2 M J (by rw [← fcJ0_of (hy := hy) (B := B) hqC]; exact hJ) n
    (isInitialSetup_mono hst.setup hst.setup.2.2.1 le_rfl) Λ hst.cube c hst.hc hst.hdeg 𝒢 hst.grid η U hst.params
    hst.re Ω mΩ P ℱ W hW sJ sF hst.timeJ hst.timeF H hH hrk σ (fun z t ω => branchOf (walkMatrix c Λ) (H t ω) t z) hσ
    hσJ (fcB c U η n J ν₀ (εStop hy B qStar Cd) (εDist hy B qStar Cd) 𝒢 sJ sF qStar Cd H σ)
    (fun ω hω t ht1 ht2 z hz => by
      obtain ⟨hmem, htest⟩ := hω t ht1 ht2
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := fcont_conds_of_mem hy.stability B.hc0 B.hc1 hst.isBox hst.hc hst.hdeg hM hR
        hRR le_rfl (εDist_le_εStop hy B qStar Cd) sJ.2 hst.sF_le_one hmem z hz
      exact ⟨h1, h2, h3, h4, htest z hz, h5, h6⟩) Y hY A hA
  refine (measure_mono ?_).trans h4
  rintro ω ⟨⟨hωA, hωB⟩, hG⟩
  refine ⟨⟨hωA, hωB⟩, fun hgood => hG fun k sa sb h1 h2 h3 h4 s₁ s₂ h5 h6 h7 h8 => ?_⟩
  have g := hgood k sa sb h1 h2 h3 h4 s₁ s₂ h5 h6 h7 h8
  exact ⟨⟨g.1, g.2.1⟩, g.2.2⟩

end QD.Propagation
