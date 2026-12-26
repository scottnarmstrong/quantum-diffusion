module

public import QD.Proofs.FContinuation.StopEvent
public import QD.Lib.BranchSel
public import QD.Proofs.FContinuation.OkPair
public import QD.Proofs.FContinuation.CCont
public import QD.Proofs.FContinuation.Input

/-!
# Proposition 11.5, part (c): the resolvent is continuous along a path

Source: (the argument of Lemma 5.3 ). Along a continuous Brownian path the input of the
Brownian interval is continuous; where the trace field is the selected branch with the bounds of the evolution, the selected
branch is continuous (`continuousOn_branchSel`) and so is its resolvent (`continuousOn_resolvent_path`).
-/

@[expose] public section

open Set
open scoped NNReal Matrix

namespace QD.FContinuation

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The resolvent is continuous along a continuous path.** -/
theorem continuousOn_resolvent_path (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {E η δ ε₂ R : ℝ} (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) {n : ℕ}
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : MeasureTheory.Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ sF : ℝ≥0}
    (hBI : IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF) (hF1 : (sF : ℝ) ≤ 1) (hF1' : η = 0 → (sF : ℝ) < 1)
    {ω : Ω} (hWc : ∀ i, Continuous fun t => W i t ω) {sa T : ℝ≥0} (hsa : sJ ≤ sa) (hT : T ≤ sF)
    {g : ℝ≥0 → Λ → ℂ}
    (hbr : ∀ t ∈ Icc sa T, M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t))
    (hev : ∀ t ∈ Icc sa T, M4.EvolutionCore (walkMatrix c Λ) t η (mscF ⟨E, η⟩) n R ε₂
      (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t)) (g t))
    (hg : ∀ t ∈ Icc sa T, g t = selF c t ⟨E, η⟩ (H' t ω)) :
    ContinuousOn (fun t : ℝ≥0 => shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t)) (Icc sa T) := by
  have hHc : ContinuousOn (fun t => H' t ω) (Icc sa T) := by
    refine (continuous_contInput (fun ω => H' sJ ω) sJ (W := fun ι : CubeDirection Λ M => W ι.toLattice)
      (direction (walkMatrix c Λ)) (fun ι => hWc ι.toLattice)).continuousOn.congr fun t ht => ?_
    rw [hBI.2.2 t (hsa.trans ht.1) (ht.2.trans hT) ω]
    rfl
  have hHerm : ∀ t ∈ Icc sa T, (H' t ω).IsHermitian := fun t ht =>
    isHermitian_input hBI (hsa.trans ht.1) (ht.2.trans hT) ω
  have hT1 : ∀ t ∈ Icc sa T, (t : ℝ) ≤ 1 := fun t ht => (NNReal.coe_le_coe.2 (ht.2.trans hT)).trans hF1
  have hm : η = 0 → mscF ⟨E, η⟩ = mscBoundary E := fun h0 => by subst h0; exact mscF_zero E
  have hsel := continuousOn_branchSel hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm (n := n) (I := Icc sa T)
    hHc hHerm hT1 (fun h0 t ht => (NNReal.coe_le_coe.2 (ht.2.trans hT)).trans_lt (hF1' h0))
    (fun t ht => ⟨g t, hbr t ht⟩) (fun t ht => by
      have h := hev t ht
      rw [hg t ht] at h
      exact h)
  have hgc : ContinuousOn g (Icc sa T) := hsel.congr fun t ht => hg t ht
  exact QD.Lib.CoeffContinuity.continuousOn_shiftedResolvent (walkMatrix c Λ) ⟨E, η⟩ hHc hgc
    NNReal.continuous_coe.continuousOn fun t ht => QD.Lib.FContinuationShared.isUnit_of_branch (hbr t ht)

end QD.FContinuation
