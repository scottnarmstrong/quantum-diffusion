module

public import QD.Proofs.FContinuation.Hyp
public import QD.Proofs.FContinuation.Input
public import QD.Proofs.FContinuation.RangeSet

/-!
# Proposition 11.5: the hypotheses of the statement on the event, in the form used by the ("let `σ ≤ s_ex` be a common stop up
to which the distances ... are at most `ε₂`"). On the
event `B`, up to `σ`, the conditions of the statement give the condition `okFC` of the stop for every final time whose boxes
agree with those of `s_fin` (`okFC_of_hyp`), the input keeps range one (`isRangeOne_of_formula`), and the trace fields `gP` are
the selected ones (uniqueness of the branch, `branchSel_eq`), so the resolvents `GP` are those of the selected trace fields
(`hyp_facts`). For `M = 0` the site traces vanish, so no trace field has the lower bound `Im g ≥ R^{-2}` of the conditions of
the evolution, and the event is empty (`false_of_M_zero`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- For `M = 0` no trace field on the branch satisfies the conditions of the evolution: the site traces vanish. -/
lemma false_of_M_zero {S : Matrix Λ Λ ℝ} {s η : ℝ} {m : ℂ} {n : ℕ} {R ε₂ : ℝ} (hR : 0 < R)
    {H G : Matrix (Λ × Fin 0) (Λ × Fin 0) ℂ} {z : ℂ} {g : Λ → ℂ} (x : Λ) (hb : M4.IsStabilityBranch H S s z g)
    (hE : M4.EvolutionCore S s η m n R ε₂ G g) : False := by
  have hsol : SolvesShifted H S s z g ∨ SolvesShifted H S s (z.re : ℂ) g := by
    rcases hb with h | h
    · exact Or.inl h.2.1
    · exact Or.inr h.2.2.1
  have hg : g x = 0 := by
    rcases hsol with h | h <;> · rw [h.2 x]; simp [siteTrace]
  have h1 := (hE.2.1 x).1
  rw [hg, Complex.zero_im] at h1
  have : 0 < (R ^ 2)⁻¹ := by positivity
  linarith

/-- **The hypotheses on the event, in the form used by the proof.** -/
theorem hyp_facts (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {n : ℕ} {J R ε₂ η : ℝ} {U : List ℂ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ sF : ℝ≥0} (hBI : IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ sF)
    (hF1 : (sF : ℝ) ≤ 1) (hr₀ : ∀ ω, IsRangeOne (H' sJ ω)) {σ : Ω → ℝ≥0} (hσF : ∀ ω, σ ω ≤ sF)
    {gP : ℂ → ℝ≥0 → Ω → Λ → ℂ} {B : Set Ω}
    (hB : ∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U,
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t z (gP z t ω) ∧
      M4.BasicBounds n J R (heightLength (1 - (t : ℝ)) η)
        (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) sJ z (gP z sJ ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) ∧ M4.OffDiagonalBound R (H' t ω) ∧
      M4.EvolutionCore (walkMatrix c Λ) t η (mscF z) n R ε₂ (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
        (gP z t ω) ∧
      M4.ContinuationTests 1 (walkMatrix c Λ) (gP z sJ ω) (shiftedResolvent (H' sJ ω) (walkMatrix c Λ) sJ z (gP z sJ ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω)) n J η t sJ sF qStar Cd further ∧
      (∀ z₂ ∈ U,
        distFromWalk (walkMatrix c Λ) (cellAverage 𝒢) t z (conj z₂) (mscF z) (mscLowF z₂) (gP z t ω)
            (fun x => conj (gP z₂ t ω x))
            (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
              (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z₂ (gP z₂ t ω))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        distSame (1 - t) η (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
            (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z₂ (gP z₂ t ω)))
          (walkKernel (walkMatrix c Λ) t (mscF z) (mscF z₂)) ≤ ε₂) ∧
      (η = 0 →
        IsUnit (realT (cellAverage 𝒢) t z.re (gP z t ω)) ∧
        IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
          (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))ᴴ * (1 - cplx (walkMatrix c Λ)))) ∧
        relError (walkMatrix c Λ) (1 - t) (realT (cellAverage 𝒢) t z.re (gP z t ω))
            (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))
              (shiftedResolvent (H' t ω) (walkMatrix c Λ) t z (gP z t ω))ᴴ) ≤ ENNReal.ofReal ε₂ ∧
        ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(gP z t ω x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂)) :
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ sb' : ℝ,
      M4.doublingStart (heightLength (1 - (sJ : ℝ)) η) (heightLength (1 - (sF : ℝ)) η) (heightLength (1 - (t : ℝ)) η) =
        M4.doublingStart (heightLength (1 - (sJ : ℝ)) η) (heightLength (1 - sb') η) (heightLength (1 - (t : ℝ)) η) →
      okFC c n J R ε₂ η U 𝒢 sJ sb' qStar Cd further t (H' t ω) (H' sJ ω)) ∧
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → IsRangeOne (H' t ω)) ∧
    (∀ ω ∈ B, ∀ t : ℝ≥0, sJ ≤ t → t ≤ σ ω → ∀ z ∈ U, gP z t ω = selF c t z (H' t ω)) := by
  have htimes : ∀ ω t, sJ ≤ t → t ≤ σ ω → t ≤ sF ∧ (t : ℝ) ≤ 1 ∧ (sJ : ℝ) ≤ 1 := fun ω t h1 h2 =>
    ⟨h2.trans (hσF ω), (NNReal.coe_le_coe.2 (h2.trans (hσF ω))).trans hF1,
      (NNReal.coe_le_coe.2 ((h1.trans h2).trans (hσF ω))).trans hF1⟩
  refine ⟨fun ω hω t h1 h2 sb' hdbl => ?_, fun ω hω t h1 h2 => ?_, fun ω hω t h1 h2 z hz => ?_⟩
  · obtain ⟨htF, ht1, hsJ1⟩ := htimes ω t h1 h2
    have hJσ : sJ ≤ σ ω := h1.trans h2
    exact okFC_of_hyp hstab hc0 hc1 hbox hc hdeg hM sJ.coe_nonneg hsJ1 t.coe_nonneg ht1
      (isHermitian_input hBI h1 htF ω) (hBI.2.1 ω) (g := fun z => gP z t ω) (g₀ := fun z => gP z sJ ω) hdbl
      (fun z hz => ⟨(hB ω hω sJ le_rfl hJσ z hz).1, (hB ω hω sJ le_rfl hJσ z hz).2.2.2.1⟩)
      (fun z hz => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := hB ω hω t h1 h2 z hz
        exact ⟨a1, a2, a3, a4, a5, a6, fun h0 => ⟨(a7 h0).2.2.1, (a7 h0).2.2.2⟩⟩)
  · exact isRangeOne_of_formula (hr₀ ω) (hBI.2.2 t h1 (htimes ω t h1 h2).1 ω)
  · obtain ⟨htF, ht1, -⟩ := htimes ω t h1 h2
    exact (branchSel_eq hstab hc0 hc1 hbox hc hdeg hM (isHermitian_input hBI h1 htF ω) t.coe_nonneg ht1
      (hB ω hω t h1 h2 z hz).1).symm

end QD.FContinuation
