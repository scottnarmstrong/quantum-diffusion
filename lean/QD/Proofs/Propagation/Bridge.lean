module

public import QD.Proofs.Propagation.StopSet
public import QD.Proofs.Propagation.Workaround

/-!
# Proposition 11.1: from the set of the stop to the conditions of Proposition 11.5

proof of Proposition 11.1 ("We work up to `σ` on the event of Proposition 11.5"). The trace fields of
Proposition 11.5 are a process `gP`; we take the branch of Proposition 5.1 wherever it exists (`branchOf`), which is the branch
of every state of the set of the stop by uniqueness. A state of the set of the stop then satisfies the conditions of the event
`B` of Proposition 11.5 other than the tests, at `R' ≥ R` and any `ε₂' ≥ max(ε₂, ε_d)` (`R' = J^{10⁻¹⁶}`).
-/

@[expose] public section

open Set Filter Topology
open scoped Matrix ComplexConjugate

namespace QD.Propagation

open QD.Lib.BranchRegularity

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)}

/-- The trace field of the branch of Proposition 5.1 where it exists (`0` elsewhere). -/
noncomputable def branchOf (S : Matrix Λ Λ ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (t : ℝ) (z : ℂ) : Λ → ℂ :=
  open Classical in if h : ∃ g, M4.IsStabilityBranch H S t z g then h.choose else 0

lemma branchOf_spec {S : Matrix Λ Λ ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {t : ℝ} {z : ℂ}
    (h : ∃ g, M4.IsStabilityBranch H S t z g) : M4.IsStabilityBranch H S t z (branchOf S H t z) := by
  rw [branchOf, dite_eq_left h]
  exact h.choose_spec

/-- Every branch is the canonical one (uniqueness, Proposition 5.1). -/
lemma branchOf_eq (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {z : ℂ}
    {g : Λ → ℂ} (hg : M4.IsStabilityBranch H (walkMatrix c Λ) t z g) : branchOf (walkMatrix c Λ) H t z = g :=
  branch_unique hstab hc0 hc1 hbox hc hdeg hM hH ht0 ht1 (branchOf_spec ⟨g, hg⟩) hg

/-- **The conditions of `B` in Proposition 11.5 (other than the tests)** at a state of the set of the stop, with the
canonical trace fields. -/
theorem fcont_conds_of_mem (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {U : List ℂ} {η ε₂ εd ε₂' J R R' sJ sF : ℝ} {n : ℕ} {𝒢 : Finpartition Λ} (hR : 0 < R) (hRR : R ≤ R')
    (hε₂ : ε₂ ≤ ε₂') (hεd : εd ≤ ε₂') (hsJ : 0 ≤ sJ) (hsF : sF ≤ 1)
    {x : State (Λ × Fin M)} (hx : x ∈ stopSet (M := M) c U η n J R R' ε₂ εd sJ sF 𝒢) :
    let S := walkMatrix c Λ
    let t := x.1
    let H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := x.2.1
    let H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := x.2.2
    let g := fun z => branchOf S H t z
    let g₀ := fun z => branchOf S H₀ sJ z
    let G := fun z => shiftedResolvent H S t z (g z)
    let G₀ := fun z => shiftedResolvent H₀ S sJ z (g₀ z)
    ∀ z ∈ U,
      M4.IsStabilityBranch H S t z (g z) ∧
      M4.BasicBounds n J R' (heightLength (1 - t) η) (G₀ z) (G z) ∧ M4.OffDiagonalBound R' H ∧
      M4.EvolutionCore S t η (mscOf z) n R' ε₂' (G z) (g z) ∧
      (∀ z₂ ∈ U,
        distFromWalk S (cellAverage 𝒢) t z (conj z₂) (mscOf z) (mscLowOf z₂) (g z) (fun x => conj (g z₂ x))
            (twoRes (G z) (G z₂)ᴴ) ≤ ENNReal.ofReal ε₂' ∧
        distSame (1 - t) η (twoRes (G z) (G z₂)) (walkKernel S t (mscOf z) (mscOf z₂)) ≤ ε₂') ∧
      (η = 0 →
        IsUnit (realT (cellAverage 𝒢) t z.re (g z)) ∧
        IsUnit (1 + ((1 - t : ℝ) : ℂ) • (twoRes (G z) (G z)ᴴ * (1 - cplx S))) ∧
        relError S (1 - t) (realT (cellAverage 𝒢) t z.re (g z)) (twoRes (G z) (G z)ᴴ) ≤ ENNReal.ofReal ε₂' ∧
        ∀ Q ∈ 𝒢.parts, √(boxMean Q (fun x => ‖(g z x).im - (mscBoundary z.re).im‖ ^ 2)) ≤ ε₂') := by
  intro S t H H₀ g g₀ G G₀ z hz
  obtain ⟨ht1, ht2, hH, hH₀, gr, g₀r, hcore, hcore₀, hQ⟩ := hx
  have hsJ1 : sJ ≤ 1 := ht1.trans (ht2.trans hsF)
  have hg : ∀ z ∈ U, g z = gr z := fun z hz =>
    branchOf_eq hstab hc0 hc1 hbox hc hdeg hM hH (hsJ.trans ht1) (ht2.trans hsF) (hcore z hz).1
  have hg₀ : ∀ z ∈ U, g₀ z = g₀r z := fun z hz =>
    branchOf_eq hstab hc0 hc1 hbox hc hdeg hM hH₀ hsJ hsJ1 (hcore₀ z hz).1
  obtain ⟨_, hbasic', hoff, _, hdo, hds, hreal, hcells, _, _, _⟩ := hQ
  have hεd0 : εd ≤ ε₂' := hεd
  refine ⟨?_, ?_, offDiagonalBound_mono hR.le hRR hoff, ?_, fun z₂ hz₂ => ⟨?_, ?_⟩, fun h0 => ?_⟩
  · rw [hg z hz]; exact (hcore z hz).1
  · simp only [G, G₀, hg z hz, hg₀ z hz]; exact hbasic' z hz
  · simp only [G, hg z hz]; exact evolutionCore_mono hR hRR hε₂ (hcore z hz).2
  · simp only [G, hg z hz, hg z₂ hz₂]
    exact (hdo z hz z₂ hz₂).trans (ENNReal.ofReal_le_ofReal hεd0)
  · simp only [G, hg z hz, hg z₂ hz₂]
    exact (hds z hz z₂ hz₂).trans hεd0
  · obtain ⟨-, hT, hA, hrel⟩ := hreal h0 z hz
    simp only [G, hg z hz]
    exact ⟨hT, hA, hrel.trans (ENNReal.ofReal_le_ofReal hεd0), fun Q hQ' => ((hcells h0 z hz Q hQ').1).trans hεd0⟩

end QD.Propagation
