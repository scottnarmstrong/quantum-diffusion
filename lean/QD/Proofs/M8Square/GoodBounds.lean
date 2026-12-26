module

public import QD.Proofs.M8Square.Bounds
public import QD.Proofs.M8Square.StretchExp
public import QD.Proofs.M8Square.PhiBox
public import QD.Proofs.M8Square.GoodUnit
public import QD.Lib.M8GoodSet.Bulk

/-!
# Lemma 13.10, Step 3: the bounds `hV`, `hN` of `stretch_expect` on the good set

proof of Lemma 13.10 ("the finite volume and positive imaginary parts give bounded coefficients up to stopping").
Along a path whose states stay in the good set `goodSet c s_a s_b E' η n R ε₂ Q` up to the stop (`exists_stretchStop`), with the
trace field `branchProc` (`itoSetup_of_goodSet`): `‖G‖ ≤ η⁻¹` (`norm_shifted_le_inv_im`) and `‖𝓘‖ ≤ 2`
(`norm_traceSolve_le_two_bulk`, from `‖X⁺⁺ - K⁺⁺‖ ≤ ε₂h²` of the evolution), so `exists_phi_bound` and `exists_noise_bound` give
constants `K`, `K_n` with `0 ≤ φ ≤ K` on `[s_a, σ]` (`0 ≤ φ` by `boxdataMass_le_phiV`) and `|noise| ≤ K_n` on `(s_a, σ]`
(`stretch_bounds`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8GoodSet QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The resolvent bounds at a state of the good set**: `‖G‖ ≤ η⁻¹`, `‖𝓘(G)‖ ≤ 2`, `0 < 1 - u + η`. -/
theorem live_norms (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {A' E' η ℓin ε₂ R : ℝ} {n : ℕ} (hA : A' < 2) (hre : |E'| ≤ A') (hη : 0 < η) (hη1 : η ≤ 1)
    (hL : 1024 / (4 - A' ^ 2) ≤ ℓin) (hε : ε₂ ≤ 1 / 4) {sa sb : ℝ≥0} (hs : M8.startTime ℓin ≤ sa) (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop} {u : ℝ}
    {A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hp : (u, (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q) :
    0 ≤ u ∧ u ≤ 1 ∧ 0 < 1 - u + η ∧
      ‖shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A)‖ ≤ η⁻¹ ∧
      ‖traceSolve (walkMatrix c Λ) u
        (shiftedResolvent A (walkMatrix c Λ) u ⟨E', η⟩ (branchSel (walkMatrix c Λ) u ⟨E', η⟩ A))‖ ≤ 2 := by
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨hH, hup, hev, -⟩ := liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp
  have hu0 : 0 ≤ u := sa.2.trans hp.1.1
  have hu1 : u ≤ 1 := hp.1.2.trans hb1
  have hpos : 0 < 1 - u + η := by linarith
  refine ⟨hu0, hu1, hpos, norm_shifted_le_inv_im hc' hdeg hH hu1 hup, ?_⟩
  exact norm_traceSolve_le_two_bulk (z := ⟨E', η⟩) hA hre hη hη1 hc' hdeg hL (hs.trans hp.1.1) hu1 hε
    (distSame_le_of_evolutionCore hpos hev)

/-- **The bounds `hV`, `hN` of `stretch_expect`** along a path in the good set (see the module docstring). -/
theorem stretch_bounds (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {A' E' η ℓin ε₂ R : ℝ} {n : ℕ} (hA : A' < 2) (hre : |E'| ≤ A') (hη : 0 < η) (hη1 : η ≤ 1)
    (hL : 1024 / (4 - A' ^ 2) ≤ ℓin) (hε : ε₂ ≤ 1 / 4) {sa sb : ℝ≥0} (hs : M8.startTime ℓin ≤ sa) (hb1 : (sb : ℝ) ≤ 1)
    {Q : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop}
    (Λobs : Finset (Fin 3 → ℤ)) {cf : ℝ} (hcf : 0 ≤ cf) {Ω : Type} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0} (hσb : ∀ ω, σ ω ≤ sb)
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R ε₂ Q) :
    ∃ K Kn : ℝ, 0 ≤ K ∧ 0 ≤ Kn ∧
      (∀ s ω, sa ≤ s → s ≤ σ ω →
        0 ≤ phiPath (QD.indicator Λobs) cf (1 + η) (walkMatrix c Λ) ⟨E', η⟩ H' (branchProc c sa sb ⟨E', η⟩ H') s ω ∧
        phiPath (QD.indicator Λobs) cf (1 + η) (walkMatrix c Λ) ⟨E', η⟩ H' (branchProc c sa sb ⟨E', η⟩ H') s ω ≤ K) ∧
      ∀ ω ι s, sa < s → s ≤ σ ω →
        |noisePath (QD.indicator Λobs) cf (1 + η) (walkMatrix c Λ) ⟨E', η⟩ H' (branchProc c sa sb ⟨E', η⟩ H') ι s ω|
          ≤ Kn := by
  obtain ⟨K, hK0, hK⟩ := exists_phi_bound (M := M) (QD.indicator Λobs) cf (1 + η) η⁻¹
  obtain ⟨Kn, hKn0, hKn⟩ := exists_noise_bound (M := M) (QD.indicator Λobs) cf (1 + η) (walkMatrix c Λ) η⁻¹
  have key : ∀ s ω, sa ≤ s → s ≤ σ ω →
      branchProc c sa sb ⟨E', η⟩ H' s ω = branchSel (walkMatrix c Λ) s ⟨E', η⟩ (H' s ω) ∧
      0 ≤ (s : ℝ) ∧ (s : ℝ) ≤ 1 ∧ 0 < 1 - s + η ∧
      ‖shiftedResolvent (H' s ω) (walkMatrix c Λ) s ⟨E', η⟩ (branchSel (walkMatrix c Λ) s ⟨E', η⟩ (H' s ω))‖ ≤ η⁻¹ ∧
      ‖traceSolve (walkMatrix c Λ) s (shiftedResolvent (H' s ω) (walkMatrix c Λ) s ⟨E', η⟩
        (branchSel (walkMatrix c Λ) s ⟨E', η⟩ (H' s ω)))‖ ≤ 2 := fun s ω h1 h2 =>
    ⟨branchProc_eq h1 (h2.trans (hσb ω)) ω,
      live_norms hstab hc0 hc1 hbox hc hdeg hM hA hre hη hη1 hL hε hs hb1 (hlive ω s h1 h2)⟩
  refine ⟨K, Kn, hK0, hKn0, fun s ω h1 h2 => ?_, fun ω ι s h1 h2 => ?_⟩
  · obtain ⟨e, h0, h1', hpos, hG, -⟩ := key s ω h1 h2
    simp only [phiPath, pairX, e]
    exact ⟨(boxdataMass_le_phiV Λobs _ hcf hpos).1, (le_abs_self _).trans (hK _ _ h0 h1' hG)⟩
  · obtain ⟨e, h0, h1', -, hG, hT⟩ := key s ω h1.le h2
    simp only [noisePath, pairX, pairN, e]
    exact hKn ι _ _ h0 h1' hG hT

end QD.M8Square
