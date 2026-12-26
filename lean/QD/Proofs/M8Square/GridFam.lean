module

public import QD.Proofs.M8Square.GridEv
public import QD.Proofs.M8Square.Final

/-!
# Lemma 13.10, item (1''): the regularized families of all stretches at once

`exists_stretchStop` on every stretch `[a_i, a_{i+1}]` of a monotone grid after `s₀`, chosen once: null sets `N i`, families
`W' i` (Brownian for `ℱ₂ = filt₂ P' ℱ'`, continuous, `= Ŵ` off `N i`) and the stop data `StopData` (the `hdata` hypothesis of
`stretch_pack`, verbatim). The events `gridE` and the stops `clauseStop_i` are then built from `W'` (no circularity).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.RegularStop

variable {d : Det} (X : Setting d)

/-- The stop data of the stretch `[sa, sb]` (the last conjunct of `exists_stretchStop`, the `hdata` of `stretch_pack`). -/
def StopData (N : Set X.Ω) (W' : LatticeDirection d.M → ℝ≥0 → X.Ω → ℝ) (sa sb : ℝ≥0) : Prop :=
  ∀ F : Set (StateSpace d.Λ d.M), IsClosed F → ∀ ωp, ωp ∉ N →
    ((sa : ℝ), (M8.comparisonPath d.ℓ d.ℓin (hatPath (walkMatrix d.c d.Λ) X.What ωp) (X.Ytilde ωp) sa :
      d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ),
      (hatPath (walkMatrix d.c d.Λ) X.What ωp (M8.startTime d.ℓin) : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈ F →
    ∃ (H' : ℝ≥0 → X.Ω → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ)
      (D' : X.Ω → Matrix (d.Λ × Fin d.M) (d.Λ × Fin d.M) ℂ) (σ : X.Ω → ℝ≥0),
      IsStoppingTime (filt₂ X.P' X.ℱ') (fun ω => (σ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb) ∧
      Measurable[filt₂ X.P' X.ℱ' sa] (H' sa) ∧ (∀ t, sa ≤ t → Measurable[filt₂ X.P' X.ℱ' t] (H' t)) ∧
      Measurable[filt₂ X.P' X.ℱ' sa] D' ∧ (∀ t ω, (H' t ω).IsHermitian) ∧ (∀ ω, (D' ω).IsHermitian) ∧
      (∀ ω, Continuous fun t => H' t ω) ∧
      (∀ t ω, H' t ω = H' sa ω +
        ∑ ι : CubeDirection d.Λ d.M, ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) •
          direction (walkMatrix d.c d.Λ) ι) ∧
      (∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ),
        (D' ω : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈ F) ∧
      ∀ ω, ω ∉ N → ∀ s, sa ≤ s → s ≤ sb →
        (∀ t, sa ≤ t → t ≤ s → ((t : ℝ),
          (freePath (walkMatrix d.c d.Λ) d.ℓ d.ℓin X.What X.Ytilde sa t ω : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ),
          (hatPath (walkMatrix d.c d.Λ) X.What ω (M8.startTime d.ℓin) : d.Λ × Fin d.M → d.Λ × Fin d.M → ℂ)) ∈ F) →
        s ≤ σ ω ∧ D' ω = hatPath (walkMatrix d.c d.Λ) X.What ω (M8.startTime d.ℓin) ∧
          ∀ t, H' t ω = freePath (walkMatrix d.c d.Λ) d.ℓ d.ℓin X.What X.Ytilde sa t ω

/-- The facts of one regularized family of the stretch `[sa, sb]`. -/
structure FamFacts (N : Set X.Ω) (W' : LatticeDirection d.M → ℝ≥0 → X.Ω → ℝ) (sa sb : ℝ≥0) : Prop where
  meas : MeasurableSet N
  isNull : X.P' N = 0
  brown : IsBrownianFamily X.P' (filt₂ X.P' X.ℱ') W'
  cont : ∀ ω k, Continuous fun t => W' k t ω
  off : ∀ ω, ω ∉ N → ∀ k t, W' k t ω = X.What k t ω
  data : StopData X N W' sa sb

/-- **The regularized families of all stretches of a grid.** -/
theorem exists_gridFam (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    (hex : QD.ExitStopping.Stmt) (hL : 1 ≤ d.ℓin) (hLℓ : d.ℓin ≤ d.ℓ) {a : ℕ → ℝ≥0} (ha : Monotone a)
    (hs0 : ∀ i, d.s₀ ≤ a i) :
    ∃ (N : ℕ → Set X.Ω) (W' : Fam X), ∀ i, FamFacts X (N i) (W' i) (a i) (a (i + 1)) := by
  have h : ∀ i, ∃ (N : Set X.Ω) (W' : LatticeDirection d.M → ℝ≥0 → X.Ω → ℝ), FamFacts X N W' (a i) (a (i + 1)) := by
    intro i
    obtain ⟨N, W', hNm, hN0, hBr, hWc, hoff, hdata⟩ := exists_stretchStop haug hrc hex (walkMatrix d.c d.Λ) hL hLℓ
      X.hLaw.2.1 X.hY X.hYH (ha (Nat.le_succ i)) (hs0 i)
    exact ⟨N, W', ⟨hNm, hN0, hBr, hWc, hoff, hdata⟩⟩
  choose N W' hW using h
  exact ⟨N, W', hW⟩

/-- **On `E'_i` the value at `a_i` is the right value** (the clauses at `a_i⁺` give a right branch for every `j ≤ j_fin`),
off the null set of `W' i`: the start value of `stretch_pack`. -/
lemma xval_eq_of_mem_gridC {W' : Fam X} {a : ℕ → ℝ≥0} {i : ℕ} {ω : X.Ω} (hoff : ∀ k t, W' i k t ω = X.What k t ω)
    (hC : ω ∈ gridC X W' a i) (Cf : ℝ) {j : ℕ} (hj : j ≤ d.jfin) :
    X.xval Cf j (a i) ω = d.val Cf j (a i) (M8.comparisonPath d.ℓ d.ℓin (X.Hhat ω) (X.Ytilde ω) (a i)) := by
  have h : clauseW d.c d.𝒬 d.E d.ℓ d.ℓin d.μ d.qpol d.qStar (W' i) X.What X.Ytilde (a i) (a i) ω := hC
  rw [clauseW, clausePath_eq_freePath hoff, freePath_start] at h
  obtain ⟨g, hg, -⟩ := h j hj
  unfold Setting.xval
  split_ifs with h'
  · rfl
  · exact absurd ⟨g, hg⟩ h'

end QD.M8Square
