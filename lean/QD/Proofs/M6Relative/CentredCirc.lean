module

public import QD.Proofs.M6Relative.RealBoxes

/-!
# Lemma 10.7, Step 2: the box increments of `C°_{τ'}`

"For each box `Λ'` let `Y_{Λ'}` be the increment obtained by integrating only the coefficients assigned to that box, for either
centered expression." Itô's formula (`state_ito`) for `Φ = C°_{τ'}` as a map of `(v, 𝒴)` (`U = univ`), then the generic box
decomposition `boxes_of_decomp` (`RealBoxes.lean`): each box increment has zero row and column sums, and they add up to the
increment of `C°_{τ'}` from the start `s₀` to every live time before the horizon `s'` (`circ_boxes`). The hypotheses `hgood`,
`hzero` come from `circ_hyps` (`CentredZero.lean`), `hint` from `rootDrift_integrable` (`CentredCont.lean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The box increments of `C°_{τ'}`** from `s₀` to every live time before the horizon `s'`. -/
theorem circ_boxes (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒢 : Finpartition Λ) (z : ℂ)
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    (σ : Ω → ℝ≥0) (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (gs : ℝ≥0 → Ω → Λ → ℂ) (s₀ s' : ℝ≥0)
    (hs : s₀ ≤ s') (hs' : (s' : ℝ) ≤ 1) {β : Type} [Fintype β] [DecidableEq β] (box : Root Λ → β)
    (hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))))
    (hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (∀ ι, HasZeroSums (Matrix.of (noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω))) ∧
      ∀ r, HasZeroSums (Matrix.of (rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r t ω)))
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ r : Root Λ, IntervalIntegrable
      (fun u : ℝ => rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r u.toNNReal ω) volume s₀ t) :
    ∃ (B : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)) (J : β → ℝ≥0 → Ω → (Λ → Λ → ℂ)),
      (∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι t ω => if box ι.root = b then B ι t ω else 0) (J b)) ∧
      (∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s' ∧ t ≤ σ ω then
        noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω else 0) ∧
      ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        circAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs t ω =
          circAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs s₀ ω +
            ∑ b, (J b t ω - J b s₀ ω +
              timeIntegral (fun u => boxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b u ω) s₀ t) ∧
        ∀ b, HasZeroSums (Matrix.of (J b t ω - J b s₀ ω +
          timeIntegral (fun u => boxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b u ω) s₀ t)) := by
  obtain ⟨B, N, hN, hB, hdec⟩ := state_ito hIto hCont hFormula hEx hcs hcs' ha hab hb' hΛ cd hcd hdeg hM z hzre hη0
    hη1 hW σ hσ gs s₀ s' hs hs' isOpen_univ
    (M7.centredCircMap (walkMatrix cd Λ) (cellAverage 𝒢) (1 - (s' : ℝ)) (specGap z (conj z)) (pairStar z))
    (QD.Lib.TransformLine.contDiff_centredCircMap _ _ _ _ _ (m := 2)).contDiffOn
    (by
      filter_upwards [hgood] with ω hω t h1 h2 h3
      exact ⟨(hω t h1 h2 h3).1, (hω t h1 h2 h3).2.1, (hω t h1 h2 h3).2.2, Set.mem_univ _⟩)
  obtain ⟨J, hJ, hrest⟩ := boxes_of_decomp hEx hW σ s₀ s'
    (B₀ := noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs)
    (Φ := circAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs)
    (D := rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs) hN hB hdec hzero hint box
  exact ⟨B, J, hJ, hB, hrest⟩

end QD.M6Relative
