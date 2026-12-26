module

public import QD.Lib.SliceFacts
public import QD.Proofs.M6Relative.CentredBoxes

/-!
# Lemma 10.7, Step 2: the zero sums of the coefficients of `C°_{τ'}` along the path (proof of Lemma 10.7)

"Both the row and column sums of each noise coefficient and of each separate group drift of `C°_{τ'}` … vanish. This is the
cancellation of Lemma 6.3." At one time `t ≤ s'` with `(s' - t)(1 - t + η)⁻¹ ≤ 3/4`, on the branch at `z`, with
the inverse Jacobian and the distance `(1 - t + |Δ|)‖X⁺_t - K⁺_t‖ ≤ ε ≤ 1/256`, `QD.Lib.SliceFacts.slice` (the pair `(z, z̄)`,
`ζ₁ = ζ₂ = z`, `g₁ = g₂ = g_t`) gives the zero sums of every noise coefficient and root drift of `C°_{τ'}` and the invertibility
of `1 - (s' - t)X⁺_t S` (`circ_zero_at`). Along the path these are the hypotheses `hgood`, `hzero` of `circ_boxes`
(`circ_hyps`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The ratio `(s' - t)/(1 - t + η)` decreases in `t` while `s' ≤ 1 + η` (here for `t` in the positive region). -/
lemma ratio_antitone {s₀ t s' η : ℝ} (h₀ : s₀ ≤ t) (hpos : 0 < 1 - t + η)
    (h : (s' - s₀) * (1 - s₀ + η)⁻¹ ≤ 3 / 4) : (s' - t) * (1 - t + η)⁻¹ ≤ 3 / 4 := by
  have hpos₀ : 0 < 1 - s₀ + η := by linarith
  rw [← div_eq_mul_inv, div_le_iff₀ hpos]
  rw [← div_eq_mul_inv, div_le_iff₀ hpos₀] at h
  nlinarith

/-- **Zero sums at one time**: `slice` for the pair `(z, z̄)` along the path. -/
lemma circ_zero_at (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒢 : Finpartition Λ) (z : ℂ)
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (gs : ℝ≥0 → Ω → Λ → ℂ) {t s' : ℝ≥0} (hts : t ≤ s') (hs' : (s' : ℝ) ≤ 1) (hs0 : z.im = 0 → (s' : ℝ) < 1)
    (hδH : ((s' : ℝ) - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4) (ω : Ω)
    (hbr : if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
      else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω))
    (hJ : IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
      (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))))
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hdist : (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
      (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ - walkKernel (walkMatrix cd Λ) t
        (if 0 < z.im then scStieltjes z else mscBoundary z.re)
        (conj (if 0 < z.im then scStieltjes z else mscBoundary z.re))) ≤ ε) :
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))) ∧
      (∀ ι, HasZeroSums (Matrix.of (noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω))) ∧
      ∀ r, HasZeroSums (Matrix.of (rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r t ω)) := by
  have hbr' : M4.IsStabilityBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω) := by
    by_cases h : 0 < z.im
    · simp only [h, ↓reduceIte] at hbr
      exact Or.inl hbr
    · simp only [h, ↓reduceIte] at hbr
      exact Or.inr ⟨le_antisymm (not_lt.1 h) hη0, hbr⟩
  have hpos : 0 < 1 - (t : ℝ) + z.im := by
    rcases hη0.lt_or_eq with h | h
    · have : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hts).trans hs'
      linarith
    · have : (t : ℝ) < 1 := (NNReal.coe_le_coe.2 hts).trans_lt (hs0 h.symm)
      linarith
  have hH : (hermitianBM (walkMatrix cd Λ) W t ω).IsHermitian := by
    rw [Lib.M6Path.hermitianBM_eq_input]
    exact Lib.M6Path.isHermitian_input _ _
  have h := QD.Lib.SliceFacts.slice hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM 𝒢 hzre hzre hη0 hη1 t.2
    (NNReal.coe_le_coe.2 hts) hs' hs0 hpos hδH hH (Complex.eta z).symm (Complex.eta z).symm hbr' hbr' rfl rfl hJ hJ
    rfl rfl hε hε' hdist
  exact ⟨h.1, h.2.2.1, h.2.2.2.1⟩

/-- **The hypotheses `hgood`, `hzero` of `circ_boxes`** from the branch, the inverse Jacobian and the distance at the live
times of `[s₀, s']`, when `(s' - s₀)(1 - s₀ + η)⁻¹ ≤ 3/4`. -/
lemma circ_hyps (hCanc : QD.M2Cancellation.Stmt) {cstar a b' : ℝ} (hcs : 0 < cstar) (hcs' : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) (cd : Cond)
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) (𝒢 : Finpartition Λ) (z : ℂ)
    (hzre : z.re ∈ Set.Icc a b') (hη0 : 0 ≤ z.im) (hη1 : z.im ≤ 1) {Ω : Type} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (gs : ℝ≥0 → Ω → Λ → ℂ) {s₀ s' : ℝ≥0}
    (hs' : (s' : ℝ) ≤ 1) (hs0 : z.im = 0 → (s' : ℝ) < 1) (hδH : ((s' : ℝ) - s₀) * (1 - s₀ + z.im)⁻¹ ≤ 3 / 4)
    {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 256)
    (hlive : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      (1 - t + ‖specGap z (conj z)‖) * matOpNorm (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ - walkKernel (walkMatrix cd Λ) t
          (if 0 < z.im then scStieltjes z else mscBoundary z.re)
          (conj (if 0 < z.im then scStieltjes z else mscBoundary z.re))) ≤ ε) :
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z (gs t ω)
        else IsPositiveBranch (hermitianBM (walkMatrix cd Λ) W t ω) (walkMatrix cd Λ) t z.re (gs t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω) * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes (pathG (walkMatrix cd Λ) W z gs t ω)
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ)))) ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (∀ ι, HasZeroSums (Matrix.of (noiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω))) ∧
      ∀ r, HasZeroSums (Matrix.of (rootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r t ω)) := by
  have key : ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → ((s' : ℝ) - t) * (1 - t + z.im)⁻¹ ≤ 3 / 4 := by
    intro t h1 h2
    have hpos : 0 < 1 - (t : ℝ) + z.im := by
      rcases hη0.lt_or_eq with h | h
      · have : (t : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 h2).trans hs'
        linarith
      · have : (t : ℝ) < 1 := (NNReal.coe_le_coe.2 h2).trans_lt (hs0 h.symm)
        linarith
    exact ratio_antitone (NNReal.coe_le_coe.2 h1) hpos hδH
  have hz := fun ω t (h1 : s₀ ≤ t) (h2 : t ≤ s') (hl : _ ∧ _ ∧ _) =>
    circ_zero_at hCanc hcs hcs' ha hab hb' hΛ cd hcd hdeg hM 𝒢 z hzre hη0 hη1 W gs h2 hs' hs0 (key t h1 h2) ω
      hl.1 hl.2.1 hε hε' hl.2.2
  refine ⟨?_, ?_⟩
  · filter_upwards [hlive] with ω hω t h1 h2 h3
    exact ⟨(hω t h1 h2 h3).1, (hω t h1 h2 h3).2.1, (hz ω t h1 h2 (hω t h1 h2 h3)).1⟩
  · filter_upwards [hlive] with ω hω t h1 h2 h3
    exact (hz ω t h1 h2 (hω t h1 h2 h3)).2

end QD.M6Relative
