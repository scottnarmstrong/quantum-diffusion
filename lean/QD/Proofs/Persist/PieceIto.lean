module

public import QD.Statements.M2.M2Ito
public import QD.Proofs.Persist.LiveCond
public import QD.Lib.PersistShared

/-!
# Persistence: Lemma 6.1 on a piece between corrections

Proposition 8.11, Lemma 8.20 ("Between inserted corrections the input has the Brownian differential of Section 6 ... We use
(6.5) for `G`"). On a piece `[a, b]` the input is `H_t = H_a + ∑_ι (W_ι(t) - W_ι(a)) V_ι` with no input
drift. Given the live condition (`QD.Persist.LiveOK`) up to a stopping time, Lemma 6.1 gives a progressive version of the
input and the trace field, the Itô integral of the noise coefficients of `G` and the Itô form of `G` with the drift `𝒲`
(`QD.resolventDrift`; the input drift vanishes).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Lemma 6.1 on a piece without corrections.** -/
theorem piece_ito (hM2 : QD.M2Ito.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a₀ b₀ : ℝ}
    (ha₀ : -2 < a₀) (hab₀ : a₀ ≤ b₀) (hb₀ : b₀ < 2) {n : ℕ} (hcube : IsCubeOfSide Λ n) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M) {z : ℂ} (hzre : z.re ∈ Set.Icc a₀ b₀)
    (hzim : 0 ≤ z.im) (hzim1 : z.im ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {a b : ℝ≥0} (hab : a ≤ b) (hb1 : (b : ℝ) ≤ 1) {σ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime ℱ σ)
    {Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHs : Measurable[ℱ a] Hs) (hHerm : ∀ ω, (Hs ω).IsHermitian)
    {gp : ℝ≥0 → Ω → Λ → ℂ} :
    let S := walkMatrix c Λ
    let Hp : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
      Hs ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (Hp t ω) S t z (gp t ω)
    let live : ℝ≥0 → Ω → Prop := fun t ω => a ≤ t ∧ t ≤ b ∧ (t : WithTop ℝ≥0) ≤ σ ω
    (∀ᵐ ω ∂P, ∀ t, live t ω → LiveOK S z (Hp t ω) t (gp t ω)) →
    ∃ (H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : ℝ≥0 → Ω → Λ → ℂ),
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧ IsStronglyProgressive ℱ g₀ ∧
      (∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = Hp t ω ∧ g₀ t ω = gp t ω) ∧
      ∃ NG : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
          (fun ι s ω => {ω' | live s ω'}.indicator
            (fun ω' => resolventNoise S s (shiftedResolvent (H₀ s ω') S s z (g₀ s ω')) ι) ω) NG ∧
        ∀ᵐ ω ∂P, ∀ t, live t ω →
          IntervalIntegrable (fun s : ℝ => Matrix.of.symm (resolventDrift S s.toNNReal (G s.toNNReal ω))) volume a t ∧
          G t ω = G a ω + (NG t ω - NG a ω) +
            Matrix.of (timeIntegral (fun s => Matrix.of.symm (resolventDrift S s (G s ω))) a t) := by
  intro S Hp G live hlive
  have hHa : ∀ ω, Hp a ω = Hs ω := fun ω => by simp [Hp]
  have hHam : Measurable[ℱ a] (Hp a) := by
    have : Hp a = Hs := funext hHa
    rw [this]; exact hHs
  have hdr : IsStronglyProgressive ℱ (fun (_ : ℝ≥0) (_ : Ω) =>
      Matrix.of.symm (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) :=
    isStronglyProgressive_const ℱ _
  have hinc : ∀ᵐ ω ∂P, ∀ t, a ≤ t → t ≤ b →
      Hp t ω = Hp a ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice a ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm
          ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s ω)) a t) := by
    refine Filter.Eventually.of_forall fun ω t _ _ => ?_
    have e0 : Matrix.of (timeIntegral (fun s => Matrix.of.symm
        ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s ω)) a t) = 0 := by
      simp [timeIntegral]
    rw [e0, add_zero, hHa]
  have hlive' : ∀ᵐ ω ∂P, ∀ t, live t ω →
      (if 0 < z.im then IsUpperSolution (Hp t ω) S t z (gp t ω) else IsPositiveBranch (Hp t ω) S t z.re (gp t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (G t ω) (G t ω) * cplx S)) := by
    filter_upwards [hlive] with ω hω t ht
    exact hω t ht
  obtain ⟨H₀, g₀, hH₀, hg₀, heq, hrest⟩ := hM2 cstar hc0 hc1 a₀ b₀ ha₀ hab₀ hb₀ n Λ hcube c hc hdeg M hM z
    hzre hzim hzim1 Ω mΩ P ℱ W hW a b σ hab hb1 hσ Hp (fun _ _ => 0) gp hHam
    (Filter.Eventually.of_forall fun ω => by rw [hHa]; exact hHerm ω) hdr (fun _ _ => Matrix.isHermitian_zero)
    (Filter.Eventually.of_forall fun ω t => by simp) hinc hlive'
  obtain ⟨NG, Ng, hNG, hNg, hform⟩ := hrest
  refine ⟨H₀, g₀, hH₀, hg₀, heq, NG, hNG, ?_⟩
  filter_upwards [hform] with ω hω t ht
  obtain ⟨h1, -, h3, -⟩ := hω t ht
  simp only [QD.Lib.PersistShared.inputDrift_zero, add_zero] at h1 h3
  exact ⟨h1, h3⟩

end QD.Persist
