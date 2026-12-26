module

public import QD.Proofs.M6Relative.CentredBoxes
public import QD.Proofs.M6Relative.RealState

/-!
# Lemma 10.7 at `η = 0`, Step 2: the box increments of `𝒞_{τ'}`

"Both the row and column sums of each noise coefficient and of each separate group drift of `C°_{τ'}` and `𝒞_{τ'}` vanish. …
For each box `Λ'` let `Y_{Λ'}` be the increment obtained by integrating only the coefficients assigned to that box, for either
centered expression."

`boxes_of_decomp` is the step for any process `Φ` with an Itô decomposition `Φ_t = Φ_{s₀} + N_t + ∫ ∑_r D_r` on the live times
`s₀ ≤ t ≤ s' ∧ σ` whose integrand is a live-time cut-off of coefficients `B₀` with zero sums, and whose root drifts `D_r` have
zero sums and are integrable: the noise is split by the box of the root of each direction (`ito_boxes`), the drift by the box of
each root, and each box increment `J_b(t) - J_b(s₀) + ∫_{s₀}^t D_b` has zero
row and column sums. `real_boxes` applies it to `𝒞_{τ'}` of the state
(`comparison_ito`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M6Relative

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Box increments of a decomposed process** with zero sums of its coefficients at the live times. -/
theorem boxes_of_decomp (hEx : QD.ItoIntegralExists.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (σ : Ω → ℝ≥0)
    (s₀ s' : ℝ≥0) {B B₀ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)} {N Φ : ℝ≥0 → Ω → (Λ → Λ → ℂ)}
    {D : Root Λ → ℝ≥0 → Ω → (Λ → Λ → ℂ)} (hN : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) B N)
    (hB : ∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s' ∧ t ≤ σ ω then B₀ ι t ω else 0)
    (hdec : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      Φ t ω = Φ s₀ ω + N t ω + timeIntegral (fun u => ∑ r : Root Λ, D r u ω) s₀ t)
    (hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (∀ ι, HasZeroSums (Matrix.of (B₀ ι t ω))) ∧ ∀ r, HasZeroSums (Matrix.of (D r t ω)))
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ r : Root Λ,
      IntervalIntegrable (fun u : ℝ => D r u.toNNReal ω) volume s₀ t)
    {β : Type} [Fintype β] [DecidableEq β] (box : Root Λ → β) :
    ∃ J : β → ℝ≥0 → Ω → (Λ → Λ → ℂ),
      (∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι t ω => if box ι.root = b then B ι t ω else 0) (J b)) ∧
      ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        Φ t ω = Φ s₀ ω + ∑ b, (J b t ω - J b s₀ ω +
          timeIntegral (fun u => ∑ r ∈ Finset.univ.filter (fun r => box r = b), D r u ω) s₀ t) ∧
        ∀ b, HasZeroSums (Matrix.of (J b t ω - J b s₀ ω +
          timeIntegral (fun u => ∑ r ∈ Finset.univ.filter (fun r => box r = b), D r u ω) s₀ t)) := by
  classical
  have hWc := QD.Lib.ItoTools.brownian_subfamily hW (QD.Lib.toLattice_injective (Λ := Λ) (M := M))
  obtain ⟨J, hJ, hsum⟩ := ito_boxes hEx hWc hN (fun ι : CubeDirection Λ M => box ι.root)
  have hJz : ∀ b, ∀ᵐ ω ∂P, ∀ t, HasZeroSums (Matrix.of (J b t ω)) := fun b => by
    refine ae_hasZeroSums_of_ae hEx hWc (hJ b) ?_
    filter_upwards [hB, hzero] with ω hBω hcω ι t
    change HasZeroSums (Matrix.of (if box ι.root = b then B ι t ω else 0))
    split_ifs
    · rw [hBω ι t]
      split_ifs with hl
      · exact (hcω t hl.1 hl.2.1 hl.2.2).1 ι
      · exact hasZeroSums_zero
    · exact hasZeroSums_zero
  refine ⟨J, hJ, ?_⟩
  have hJz' : ∀ᵐ ω ∂P, ∀ b t, HasZeroSums (Matrix.of (J b t ω)) := ae_all_iff.2 hJz
  filter_upwards [hdec, hsum, hint, hzero, hJz'] with ω hd hs hi hc hz t h1 h2 h3
  have hbi : ∀ b, IntervalIntegrable
      (fun u : ℝ => ∑ r ∈ Finset.univ.filter (fun r => box r = b), D r u.toNNReal ω) volume s₀ t := by
    intro b
    have h := IntervalIntegrable.sum (Finset.univ.filter (fun r => box r = b)) (fun r _ => hi t h1 h2 h3 r)
    rw [Finset.sum_fn] at h
    exact h
  have hJ0 : ∑ b, J b s₀ ω = 0 := by
    have e := hd s₀ le_rfl (h1.trans h2) (h1.trans h3)
    rw [timeIntegral, intervalIntegral.integral_same, add_zero] at e
    rw [hs s₀]
    simpa using e
  refine ⟨?_, fun b => ?_⟩
  · refine (hd t h1 h2 h3).trans ?_
    rw [show (fun u => ∑ r : Root Λ, D r u ω) =
        fun u => ∑ b, ∑ r ∈ Finset.univ.filter (fun r => box r = b), D r u ω from
      funext fun u => (Finset.sum_fiberwise Finset.univ box _).symm]
    rw [timeIntegral, intervalIntegral.integral_finsetSum fun b _ => hbi b, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hJ0, sub_zero, ← hs t, add_assoc]
    rfl
  · have hsub : HasZeroSums (Matrix.of (J b t ω - J b s₀ ω)) := by
      rw [← Matrix.of_sub_of]
      exact ⟨by rw [Matrix.sub_mulVec, (hz b t).1, (hz b s₀).1, sub_zero],
        by rw [Matrix.vecMul_sub, (hz b t).2, (hz b s₀).2, sub_zero]⟩
    have hd0 : HasZeroSums (Matrix.of (timeIntegral
        (fun u => ∑ r ∈ Finset.univ.filter (fun r => box r = b), D r u ω) s₀ t)) := by
      refine hasZeroSums_timeIntegral h1 fun u hu1 hu2 => ?_
      have hl := hc u hu1 (hu2.trans h2) (hu2.trans h3)
      exact hasZeroSums_sum _ fun r _ => hl.2 r
    exact hasZeroSums_add hsub hd0

section Path

variable (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (z : ℂ) (s' : ℝ) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
  (gs : ℝ≥0 → Ω → Λ → ℂ)

/-- `𝒞_{τ'}` (`τ' = 1 - s'`, `Δ = 0`) of the state `(v_t, 𝒴_t)` along the path. -/
noncomputable def compAt (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  M7.comparisonMap S 𝒬 (1 - s') 0 (pairStar z) (M7.contPoint S t s' (pathG S W z gs t ω) (pathG S W z gs t ω)ᴴ)

/-- The noise coefficient of `𝒞_{τ'}` in the direction `ι` along the path. -/
noncomputable def compNoiseAt (ι : CubeDirection Λ M) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (M7.comparisonNoise S 𝒬 0 (pairStar z) t s' (pathG S W z gs t ω) (pathG S W z gs t ω)ᴴ ι)

/-- The drift of `𝒞_{τ'}` from the root `r` along the path. -/
noncomputable def compRootDriftAt (r : Root Λ) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (M7.comparisonRootDrift S 𝒬 0 (pairStar z) t s' (pathG S W z gs t ω) (pathG S W z gs t ω)ᴴ r)

/-- The drift of `𝒞_{τ'}` from the roots of the box `b` along the path. -/
noncomputable def compBoxDrift {β : Type*} [DecidableEq β] (box : Root Λ → β) (b : β) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  ∑ r ∈ Finset.univ.filter (fun r => box r = b), compRootDriftAt S 𝒬 z s' W gs r t ω

end Path

/-- **The box increments of `𝒞_{τ'}`** from `s₀` to every live time before the horizon `s'`, where the inverse of
(10.28) exists: they have zero row and column sums and add up to the increment of `𝒞_{τ'}`. -/
theorem real_boxes (hIto : QD.M2Ito.Stmt) (hCont : QD.M2Continuation.Stmt) (hFormula : QD.ItoFormula.Stmt)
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
        (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ * cplx (walkMatrix cd Λ))) ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation (walkMatrix cd Λ) (s' - t)
        (twoRes (pathG (walkMatrix cd Λ) W z gs t ω) (pathG (walkMatrix cd Λ) W z gs t ω)ᴴ) *
          (1 - cplx (walkMatrix cd Λ)))))
    (hzero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
      (∀ ι, HasZeroSums (Matrix.of (compNoiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω))) ∧
      ∀ r, HasZeroSums (Matrix.of (compRootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r t ω)))
    (hint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → t ≤ s' → t ≤ σ ω → ∀ r : Root Λ, IntervalIntegrable
      (fun u : ℝ => compRootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs r u.toNNReal ω) volume s₀ t) :
    ∃ (B : CubeDirection Λ M → ℝ≥0 → Ω → (Λ → Λ → ℂ)) (J : β → ℝ≥0 → Ω → (Λ → Λ → ℂ)),
      (∀ b, IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι t ω => if box ι.root = b then B ι t ω else 0) (J b)) ∧
      (∀ᵐ ω ∂P, ∀ ι t, B ι t ω = if s₀ ≤ t ∧ t ≤ s' ∧ t ≤ σ ω then
        compNoiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs ι t ω else 0) ∧
      ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → t ≤ s' → t ≤ σ ω →
        compAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs t ω =
          compAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs s₀ ω +
            ∑ b, (J b t ω - J b s₀ ω +
              timeIntegral (fun u => compBoxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b u ω) s₀ t) ∧
        ∀ b, HasZeroSums (Matrix.of (J b t ω - J b s₀ ω +
          timeIntegral (fun u => compBoxDrift (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs box b u ω) s₀ t)) := by
  obtain ⟨B, N, hN, hB, hdec⟩ := comparison_ito hIto hCont hFormula hEx hcs hcs' ha hab hb' hΛ cd hcd hdeg hM z hzre
    hη0 hη1 hW σ hσ gs s₀ s' hs hs' (cellAverage 𝒢) 0 (pairStar z) hgood
  obtain ⟨J, hJ, hrest⟩ := boxes_of_decomp hEx hW σ s₀ s' (B₀ := compNoiseAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs)
    (Φ := compAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs)
    (D := compRootDriftAt (walkMatrix cd Λ) (cellAverage 𝒢) z s' W gs) hN hB hdec hzero hint box
  exact ⟨B, J, hJ, hB, hrest⟩

end QD.M6Relative
