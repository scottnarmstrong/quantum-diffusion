module

public import QD.Proofs.M6Relative.RealPath
public import QD.Proofs.M6Relative.RealHco
public import QD.Proofs.M6Relative.RealZero
public import QD.Proofs.M6Relative.CentredZero

/-!
# Lemma 10.7 at `η = 0`: everything `horizon_run` reads at one time

`compAt_eq`: on the solution, the process `compAt` of `real_boxes` is `compData` of the data at `t` at the horizon `s'`.
`real_time`: at a time `t ∈ [s₀, s']` with the data `RealPt` and the hypotheses `LocHyps` of Lemma 7.10 at both scales, the
two invertibility conditions of `real_boxes` (from the `NormInv`s), the zero sums of every noise coefficient and root drift
(`comparison_zero_sums`) and, for every cell of side `ℓ`, the six coefficient bounds of `horizon_run`: uncut (`real_uncut`, with
`h(t) ≤ h_max`) and the middle and outer cuts (`real_cuts`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.M6Path

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- On the solution, the process `compAt` is `compData` of the data at `t`, at the horizon `s'`. -/
lemma compAt_eq (cd : Cond) (𝒢 : Finpartition Λ) (E s' : ℝ) {Ω : Type*} (W : LatticeDirection M → ℝ≥0 → Ω → ℝ)
    (gs : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω)
    (hg : ∀ x, gs t ω x = siteTrace (pathG (walkMatrix cd Λ) W ⟨E, 0⟩ gs t ω) x) :
    compAt (walkMatrix cd Λ) (cellAverage 𝒢) ⟨E, 0⟩ s' W gs t ω =
      Matrix.of.symm (compData cd Λ 𝒢 E t (hermitianBM (walkMatrix cd Λ) W t ω) (gs t ω) s') := by
  unfold compAt pathG
  rw [contPoint_eq _ _ _ _ _ _ hg]
  rfl

/-- **Everything `horizon_run` reads at one time** `t ∈ [s₀, s']`, for the cells of side `ℓ`. -/
theorem real_time (hCanc : QD.M2Cancellation.Stmt) {cstar a b' K A p₁ q₁ Cp₁ C₁ p₂ q₂ Cp₂ C₂ : ℝ}
    (h₁ : RealLoc cstar a b' K A p₁ q₁ Cp₁ C₁) (h₂ : RealLoc cstar a b' K A p₂ q₂ Cp₂ C₂) (hcs : 0 < cstar)
    (hcs' : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b') (hb' : b' < 2) {n : ℕ} (hΛ : IsCubeOfSide Λ n) {cd : Cond}
    (hcd : ∀ x j, cstar ≤ cd x j) (hdeg : ∀ x, cd.degree x ≤ 1 / 2) (hM : 1 ≤ M) {E : ℝ} (hE : E ∈ Set.Icc a b')
    {s₀ t s' C ε K₀ CH Cpos Cpr q hmax : ℝ} (hs₀ : 0 ≤ s₀) (h0t : s₀ ≤ t) (hts : t ≤ s') (hs1 : s' < 1)
    (hδH : (s' - s₀) * (1 - s₀)⁻¹ ≤ 3 / 4) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 256) (hεc : ε ≤ (mscOf ⟨E, 0⟩).im)
    (hK₀ : 1 ≤ K₀) (hhm : heightLength (1 - t) 0 ≤ hmax) {H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (hpt : RealPt cd Λ E t C ε K₀ CH Cpos Cpr q H' g) {Wt₁ Wt₂ w₁ w₂ : ℝ} (hW₁ : 2 ≤ Wt₁) (hW₂ : 2 ≤ Wt₂)
    (hM₁ : (M : ℝ) ≤ Wt₁ ^ K) (hM₂ : (M : ℝ) ≤ Wt₂ ^ K) (hw₁ : 1 ≤ w₁) (hw₂ : 1 ≤ w₂)
    (l₁ : LocHyps cd Λ Wt₁ K A q₁ w₁ E t s' H' g) (l₂ : LocHyps cd Λ Wt₂ K A q₂ w₂ E t s' H' g)
    {ℓ D₁ D₂ : ℕ} (hℓ : 0 < ℓ) (hD : D₁ ≤ D₂)
    (hL₁ : Cp₁ * (w₁ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₁) ^ C₁ ≤ D₁)
    (hL₂ : Cp₂ * (w₂ + M3.gridDiameter (M6.singletonGrid Λ)) * (1 + Real.log Wt₂) ^ C₂ ≤ D₂) :
    let S := walkMatrix cd Λ
    let G := shiftedResolvent H' S t ⟨E, 0⟩ g
    let N := M7.comparisonNoise S (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) t s' G Gᴴ
    let R := M7.comparisonRootDrift S (cellAverage (M6.singletonGrid Λ)) 0 (pairStar ⟨E, 0⟩) t s' G Gᴴ
    (IsUnit (1 - ((s' - t : ℝ) : ℂ) • (twoRes G Gᴴ * cplx S)) ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - t) (twoRes G Gᴴ) * (1 - cplx S)))) ∧
    ((∀ ι, HasZeroSums (N ι)) ∧ ∀ r, HasZeroSums (R r)) ∧
    ∀ b : Cell Λ ℓ,
      familyVariance (fun ι => (Matrix.of (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0) :
        Matrix Λ Λ ℂ)) ≤ realVar (mscOf ⟨E, 0⟩).im K₀ hmax M ∧
      ‖(Matrix.of (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r)) : Matrix Λ Λ ℂ)‖ ≤
        realDrift (mscOf ⟨E, 0⟩).im K₀ hmax M ∧
      familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
          (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
        5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₁ ^ (-p₁)) ^ 2 ∧
      ‖(Matrix.of (midCut (cellBox ℓ D₁ b.1) (cellBox ℓ D₂ b.1)
          (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
        4 * ℓ ^ 3 * (2 * Wt₁ ^ (-p₁)) ∧
      familyVariance (fun ι : CubeDirection Λ M => (Matrix.of (outCut (cellBox ℓ D₂ b.1)
          (if rootCell ℓ ι.root = b then Matrix.of.symm (N ι) else 0)) : Matrix Λ Λ ℂ)) ≤
        5 * M ^ 2 * (4 * ℓ ^ 3) * (2 * Wt₂ ^ (-p₂)) ^ 2 ∧
      ‖(Matrix.of (outCut (cellBox ℓ D₂ b.1)
          (∑ r ∈ Finset.univ.filter (fun r => rootCell ℓ r = b), Matrix.of.symm (R r))) : Matrix Λ Λ ℂ)‖ ≤
        4 * ℓ ^ 3 * (2 * Wt₂ ^ (-p₂)) := by
  intro S G N R
  have hE2 : |E| < 2 := abs_lt.2 ⟨ha.trans_le hE.1, hE.2.trans_lt hb'⟩
  have ht0 : 0 ≤ t := hs₀.trans h0t
  have ht1 : t < 1 := lt_of_le_of_lt hts hs1
  have hδt : (s' - t) * (1 - t)⁻¹ ≤ 3 / 4 := by
    have := ratio_antitone (η := 0) h0t (by linarith) (by simpa using hδH)
    simpa using this
  obtain ⟨hat, hH, hbr, hjac, htr, htd, hno, hdr⟩ := hpt
  have hm := (mscOf_facts (z := ⟨E, 0⟩) hE2 le_rfl zero_le_one).2
  have hK0 : 0 ≤ K₀ := by linarith
  have hh0 : 0 ≤ heightLength (1 - t) 0 := (Real.rpow_pos_of_pos (by linarith) _).le
  have hvs : ((1 - s' : ℝ) : ℂ) * pairStar ⟨E, 0⟩ ≠ 0 := by
    rw [pairStar_eq]
    refine mul_ne_zero ?_ ?_ <;> norm_cast
    · linarith
    · exact hm.ne'
  refine ⟨⟨l₁.2.2.2.1.1, l₁.2.2.2.2.2.2.1⟩, comparison_zero_sums hCanc hcs hcs' ha hab hb' hΛ hcd hdeg hM _ hE ht0 hts
    hs1 hδt hH hbr hjac hε0 hε hat.dist, fun b => ?_⟩
  obtain ⟨u1, u2⟩ := real_uncut hcs hcd hdeg hE2 ht0 hts hs1 hδt hε0 hε hεc hK₀ hM hat.sol.2 hat.close hat.dist htr htd
    hno hdr (rootCell ℓ) b
  obtain ⟨c1, c2, c3, c4⟩ := real_cuts h₁ h₂ hW₁ hW₂ hΛ cd hcd hdeg hM hM₁ hM₂ hE ht0 hts hs1.le H' g hH hbr hvs hw₁ hw₂
    l₁ l₂ hℓ hD hL₁ hL₂ b
  exact ⟨u1.trans (realVar_mono hm hK0 hh0 hhm), u2.trans (realDrift_mono hm hK0 hh0 hhm), c1, c2, c3, c4⟩

end QD.M6Relative
