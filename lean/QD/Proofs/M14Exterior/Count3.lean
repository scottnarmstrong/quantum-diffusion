module

public import QD.Proofs.M14Exterior.Candidate
public import QD.Proofs.M14Exterior.GammaCount
public import QD.Proofs.M14Exterior.FinalCount
public import QD.Statements.Background.CauchyInterlacing

/-!
# Lemma 19.6, Steps 2-3 on one candidate region

Outside an event of small probability (`candidate`), a count `q₁` of `Im Y` above `τ₁`
gives, through `pow_le_gamma`, the eigenvalue `λ₀` of `Φ` at the place `q₂`; the determinant bound of `candidate`; and,
through `count_of_minor`, the count `|I| - m` of `(Im Y)_{II}` above `τ` (`count_region`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder ENNReal

namespace QD.M14Exterior

variable {σ : Type} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- `Φ ⪰ 0` and `Im Y ⪰ 0`. -/
lemma posSemidef_gamma_imY {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian) {z : ℂ}
    (hz : 0 < z.im) (O : Finset ι) :
    (compressionGamma H z O).PosSemidef ∧ (matImPart (compressedResolvent H z O)).PosSemidef := by
  obtain ⟨hΓz, hN, -⟩ := QD.Lib.GammaImaginary.imaginary O hH hz
  have hΓ : (compressionGamma H z O).PosSemidef := by
    have h1 : (((z.im : ℝ) : ℂ) • (1 : Matrix O O ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 hz.le)
    simpa using hΓz.add h1
  refine ⟨hΓ, ?_⟩
  rw [hN]
  exact hΓ.conjTranspose_mul_mul_same _

/-- **Steps 2-3 for one region.** -/
theorem count_region (hPoly : QD.M5Polynomial.Stmt) (hMatch : QD.M5MatchingClaim.Stmt) (hCB : QD.CauchyBinet.Stmt)
    (hMin : QD.M5Minors.Stmt) (hE : QD.ExteriorPowerFormula.Stmt) (hP : QD.Products.Stmt)
    (hI : QD.CauchyInterlacing.Stmt) {cg Cg Cz : ℝ} (hcg : 0 < cg) (hC : cg ≤ Cg)
    {Δ : ℕ} (hMp : polyStart hPoly hcg hC Δ ≤ M) (hMm : momStart hMin Cz hcg hC Δ ≤ M) (G : SimpleGraph σ)
    [DecidableRel G.Adj] (hΔ : ∀ x, G.degree x ≤ Δ) (sd : σ × Fin M → σ × Fin M → ℝ)
    (hlaw : M5.IsBlockGaussianLaw G cg Cg M (gaussMatLaw sd)) {z : ℂ} (hz : 0 < z.im) (hzn : ‖z‖ ≤ Cz)
    (Ω : Finset σ) (I : Finset (orbitalsOf M Ω)) {q₁ q₂ m : ℕ} (hq₂ : 1 ≤ q₂)
    (hq₁₂ : q₂ ≤ q₁) (hm : m < I.card)
    (hpaths : ∀ J₀ : Finset (orbitalsOf M Ω), J₀.card = q₂ → HasDisjointPaths (orbitalGraph G Ω M) I J₀)
    {T₀ ε₀ lam τ₁ τ : ℝ} (hT₀ : 0 < T₀) (hε₀ : 0 < ε₀) (hlam : 0 ≤ lam) (hτ₁ : 0 ≤ τ₁) (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hlamτ : lam ^ (q₁ - q₂ + 1) * T₀ ^ 3 ≤ τ₁ ^ q₁) (hnum : T₀ * τ ^ m < lam ^ I.card * ε₀ ^ 2 / T₀ ^ 2) :
    ∃ Bad : Set (Matrix (σ × Fin M) (σ × Fin M) ℂ),
      gaussMatLaw sd Bad ≤ ENNReal.ofReal (2 * Real.exp (momConst hMin Cz hcg hC Δ * (M * Ω.card)) / T₀ ^ (1 / 8 : ℝ) +
        (q₂ : ℝ) ^ I.card * (Real.exp (polyConst hPoly hcg hC Δ * (M * Ω.card)) * ε₀ ^ (1 / 4 : ℝ))) ∧
      ∀ H : Matrix (σ × Fin M) (σ × Fin M) ℂ, H.IsHermitian → H ∉ Bad →
        q₁ ≤ eigCountAtLeast (matImPart (compressedResolvent H z (orbitalsOf M Ω))) τ₁ →
        I.card - m ≤ eigCountAtLeast (compress (matImPart (compressedResolvent H z (orbitalsOf M Ω))) I) τ := by
  by_cases hq₂M : q₂ ≤ M * Ω.card
  swap
  · refine ⟨∅, by simp, fun H _ _ hcnt => absurd ?_ hq₂M⟩
    have h1 := hcnt.trans (QD.Lib.CountFrames.eigCountAtLeast_le_card _ τ₁)
    rw [card_orbitalsOf] at h1
    omega
  obtain ⟨Bad, hBad, hgood⟩ := candidate hPoly hMatch hCB hMin hE hcg hC hMp hMm G hΔ sd hlaw hz hzn Ω I hq₂M hpaths
    hT₀ hε₀ hlam
  refine ⟨Bad, hBad, fun H hH hHB hcnt => ?_⟩
  obtain ⟨hY, hK, hdet⟩ := hgood H hH hHB
  obtain ⟨hΓ, hW⟩ := posSemidef_gamma_imY hH hz (orbitalsOf M Ω)
  have hpow := pow_le_gamma hP hH hz (orbitalsOf M Ω) hΓ hW hτ₁ hq₂ hq₁₂ hcnt
  have hY1 := QD.Lib.VarsigmaCont.one_le_vs (compressedResolvent H z (orbitalsOf M Ω))
  have hK1 := QD.Lib.VarsigmaCont.one_le_vs (compressionInverse H z (orbitalsOf M Ω))
  set x := eigDesc (compressionGamma H z (orbitalsOf M Ω)) q₂ with hx
  have hx0 : 0 ≤ x := by
    by_cases hc : q₂ ≤ Fintype.card (orbitalsOf M Ω)
    · exact (QD.Lib.PosProducts.eigDesc_nonneg_antitone hΓ hq₂ le_rfl hc).1
    · rw [hx]
      unfold eigDesc
      rw [dite_eq_right_iff.2 fun h => absurd h.2.2 hc]
  have hle : lam ≤ x := by
    have h1 : τ₁ ^ q₁ ≤ T₀ ^ 3 * x ^ (q₁ - q₂ + 1) := by
      refine hpow.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _))
      exact (mul_le_mul (pow_le_pow_left₀ (by linarith) hY 2) hK (by linarith) (by positivity)).trans_eq
        (by ring)
    have h2 : lam ^ (q₁ - q₂ + 1) ≤ x ^ (q₁ - q₂ + 1) := by
      have := hlamτ.trans h1
      rw [mul_comm] at this
      exact le_of_mul_le_mul_left this (pow_pos hT₀ 3)
    exact (pow_le_pow_iff_left₀ hlam hx0 (Nat.succ_ne_zero _)).1 h2
  have hmin := hdet hle
  have hvs : varsigma (matImPart (compressedResolvent H z (orbitalsOf M Ω))) ≤ T₀ :=
    (hP.1 _ _ hW).trans hY
  refine count_of_minor hI hW I hm hτ0 hτ1 (lt_of_le_of_lt ?_ (hnum.trans_le hmin))
  exact mul_le_mul_of_nonneg_right hvs (pow_nonneg hτ0 _)

end QD.M14Exterior
