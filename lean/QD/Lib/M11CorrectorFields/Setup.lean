module

public import QD.Lib.M11CorrectorFields.StatEst

/-!
# Library: the setting of the `L²` estimates from the facts of `EllipticClaim` (proof of Proposition 16.1)

`l2Setting_of`: an admissible law with translation invariant input law, the facts of `EllipticClaim` on the samples with
(C3)
(`QD.Lib.HomogStat.EllipticAt`), square integrability of `B_JF`, the polynomials `Φ_R`, locality of `sol` and the projection
bound give `L2Setting`. Also `E ∈ [lo, hi] ⊆ I_sym` (`mem_intervalSym_of_mem`).
-/

@[expose] public section

open MeasureTheory QD.Lib.StatField QD.Lib.HomogStat

namespace QD.Lib.M11CorrectorFields

/-- `[lo, hi] ⊆ I_sym` for `-2 < lo`, `hi < 2`. -/
lemma mem_intervalSym_of_mem {lo hi E : ℝ} (hlo : -2 < lo) (hhi : hi < 2) (hE : E ∈ Set.Icc lo hi) :
    E ∈ intervalSym (Set.Icc lo hi) := by
  have hb : BddAbove ((fun E : ℝ => |E|) '' Set.Icc lo hi) := (isCompact_Icc.image continuous_abs).bddAbove
  have h1 : |E| ≤ sSup ((fun E : ℝ => |E|) '' Set.Icc lo hi) := le_csSup hb (Set.mem_image_of_mem _ hE)
  have h2 : |E| ≤ 2 := by
    rw [abs_le]
    exact ⟨by linarith [hE.1], by linarith [hE.2]⟩
  have h3 : |E| ≤ bBulk (Set.Icc lo hi) := by
    rw [bBulk]
    linarith
  exact ⟨by linarith [neg_abs_le E], (le_abs_self E).trans h3⟩

variable {M : ℕ}

lemma isProbabilityMeasure_inputLaw {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep) :
    IsProbabilityMeasure (inputLaw μ : Measure (Input M)) := by
  have := hμ.1
  unfold inputLaw
  infer_instance

/-- **The setting of the `L²` estimates.** -/
lemma l2Setting_of {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ} (hμ : IsAdmissibleLaw μ cstar Rdep)
    (hinv : ∀ z, (inputLaw μ : Measure (Input M)).map (inputShift z) = inputLaw μ) {E J : ℝ} (hJ : 18 ≤ J)
    {sol : UpperSolMap M} (hsol : SolLocal sol) {ε : ℝ}
    (hell : ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) → EllipticAt sol E J cstar ε ω)
    (hES : ∀ F, L2Field (inputLaw μ : Measure (Input M)) F → L2Field (inputLaw μ) (statApply sol E J F))
    (hphi : ∀ R : ℕ, 2 ≤ R → (∀ t : ℝ, 0 ≤ t → t ≤ 12 → (phiRPoly R).eval t = phiR R t) ∧
      (phiRPoly R).natDegree ≤ 2 * R ∧ (phiRPoly R).eval 0 = 1)
    {Rmin Cp : ℝ} (hR2 : 2 ≤ Rmin) (hRrow : 2 * (rowRange J : ℝ) ≤ Rmin) (hCp : 0 ≤ Cp)
    (hproj : ProjBound (inputLaw μ : Measure (Input M)) Rmin Cp) :
    L2Setting (inputLaw μ : Measure (Input M)) sol E J (rangeN J) cstar Rmin Cp where
  prob := isProbabilityMeasure_inputLaw hμ
  shift := mp_shift hinv
  form := formSetting_of_avg (avgSetting_of hμ hinv (by linarith) hell hES) (by linarith [hμ.2.1])
  cs := hμ.2.1
  cs4 := by linarith [hμ.2.2.1]
  hJ := hJ
  solLocal := hsol
  phi := hphi
  Rmin2 := hR2
  Rrow := hRrow
  Cp0 := hCp
  proj := hproj

end QD.Lib.M11CorrectorFields
