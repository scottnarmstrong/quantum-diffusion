module

public import QD.Proofs.IncrementsColumns.Moment
public import QD.Statements.M10.PPositivity
public import QD.Lib.Walk

/-!
# Lemma 20.3: the columns of the resolvent for `k = 0`

The Ward identity bounds the column by `η⁻¹` times the diagonal block; below the height
`J₀^{-12}` the diagonal block has a bounded expectation (Proposition 15.3), and above it the trivial bound `η⁻²` suffices.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ENNReal NNReal

namespace QD.IncrementsColumns

/-- The second moment of the unweighted columns of the resolvent. -/
lemma resolvent_moment_zero (hPC : QD.PCut.Stmt) (hPP : QD.PPositivity.Stmt) (hBM : QD.BrownianFamilyExists.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ CR : ℝ, 0 ≤ CR ∧
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ x₀ : Site,
      ResolventMoment (hamLaw M c) (fun _ => 1) x₀ a b CR 1 := by
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h⟩ := hPP cstar hc0 hc1 ((a - 2) / 2) a b ((b + 2) / 2)
    (by linarith only [ha]) (by linarith only [ha]) hab (by linarith only [hb]) (by linarith only [hb])
  obtain ⟨p, hp, hqs, hm, hq0, hqm, h1, h2, Cemp, h3, h4, h5, h6⟩ :=
    QD.Lib.ParamsExist.exists_admissible ν₀max γ₂max hν hγ Cemp₀ qStar₀ m₀
  obtain ⟨-, C', hmom⟩ := h p hp hqs hm hq0 hqm h1 h2 Cemp h3 h4 h5 h6
  obtain ⟨M₁, Cm, hmom⟩ := hmom 1 le_rfl
  refine ⟨max M₁ 1, le_max_right _ _, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨e, he⟩ : ∃ t : ℝ, t = 12 * (M : ℝ) ^ (0.9 : ℝ) := ⟨_, rfl⟩
  refine ⟨max Cm 0 + Real.exp e, add_nonneg (le_max_right _ _) (Real.exp_pos _).le, fun c hc hdeg x₀ => ?_⟩
  obtain ⟨Ω, mΩ, P, ℱ, W, -, hW, -, -, -⟩ :=
    hBM (LatticeDirection M) Unit (Measure.dirac ()) inferInstance
  have : IsProbabilityMeasure P := hW.1
  have hg := ae_good_of_pcut hPC hc0 hc1 hc hdeg hM1 hW
  have hH := measurable_latticeBM_one hW c
  have hex : ∀ ω, ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
      QD.Lib.ResolventLimit.Good (latticeBM c W 1 ω) → IsBorelCalculus (hamOp (latticeBM c W 1 ω)).closure Φ := by
    intro ω
    by_cases g : QD.Lib.ResolventLimit.Good (latticeBM c W 1 ω)
    · obtain ⟨Φ, hΦ⟩ := g.exists_calculus
      exact ⟨Φ, fun _ => hΦ⟩
    · exact ⟨0, fun g' => absurd g' g⟩
  choose Φ hΦ using hex
  have hΦae : ∀ᵐ ω ∂P, IsBorelCalculus (hamOp (latticeBM c W 1 ω)).closure (Φ ω) := hg.mono fun ω g => hΦ ω g
  intro w hwre hwim hwim1
  obtain ⟨η, hη⟩ : ∃ t : ℝ, t = |w.im| := ⟨_, rfl⟩
  rw [← hη] at hwim hwim1 ⊢
  have hw0 : w.im ≠ 0 := abs_pos.1 (hη ▸ hwim)
  obtain ⟨hFm, hFint⟩ := (hmom M ((le_max_left _ _).trans hM) c hc hdeg Ω mΩ P ℱ W hW Φ hΦae x₀).1
  simp only [pow_one] at hFint
  rw [← he] at hFint hFm
  set F : Ω → ℝ≥0∞ := fun ω =>
    ⨆ E ∈ Set.Icc a b, ⨆ η ∈ Set.Ioc (0 : ℝ) (Real.exp (-e)),
      ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x₀ x₀) +
        matOpNorm (matImPart (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x₀ x₀))⁻¹) with hF
  have hmm : ∀ x, Measurable fun A : Mat M => ENNReal.ofReal (1 * mass w x₀ x A) := fun x =>
    ((measurable_mass hw0 x₀ x).const_mul _).ennreal_ofReal
  rw [QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c, lintegral_map (Measurable.tsum hmm) hH]
  have hpt : ∀ᵐ ω ∂P, ∑' x, ENNReal.ofReal (1 * mass w x₀ x (latticeBM c W 1 ω)) ≤
      ENNReal.ofReal η⁻¹ * (F ω + ENNReal.ofReal (Real.exp e)) := by
    refine hg.mono fun ω g => ?_
    have hη0 : ENNReal.ofReal η⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 (inv_pos.2 hwim)).ne'
    refine ENNReal.summable.tsum_le_of_sum_le fun S => ?_
    simp only [one_mul]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ => mass_nonneg _ _ _ _]
    rcases le_or_gt η (Real.exp (-e)) with hsmall | hbig
    · rcases eq_or_ne (F ω) ⊤ with htop | htop
      · rw [htop, top_add, ENNReal.mul_top hη0]
        exact le_top
      have hdiag : ∀ o, ‖QD.Lib.ResolventLimit.res w (x₀, o) (x₀, o) (latticeBM c W 1 ω)‖ ≤ (F ω).toReal := by
        intro o
        obtain ⟨z, hz⟩ : ∃ t : ℂ, t = (w.re : ℂ) + (η : ℂ) * Complex.I := ⟨_, rfl⟩
        have hzim : z.im ≠ 0 := by
          rw [hz]
          simpa using hwim.ne'
        have hwz : w = z ∨ w = conj z := by
          rcases le_or_gt 0 w.im with h | h
          · left
            rw [hz, hη, abs_of_nonneg h, Complex.re_add_im]
          · right
            rw [hz, hη, abs_of_neg h]
            apply Complex.ext <;> simp
        have hnorm : ‖QD.Lib.ResolventLimit.res w (x₀, o) (x₀, o) (latticeBM c W 1 ω)‖ =
            ‖QD.Lib.ResolventLimit.res z (x₀, o) (x₀, o) (latticeBM c W 1 ω)‖ := by
          rcases hwz with h | h
          · rw [h]
          · rw [h, ← conj_res g hzim, RCLike.norm_conj]
        have h1 : ‖QD.Lib.ResolventLimit.res z (x₀, o) (x₀, o) (latticeBM c W 1 ω)‖ ≤
            matOpNorm (latticeResolventBlock (Φ ω) z x₀ x₀) := by
          rw [QD.Lib.ResolventLimit.res_eq g (hΦ ω g) hzim]
          exact (QD.Lib.Walk.norm_entry_le_norm (latticeResolventBlock (Φ ω) z x₀ x₀) o o).trans_eq
            (Matrix.cstar_norm_def _)
        rw [hnorm]
        refine h1.trans ((ENNReal.ofReal_le_iff_le_toReal htop).1 ?_)
        rw [hF, hz]
        refine le_trans ?_ (le_iSup₂ (f := fun E (_ : E ∈ Set.Icc a b) => ⨆ η ∈ Set.Ioc (0 : ℝ) (Real.exp (-e)),
          ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x₀ x₀) +
            matOpNorm (matImPart (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x₀ x₀))⁻¹))
          w.re hwre)
        refine le_trans ?_ (le_iSup₂ (f := fun η (_ : η ∈ Set.Ioc (0 : ℝ) (Real.exp (-e))) =>
          ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω) ((w.re : ℂ) + (η : ℂ) * Complex.I) x₀ x₀) +
            matOpNorm (matImPart (latticeResolventBlock (Φ ω) ((w.re : ℂ) + (η : ℂ) * Complex.I) x₀ x₀))⁻¹))
          η ⟨hwim, hsmall⟩)
        exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (norm_nonneg _))
      have h2 := sum_mass_le_diag g hw0 x₀ S ENNReal.toReal_nonneg hdiag
      rw [← hη] at h2
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hwim.le), ENNReal.ofReal_toReal htop]
      exact mul_le_mul_right le_self_add _
    · have h2 := sum_mass_le g hw0 x₀ S
      rw [← hη] at h2
      refine (ENNReal.ofReal_le_ofReal h2).trans ?_
      have h3 : η⁻¹ ^ 2 ≤ η⁻¹ * Real.exp e := by
        rw [sq]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hwim.le)
        refine inv_le_of_inv_le₀ (Real.exp_pos _) ?_
        rw [← Real.exp_neg]
        exact hbig.le
      refine (ENNReal.ofReal_le_ofReal h3).trans ?_
      rw [ENNReal.ofReal_mul (inv_nonneg.2 hwim.le)]
      exact mul_le_mul_right le_add_self _
  refine (lintegral_mono_ae hpt).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const, lintegral_const,
    measure_univ, mul_one]
  have hCm : ∫⁻ ω, F ω ∂P ≤ ENNReal.ofReal (max Cm 0) :=
    hFint.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  refine (mul_le_mul_right (add_le_add hCm le_rfl) _).trans_eq ?_
  rw [← ENNReal.ofReal_add (le_max_right _ _) (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_nonneg.2 hwim.le),
    Real.rpow_neg_one, mul_comm]

end QD.IncrementsColumns
