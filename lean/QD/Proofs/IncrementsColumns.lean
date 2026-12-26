module

public import QD.Proofs.IncrementsColumns.Positive
public import QD.Proofs.IncrementsColumns.Zero
public import QD.Statements.M15.IncrementsColumns
public import QD.Statements.P1.Moments
public import QD.Statements.M7.Propagation

/-!
# Lemma 20.3 (spatial moments of columns)

The second moment of the weighted columns of the resolvent is the Ward identity and
Proposition 15.3 for `k = 0` (`Zero`), and for `k ≥ 1` the induction, Proposition 11.6 and Proposition 15.1 on cubes with
annular sums
(`Positive`). The multiplier bound follows from it by the Helffer–Sjöstrand formula (`Multiplier`). The inputs Proposition
1.1 and
Proposition 11.1 are not used.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate ENNReal

namespace QD.IncrementsColumns

/-- **Lemma 20.3.** -/
theorem proof : QD.PCut.Stmt → QD.Longprofile.Stmt → QD.Moments.Stmt → QD.PPositivity.Stmt → QD.Propagation.Stmt →
    QD.Induction.Stmt → QD.BrownianFamilyExists.Stmt → QD.IncrementsColumns.Stmt := by
  intro hPC hLP _ hPP _ hInd hBM cstar hc0 hc1 a b ha hab hb Lb k
  obtain ⟨p, hpd⟩ : ∃ t : ℝ, t = if k = 0 then 1 else (k : ℝ) + 3 / 2 := ⟨_, rfl⟩
  have hres : ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ M : ℕ, M₀ ≤ M → ∃ CR : ℝ, 0 ≤ CR ∧
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ x₀ : Site,
        ResolventMoment (hamLaw M c) (fun x => (1 + Site.norm (x - x₀)) ^ (2 * k)) x₀ a b CR p := by
    by_cases hk : k = 0
    · rw [hpd, ite_eq_left hk]
      subst hk
      simp only [mul_zero, pow_zero]
      exact resolvent_moment_zero hPC hPP hBM hc0 hc1 ha hab hb
    · rw [hpd, ite_eq_right hk]
      exact resolvent_moment_weighted hPC hLP hInd hBM hc0 hc1 ha hab hb k
  have hp : p ≤ 2 * ((k : ℝ) + 3) := by
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [hpd]
    split_ifs <;> linarith only [hk0]
  obtain ⟨Cm, hCm, hmult⟩ := lintegral_tsum_filterMass_le k |Lb| (abs_nonneg _)
  obtain ⟨M₀, hM₀, hres⟩ := hres
  refine ⟨M₀, fun M hM => ?_⟩
  have hM1 : 1 ≤ M := hM₀.trans hM
  have hM0 : (0 : ℝ) < M := Nat.cast_pos.2 hM1
  obtain ⟨CR, hCR, hres⟩ := hres M hM
  obtain ⟨C, hCd⟩ : ∃ t : ℝ, t = max CR (Cm * CR) := ⟨_, rfl⟩
  have hC : 0 ≤ C := hCd ▸ hCR.trans (le_max_left _ _)
  refine ⟨C, fun c hc hdeg Φf hΦ x₀ => ?_⟩
  intro wt
  obtain ⟨Ω, mΩ, P, ℱ, W, -, hW, -, -, -⟩ := hBM (LatticeDirection M) Unit (Measure.dirac ()) inferInstance
  have : IsProbabilityMeasure P := hW.1
  have hH := measurable_latticeBM_one hW c
  have hlaw : hamLaw M c = P.map fun ω => latticeBM c W 1 ω := QD.Lib.ResolventLimit.hamLaw_eq_map_latticeBM hW c
  have : IsProbabilityMeasure (hamLaw M c) := hlaw ▸ (Measure.isProbabilityMeasure_map_iff hH.aemeasurable).2 inferInstance
  have hg : ∀ᵐ A ∂hamLaw M c, QD.Lib.ResolventLimit.Good A := by
    rw [hlaw]
    exact (ae_map_iff hH.aemeasurable QD.Lib.ResolventLimit.measurableSet_good).2
      (ae_good_of_pcut hPC hc0 hc1 hc hdeg hM1 hW)
  have hgood := hg.and hΦ
  have hwt : ∀ x, 0 ≤ wt x := fun x => pow_nonneg (add_nonneg zero_le_one (norm_nonneg _)) _
  have hmom : ResolventMoment (hamLaw M c) wt x₀ a b CR p := hres c hc hdeg x₀
  refine ⟨fun η hη hη1 E hE => ?_, fun χ E δ K hχ hsupp hδ hδ1 hmem hderiv => ?_⟩
  · intro z bd s₁ s₂
    have hzre : z.re = E := by simp [z]
    have hzim : z.im = η := by simp [z]
    have hzim0 : z.im ≠ 0 := hzim ▸ hη.ne'
    have hbd : bd = C * η ^ (-p) := by
      change (if k = 0 then C * η⁻¹ else C * η ^ (-((k : ℝ) + 3 / 2))) = _
      rw [hpd]
      split_ifs
      · rw [Real.rpow_neg_one]
      · rfl
    have hbd0 : 0 ≤ bd := hbd ▸ mul_nonneg hC (Real.rpow_nonneg hη.le _)
    have key : ∀ w : ℂ, w.re ∈ Set.Icc a b → |w.im| = η → ∀ s : Mat M → Site → ℝ,
        (∀ᵐ A ∂hamLaw M c, ∀ x, s A x = wt x * hsNorm (colBlock w x₀ x A) ^ 2) →
        (∀ᵐ A ∂hamLaw M c, Summable (s A)) ∧ Integrable (fun A => (M : ℝ)⁻¹ * ∑' x, s A x) (hamLaw M c) ∧
          ∫ A, (M : ℝ)⁻¹ * ∑' x, s A x ∂hamLaw M c ≤ bd := by
      intro w hwre hwim s hs
      have hw0 : w.im ≠ 0 := abs_pos.1 (hwim ▸ hη)
      have e : ∀ (x : Site) (A : Mat M), hsNorm (colBlock w x₀ x A) ^ 2 = (M : ℝ) * mass w x₀ x A := by
        intro x A
        rw [← hsNorm_sq_colBlock, mul_inv_cancel_left₀ hM0.ne']
      refine summable_integrable_of_lintegral (hamLaw M c) s (fun A x => wt x * ((M : ℝ) * mass w x₀ x A))
        (inv_pos.2 hM0) (fun x => ((measurable_mass hw0 x₀ x).const_mul _).const_mul _)
        (fun A x => mul_nonneg (hwt x) (mul_nonneg hM0.le (mass_nonneg _ _ _ _)))
        (hs.mono fun A hA x => by rw [hA x, e]) hbd0 ?_
      have e2 : ∀ (A : Mat M) (x : Site), (M : ℝ)⁻¹ * (wt x * ((M : ℝ) * mass w x₀ x A)) = wt x * mass w x₀ x A := by
        intro A x
        rw [mul_left_comm (wt x), inv_mul_cancel_left₀ hM0.ne']
      simp only [e2]
      refine (hmom w hwre (hwim ▸ hη) (hwim ▸ hη1)).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [hwim, hbd]
      exact mul_le_mul_of_nonneg_right (hCd ▸ le_max_left _ _) (Real.rpow_nonneg hη.le _)
    constructor
    · refine key z (hzre ▸ hE) (by rw [hzim, abs_of_pos hη]) s₁ (hgood.mono fun A hA x => ?_)
      change wt x * hsNorm (siteBlock M (Φf A fun s => ((s : ℂ) - z)⁻¹) x x₀) ^ 2 = _
      rw [siteBlock_calculus hA.1 hA.2 hzim0]
    · refine key (conj z) ?_ ?_ s₂ (hgood.mono fun A hA x => ?_)
      · rw [Complex.conj_re, hzre]
        exact hE
      · rw [Complex.conj_im, abs_neg, hzim, abs_of_pos hη]
      change wt x * hsNorm (siteBlock M (ContinuousLinearMap.adjoint (Φf A fun s => ((s : ℂ) - z)⁻¹)) x x₀) ^ 2 = _
      rw [siteBlock_adjoint_calculus hA.1 hA.2 hzim0]
  · intro s₃
    have hw : Window χ E δ |Lb| a b K k := by
      refine ⟨hχ, fun θ hθ => ?_, hδ, hδ1, hmem, fun i hi => hderiv i ?_⟩
      · have h := hsupp hθ
        exact abs_le.2 ⟨(neg_le_neg (le_abs_self Lb)).trans h.1, h.2.trans (le_abs_self Lb)⟩
      · split_ifs <;> omega
    have hK : 0 ≤ K := (abs_nonneg _).trans (hw.deriv_le 0 (Nat.zero_le _) 0)
    obtain ⟨bd, hbdd⟩ : ∃ t : ℝ, t = C * K ^ 2 * δ ^ (2 - p) := ⟨_, rfl⟩
    have hbd : (if k = 0 then C * K ^ 2 * δ else C * K ^ 2 * δ ^ (1 / 2 - (k : ℝ))) = bd := by
      rw [hbdd, hpd]
      split_ifs
      · norm_num
      · congr 2
        ring
    rw [hbd]
    have hbd0 : 0 ≤ bd := hbdd ▸ mul_nonneg (mul_nonneg hC (sq_nonneg _)) (Real.rpow_nonneg hδ.le _)
    refine summable_integrable_of_lintegral (hamLaw M c) s₃
      (fun A x => wt x * ((M : ℝ) * filterMass χ E δ k x₀ x A)) (inv_pos.2 hM0)
      (fun x => ((measurable_filterMass hχ x₀ x).const_mul _).const_mul _)
      (fun A x => mul_nonneg (hwt x) (mul_nonneg hM0.le (filterMass_nonneg _ _ _)))
      (hgood.mono fun A hA x => ?_) hbd0 ?_
    · change wt x * hsNorm (siteBlock M (Φf A (filterFn χ E δ)) x x₀) ^ 2 = _
      rw [hsNorm_sq_filter hA.1 hA.2 hw hM1]
    have e2 : ∀ (A : Mat M) (x : Site),
        (M : ℝ)⁻¹ * (wt x * ((M : ℝ) * filterMass χ E δ k x₀ x A)) = wt x * filterMass χ E δ k x₀ x A := by
      intro A x
      rw [mul_left_comm (wt x), inv_mul_cancel_left₀ hM0.ne']
    simp only [e2]
    refine (hmult M (hamLaw M c) hg wt hwt x₀ a b CR p hCR hp hmom χ E δ K hw).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hbdd]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hδ.le _)
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (hCd ▸ le_max_right _ _) (sq_nonneg _)

end QD.IncrementsColumns
