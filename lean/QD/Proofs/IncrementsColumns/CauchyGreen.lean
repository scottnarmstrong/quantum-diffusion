module

public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lemma 20.3: the almost analytic extension and the Cauchy–Green formula

proof of Lemma 20.3. For a smooth `χ` the extension `χ̃(θ + ib) = ζ(b) ∑_{j ≤ k+3} (ib)^j/j! χ^{(j)}(θ)` has
`|∂̄χ̃| ≤ C ‖χ‖_{C^{k+4}} |b|^{k+3}`, and `χ(λ) = π⁻¹ ∫ ∂̄χ̃(w) (λ - w)⁻¹ dw`. The formula is proved in polar coordinates about
`λ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ContDiff Real

namespace QD.IncrementsColumns

/-- The formula of Cauchy–Green (Pompeiu) at a real point, for a compactly supported function with continuous partial
derivatives `g₁, g₂`. -/
lemma integral_dbar_div {g g₁ g₂ : ℝ × ℝ → ℂ} (h₁ : Continuous g₁) (h₂ : Continuous g₂)
    (hd : ∀ q, HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g₁ q) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g₂ q)) q)
    {R : ℝ} (hg : ∀ q : ℝ × ℝ, R < |q.1| ∨ R < |q.2| → g q = 0 ∧ g₁ q = 0 ∧ g₂ q = 0) (x : ℝ) :
    ∫ q : ℝ × ℝ, (g₁ q + Complex.I * g₂ q) / (((x - q.1 : ℝ) : ℂ) - Complex.I * q.2) = 2 * π * g (x, 0) := by
  set P : ℝ × ℝ → ℝ × ℝ := fun p => (x + p.1 * Real.cos p.2, p.1 * Real.sin p.2) with hP
  set U : ℝ × ℝ → ℂ := fun p => (Real.cos p.2 : ℂ) * g₁ (P p) + (Real.sin p.2 : ℂ) * g₂ (P p) with hU
  set V : ℝ × ℝ → ℂ := fun p => (Real.cos p.2 : ℂ) * g₂ (P p) - (Real.sin p.2 : ℂ) * g₁ (P p) with hV
  have hPc : Continuous P := by
    rw [hP]
    fun_prop
  have hUc : Continuous U := by
    rw [hU]
    fun_prop
  have hVc : Continuous V := by
    rw [hV]
    fun_prop
  obtain ⟨R₀, hR₀⟩ : ∃ t : ℝ, t = 2 * |R| + |x| + 1 := ⟨_, rfl⟩
  have hR₀0 : 0 < R₀ := by
    rw [hR₀]
    positivity
  have hfar : ∀ r φ : ℝ, R₀ < r → g (P (r, φ)) = 0 ∧ g₁ (P (r, φ)) = 0 ∧ g₂ (P (r, φ)) = 0 := by
    intro r φ hr
    refine hg _ ?_
    by_contra h
    rw [not_or, not_lt, not_lt] at h
    obtain ⟨ha, hb⟩ := h
    have ha' : |x + r * Real.cos φ| ≤ |R| := ha.trans (le_abs_self _)
    have hb' : |r * Real.sin φ| ≤ |R| := hb.trans (le_abs_self _)
    have hr0 : 0 ≤ r := hR₀0.le.trans hr.le
    have h1 : |r * Real.cos φ| ≤ |R| + |x| := by
      have h := abs_sub (x + r * Real.cos φ) x
      rw [add_sub_cancel_left] at h
      linarith only [h, ha']
    have h2 : r ^ 2 ≤ (2 * |R| + |x|) ^ 2 := by
      have e : r ^ 2 = |r * Real.cos φ| ^ 2 + |r * Real.sin φ| ^ 2 := by
        rw [sq_abs, sq_abs, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
      rw [e]
      have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h4 := pow_le_pow_left₀ (abs_nonneg _) hb' 2
      nlinarith [abs_nonneg R, abs_nonneg x]
    have h5 : r ≤ 2 * |R| + |x| := le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
    linarith only [h5, hr, hR₀]
  have hint : ∀ F : ℝ × ℝ → ℂ, Continuous F → (∀ r φ : ℝ, R₀ < r → F (r, φ) = 0) →
      IntegrableOn F (Ioi 0 ×ˢ Ioo (-π) π) := by
    intro F hF h0
    have hK : IntegrableOn F (Icc 0 R₀ ×ˢ Icc (-π) π) :=
      hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine hK.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) fun p hp => ?_
    obtain ⟨⟨hp1, hp2⟩, hp3⟩ := hp
    refine h0 p.1 p.2 (lt_of_not_ge fun h => hp3 ⟨⟨le_of_lt hp1, h⟩, Ioo_subset_Icc_self hp2⟩)
  have hUi : IntegrableOn U (Ioi 0 ×ˢ Ioo (-π) π) := hint U hUc fun r φ hr => by
    simp only [hU, (hfar r φ hr).2.1, (hfar r φ hr).2.2, mul_zero, add_zero]
  have hVi : IntegrableOn V (Ioi 0 ×ˢ Ioo (-π) π) := hint V hVc fun r φ hr => by
    simp only [hV, (hfar r φ hr).2.1, (hfar r φ hr).2.2, mul_zero, sub_zero]
  have hUi' : Integrable U ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact hUi
  have hVi' : Integrable V ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [Measure.prod_restrict]
    exact hVi
  -- the radial part
  have hrad : ∀ φ : ℝ, ∫ r in Ioi (0 : ℝ), U (r, φ) = -g (x, 0) := by
    intro φ
    have hder : ∀ r : ℝ, HasDerivAt (fun r => g (P (r, φ))) (U (r, φ)) r := by
      intro r
      have hp : HasDerivAt (fun r => P (r, φ)) (Real.cos φ, Real.sin φ) r := by
        have h1 := ((hasDerivAt_id r).mul_const (Real.cos φ)).const_add x
        have h2 := (hasDerivAt_id r).mul_const (Real.sin φ)
        rw [one_mul] at h1 h2
        exact h1.prodMk h2
      have h := (hd (P (r, φ))).comp_hasDerivAt r hp
      refine h.congr_deriv ?_
      simp only [hU, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Complex.real_smul]
    have hlim : Tendsto (fun r => g (P (r, φ))) atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop R₀] with r hr
      exact (hfar r φ hr).1.symm
    have hUr : IntegrableOn (fun r => U (r, φ)) (Ioi 0) := by
      have hUr' : IntegrableOn (fun r => U (r, φ)) (Icc 0 R₀) :=
        (hUc.comp (by fun_prop : Continuous fun r : ℝ => (r, φ))).continuousOn.integrableOn_compact isCompact_Icc
      refine hUr'.of_forall_sdiff_eq_zero measurableSet_Ioi fun r hr => ?_
      have h : R₀ < r := lt_of_not_ge fun h => hr.2 ⟨le_of_lt hr.1, h⟩
      simp only [hU, (hfar r φ h).2.1, (hfar r φ h).2.2, mul_zero, add_zero]
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun r _ => hder r) hUr hlim, zero_sub]
    simp only [hP, zero_mul, add_zero]
  -- the angular part
  have hang : ∀ r ∈ Ioi (0 : ℝ), ∫ φ in Ioo (-π) π, V (r, φ) = 0 := by
    intro r hr
    have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hr)
    have hder : ∀ φ : ℝ, HasDerivAt (fun φ => g (P (r, φ))) ((r : ℂ) * V (r, φ)) φ := by
      intro φ
      have hp : HasDerivAt (fun φ => P (r, φ)) (r * -Real.sin φ, r * Real.cos φ) φ :=
        (((Real.hasDerivAt_cos φ).const_mul r).const_add x).prodMk ((Real.hasDerivAt_sin φ).const_mul r)
      have h := (hd (P (r, φ))).comp_hasDerivAt φ hp
      refine h.congr_deriv ?_
      simp only [hV, add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Complex.real_smul]
      push_cast
      ring
    have hc : Continuous fun φ => (r : ℂ) * V (r, φ) :=
      continuous_const.mul (hVc.comp (by fun_prop : Continuous fun φ : ℝ => (r, φ)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -π) (b := π) (fun φ _ => hder φ)
      (hc.intervalIntegrable _ _)
    have e : P (r, π) = P (r, -π) := by
      simp only [hP, Real.cos_neg, Real.sin_neg, Real.sin_pi, neg_zero]
    rw [e, sub_self, intervalIntegral.integral_const_mul, mul_eq_zero] at h
    have h0 := h.resolve_left hr0
    rwa [intervalIntegral.integral_of_le (by linarith only [Real.pi_pos]), integral_Ioc_eq_integral_Ioo] at h0
  have hUint : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, U p = -(2 * π * g (x, 0)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm U hUi']
    simp only [hrad]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith only [Real.pi_pos]), Complex.real_smul]
    push_cast
    ring
  have hVint : ∫ p in Ioi (0 : ℝ) ×ˢ Ioo (-π) π, V p = 0 := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod V hVi']
    exact setIntegral_eq_zero_of_forall_eq_zero hang
  -- polar coordinates about `x`
  set f : ℝ × ℝ → ℂ := fun q => (g₁ q + Complex.I * g₂ q) / (((x - q.1 : ℝ) : ℂ) - Complex.I * q.2) with hf
  have hshift : ∫ q, f q = ∫ p : ℝ × ℝ, f ((x, 0) + p) := (integral_add_left_eq_self f (x, 0)).symm
  rw [hshift, ← integral_comp_polarCoord_symm, polarCoord_target]
  have hpt : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-π) π,
      p.1 • f ((x, 0) + polarCoord.symm p) = -(U p + Complex.I * V p) := by
    intro p hp
    have hr0 : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ne_of_gt hp.1)
    have hq : (x, 0) + polarCoord.symm p = P p := by
      rw [polarCoord_symm_apply, Prod.mk_add_mk, zero_add]
    have hcs : (Real.cos p.2 : ℂ) ^ 2 + (Real.sin p.2 : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq p.2
    have hu : (Real.cos p.2 : ℂ) + Complex.I * (Real.sin p.2 : ℂ) ≠ 0 := by
      intro h
      have h1 : ((Real.cos p.2 : ℂ) + Complex.I * (Real.sin p.2 : ℂ)) *
          ((Real.cos p.2 : ℂ) - Complex.I * (Real.sin p.2 : ℂ)) = 1 := by
        rw [← hcs]
        ring_nf
        rw [Complex.I_sq]
        ring
      rw [h, zero_mul] at h1
      exact zero_ne_one h1
    have hden : (((x - (P p).1 : ℝ) : ℂ) - Complex.I * ((P p).2 : ℂ)) =
        -((p.1 : ℂ) * ((Real.cos p.2 : ℂ) + Complex.I * (Real.sin p.2 : ℂ))) := by
      simp only [hP]
      push_cast
      ring
    rw [hq, Complex.real_smul]
    simp only [hf]
    rw [hden, div_neg, mul_neg, neg_inj, ← mul_div_assoc, mul_div_mul_left _ _ hr0, div_eq_iff hu]
    simp only [hU, hV]
    linear_combination (-(g₁ (P p)) - Complex.I * g₂ (P p)) * hcs +
      (g₁ (P p) * (Real.sin p.2 : ℂ) ^ 2 - g₂ (P p) * (Real.cos p.2 : ℂ) * (Real.sin p.2 : ℂ)) * Complex.I_sq
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hpt, integral_neg,
    integral_add hUi (hVi.const_mul _), integral_const_mul, hUint, hVint, mul_zero, add_zero, neg_neg]

/-! ### The extension -/

/-- The cutoff `ζ`, equal to one on `[-1/2, 1/2]` and supported in `(-1, 1)`. -/
noncomputable def cutoff : ContDiffBump (0 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- `∑_{j < N} (ib)^j/j! χ^{(j+s)}(θ)`. -/
noncomputable def taylorSum (χ : ℝ → ℝ) (N s : ℕ) (q : ℝ × ℝ) : ℂ :=
  ∑ j ∈ Finset.range N, (Complex.I * q.2) ^ j / (j.factorial : ℂ) * ((iteratedDeriv (j + s) χ q.1 : ℝ) : ℂ)

/-- The almost analytic extension `χ̃(θ + ib)` of order `k + 3`. -/
noncomputable def almostExt (χ : ℝ → ℝ) (k : ℕ) (q : ℝ × ℝ) : ℂ :=
  ((cutoff q.2 : ℝ) : ℂ) * taylorSum χ (k + 4) 0 q

/-- `∂̄χ̃ = (∂_θ + i ∂_b) χ̃ / 2`. -/
noncomputable def dbarExt (χ : ℝ → ℝ) (k : ℕ) (q : ℝ × ℝ) : ℂ :=
  (Complex.I * ((deriv cutoff q.2 : ℝ) : ℂ) * taylorSum χ (k + 4) 0 q +
    ((cutoff q.2 : ℝ) : ℂ) * ((Complex.I * q.2) ^ (k + 3) / ((k + 3).factorial : ℂ) * ((iteratedDeriv (k + 4) χ q.1 : ℝ) : ℂ))) / 2

lemma contDiff_cutoff : ContDiff ℝ ∞ (cutoff : ℝ → ℝ) :=
  cutoff.contDiff

lemma continuous_deriv_cutoff : Continuous (deriv (cutoff : ℝ → ℝ)) :=
  (contDiff_cutoff.of_le (m := 1) (by exact_mod_cast le_top)).continuous_deriv le_rfl

variable {χ : ℝ → ℝ}

lemma hasDerivAt_iteratedDeriv' (hχ : ContDiff ℝ ∞ χ) (j : ℕ) (θ : ℝ) :
    HasDerivAt (iteratedDeriv j χ) (iteratedDeriv (j + 1) χ θ) θ := by
  have h := hχ.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
  rw [iteratedDeriv_succ]
  exact (h θ).hasDerivAt

lemma continuous_iteratedDeriv' (hχ : ContDiff ℝ ∞ χ) (j : ℕ) : Continuous (iteratedDeriv j χ) :=
  continuous_iff_continuousAt.2 fun θ => (hasDerivAt_iteratedDeriv' hχ j θ).continuousAt

lemma continuous_taylorSum (hχ : ContDiff ℝ ∞ χ) (N s : ℕ) : Continuous (taylorSum χ N s) := by
  refine continuous_finsetSum _ fun j _ => Continuous.mul (by fun_prop) ?_
  exact Complex.continuous_ofReal.comp ((continuous_iteratedDeriv' hχ _).comp continuous_fst)

lemma continuous_dbarExt (hχ : ContDiff ℝ ∞ χ) (k : ℕ) : Continuous (dbarExt χ k) := by
  have h1 : Continuous fun q : ℝ × ℝ => ((deriv cutoff q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_deriv_cutoff.comp continuous_snd)
  have h2 : Continuous fun q : ℝ × ℝ => ((cutoff q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cutoff.continuous.comp continuous_snd)
  have h3 : Continuous fun q : ℝ × ℝ => ((iteratedDeriv (k + 4) χ q.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_iteratedDeriv' hχ _).comp continuous_fst)
  refine Continuous.div_const (Continuous.add ?_ ?_) _
  · exact (continuous_const.mul h1).mul (continuous_taylorSum hχ _ _)
  · exact h2.mul ((Continuous.div_const (by fun_prop) _).mul h3)

lemma hasFDerivAt_taylorSum (hχ : ContDiff ℝ ∞ χ) (N : ℕ) (q : ℝ × ℝ) :
    HasFDerivAt (taylorSum χ (N + 1) 0) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (taylorSum χ (N + 1) 1 q) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (Complex.I * taylorSum χ N 1 q)) q := by
  have hterm : ∀ j : ℕ, HasFDerivAt
      (fun p : ℝ × ℝ => (Complex.I * p.2) ^ j / (j.factorial : ℂ) * ((iteratedDeriv (j + 0) χ p.1 : ℝ) : ℂ))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight
          ((Complex.I * q.2) ^ j / (j.factorial : ℂ) * ((iteratedDeriv (j + 1) χ q.1 : ℝ) : ℂ)) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
          ((j : ℂ) * (Complex.I * q.2) ^ (j - 1) * Complex.I / (j.factorial : ℂ) *
            ((iteratedDeriv (j + 0) χ q.1 : ℝ) : ℂ))) q := by
    intro j
    have hb : HasDerivAt (fun b : ℝ => (Complex.I * b) ^ j / (j.factorial : ℂ))
        ((j : ℂ) * (Complex.I * q.2) ^ (j - 1) * Complex.I / (j.factorial : ℂ)) q.2 := by
      have h := ((hasDerivAt_id q.2).ofReal_comp.const_mul Complex.I)
      rw [Complex.ofReal_one, mul_one] at h
      exact (h.pow j).div_const _
    have hb' := hb.hasFDerivAt.comp q (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
    have ha := (hasDerivAt_iteratedDeriv' hχ (j + 0) q.1).ofReal_comp.hasFDerivAt.comp q
      (hasFDerivAt_fst (𝕜 := ℝ) (p := q))
    refine (hb'.mul ha).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, Complex.real_smul,
      smul_eq_mul, add_zero]
    ring
  have h := HasFDerivAt.fun_sum (u := Finset.range (N + 1)) fun j _ => hterm j
  refine h.congr_fderiv ?_
  have e : ∑ j ∈ Finset.range (N + 1), (j : ℂ) * (Complex.I * q.2) ^ (j - 1) * Complex.I / (j.factorial : ℂ) *
      ((iteratedDeriv (j + 0) χ q.1 : ℝ) : ℂ) = Complex.I * taylorSum χ N 1 q := by
    rw [Finset.sum_range_succ', taylorSum, Finset.mul_sum]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : ((j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero j
    have h2 : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp
  rw [← e]
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [sum_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Finset.sum_add_distrib, ← Finset.smul_sum, taylorSum]

lemma norm_taylorSum_le {N : ℕ} {q : ℝ × ℝ} {K : ℝ} (hb : |q.2| ≤ 1) (hK : ∀ i < N, |iteratedDeriv i χ q.1| ≤ K) :
    ‖taylorSum χ N 0 q‖ ≤ N * K := by
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => K) fun j hj => ?_).trans_eq (by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])
  rw [Finset.mem_range] at hj
  rw [norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_natCast,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, add_zero]
  refine (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)).trans ((one_mul _).le.trans (hK j hj))
  refine (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j)).trans ?_
  exact pow_le_one₀ (abs_nonneg _) hb

lemma iteratedDeriv_eq_zero_of_notMem {θ : ℝ} (h : θ ∉ tsupport χ) (j : ℕ) : iteratedDeriv j χ θ = 0 := by
  rw [notMem_tsupport_iff_eventuallyEq] at h
  rw [h.iteratedDeriv_eq j, Pi.zero_def, iteratedDeriv_fun_const_zero]

lemma dbarExt_eq_zero_of_notMem {k : ℕ} {q : ℝ × ℝ} (h : q.1 ∉ tsupport χ) : dbarExt χ k q = 0 := by
  have h1 : taylorSum χ (k + 4) 0 q = 0 := Finset.sum_eq_zero fun j _ => by
    rw [iteratedDeriv_eq_zero_of_notMem h, Complex.ofReal_zero, mul_zero]
  rw [dbarExt, h1, iteratedDeriv_eq_zero_of_notMem h, Complex.ofReal_zero]
  simp

lemma cutoff_eq_zero {b : ℝ} (hb : 1 ≤ |b|) : cutoff b = 0 := by
  refine cutoff.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero]
  exact hb

lemma deriv_cutoff_eq_zero_of_le {b : ℝ} (hb : 1 ≤ |b|) : deriv cutoff b = 0 := by
  have h : IsLocalMin cutoff b := Filter.Eventually.of_forall fun c => by
    rw [cutoff_eq_zero hb]
    exact cutoff.nonneg
  exact h.deriv_eq_zero

lemma deriv_cutoff_eq_zero_of_lt {b : ℝ} (hb : |b| < 1 / 2) : deriv cutoff b = 0 := by
  have h : (cutoff : ℝ → ℝ) =ᶠ[𝓝 b] fun _ => 1 := by
    refine cutoff.eventuallyEq_one_of_mem_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact hb
  rw [h.deriv_eq, deriv_const]

lemma dbarExt_eq_zero_of_le {k : ℕ} {q : ℝ × ℝ} (h : 1 ≤ |q.2|) : dbarExt χ k q = 0 := by
  rw [dbarExt, deriv_cutoff_eq_zero_of_le h, cutoff_eq_zero h]
  simp

/-- `|∂̄χ̃(θ + ib)| ≤ C ‖χ‖_{C^{k+4}} |b|^{k+3}`, with `C` depending on `k` only. -/
lemma norm_dbarExt_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (χ : ℝ → ℝ) (K : ℝ), (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
    ∀ q : ℝ × ℝ, ‖dbarExt χ k q‖ ≤ C * K * |q.2| ^ (k + 3) := by
  obtain ⟨Z, hZ⟩ := (cutoff.hasCompactSupport.deriv).exists_bound_of_continuous continuous_deriv_cutoff
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans (hZ 0)
  refine ⟨Z * 2 ^ (k + 3) * (k + 4) + 1, by positivity, fun χ K hK q => ?_⟩
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 (Nat.zero_le _) 0)
  have hC0 : 0 ≤ (Z * 2 ^ (k + 3) * (k + 4) + 1) * K * |q.2| ^ (k + 3) := by positivity
  rcases le_or_gt 1 |q.2| with h1 | h1
  · rw [dbarExt_eq_zero_of_le h1, norm_zero]
    exact hC0
  have hA : ‖Complex.I * ((deriv cutoff q.2 : ℝ) : ℂ) * taylorSum χ (k + 4) 0 q‖ ≤
      Z * 2 ^ (k + 3) * (k + 4) * K * |q.2| ^ (k + 3) := by
    rcases lt_or_ge |q.2| (1 / 2) with h2 | h2
    · rw [deriv_cutoff_eq_zero_of_lt h2, Complex.ofReal_zero, mul_zero, zero_mul, norm_zero]
      positivity
    have h3 : 1 ≤ (2 * |q.2|) ^ (k + 3) := one_le_pow₀ (by linarith only [h2])
    have h4 := norm_taylorSum_le (χ := χ) (N := k + 4) (q := q) h1.le (fun i hi => hK i hi.le _)
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    refine (mul_le_mul (hZ q.2) h4 (norm_nonneg _) hZ0).trans ?_
    refine (le_mul_of_one_le_right (by positivity) h3).trans_eq ?_
    push_cast
    ring
  have hB : ‖((cutoff q.2 : ℝ) : ℂ) * ((Complex.I * q.2) ^ (k + 3) / ((k + 3).factorial : ℂ) *
      ((iteratedDeriv (k + 4) χ q.1 : ℝ) : ℂ))‖ ≤ K * |q.2| ^ (k + 3) := by
    rw [norm_mul, norm_mul, norm_div, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Complex.norm_natCast, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg cutoff.nonneg]
    refine (mul_le_of_le_one_left (by positivity) cutoff.le_one).trans ?_
    rw [mul_comm K]
    exact mul_le_mul (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos _)) (hK _ le_rfl _)
      (abs_nonneg _) (by positivity)
  rw [dbarExt, norm_div, Complex.norm_two]
  refine (div_le_self (norm_nonneg _) one_le_two).trans ((norm_add_le _ _).trans ((add_le_add hA hB).trans_eq ?_))
  ring

/-- **The Cauchy–Green formula** for the extension: `∫ ∂̄χ̃(w) (λ - w)⁻¹ dw = π χ(λ)`. -/
lemma integral_dbarExt_div (hχ : ContDiff ℝ ∞ χ) {R : ℝ} (hR : ∀ θ ∈ tsupport χ, |θ| ≤ R) (k : ℕ) (x : ℝ) :
    ∫ q : ℝ × ℝ, dbarExt χ k q / (((x - q.1 : ℝ) : ℂ) - Complex.I * q.2) = π * χ x := by
  set g₁ : ℝ × ℝ → ℂ := fun q => ((cutoff q.2 : ℝ) : ℂ) * taylorSum χ (k + 4) 1 q with hg₁
  set g₂ : ℝ × ℝ → ℂ := fun q => ((deriv cutoff q.2 : ℝ) : ℂ) * taylorSum χ (k + 4) 0 q +
    ((cutoff q.2 : ℝ) : ℂ) * (Complex.I * taylorSum χ (k + 3) 1 q) with hg₂
  have hc1 : Continuous fun q : ℝ × ℝ => ((deriv cutoff q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (continuous_deriv_cutoff.comp continuous_snd)
  have hc2 : Continuous fun q : ℝ × ℝ => ((cutoff q.2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (cutoff.continuous.comp continuous_snd)
  have h₁ : Continuous g₁ := hc2.mul (continuous_taylorSum hχ _ _)
  have h₂ : Continuous g₂ := (hc1.mul (continuous_taylorSum hχ _ _)).add
    (hc2.mul (continuous_const.mul (continuous_taylorSum hχ _ _)))
  have hd : ∀ q, HasFDerivAt (almostExt χ k) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (g₁ q) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (g₂ q)) q := by
    intro q
    have hz : HasFDerivAt (fun p : ℝ × ℝ => ((cutoff p.2 : ℝ) : ℂ))
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight ((deriv cutoff q.2 : ℝ) : ℂ)) q := by
      have h := ((contDiff_cutoff.differentiable (by simp)) q.2).hasDerivAt.ofReal_comp.hasFDerivAt.comp q
        (hasFDerivAt_snd (𝕜 := ℝ) (p := q))
      refine h.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_comp,
        Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply]
    refine (hz.mul (hasFDerivAt_taylorSum hχ (k + 3) q)).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [hg₁, hg₂, add_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      Complex.real_smul, smul_eq_mul]
    ring
  have hsupp : ∀ q : ℝ × ℝ, max R 1 < |q.1| ∨ max R 1 < |q.2| → almostExt χ k q = 0 ∧ g₁ q = 0 ∧ g₂ q = 0 := by
    intro q hq
    rcases hq with h | h
    · have hn : q.1 ∉ tsupport χ := fun m => absurd (hR _ m) (not_le.2 ((le_max_left _ _).trans_lt h))
      have h0 : ∀ N s, taylorSum χ N s q = 0 := fun N s => Finset.sum_eq_zero fun j _ => by
        rw [iteratedDeriv_eq_zero_of_notMem hn, Complex.ofReal_zero, mul_zero]
      simp only [almostExt, hg₁, hg₂, h0, mul_zero, add_zero, and_self]
    · have h1 : 1 ≤ |q.2| := ((le_max_right _ _).trans_lt h).le
      simp only [almostExt, hg₁, hg₂, cutoff_eq_zero h1, deriv_cutoff_eq_zero_of_le h1, Complex.ofReal_zero,
        zero_mul, add_zero, and_self]
  have h := integral_dbar_div h₁ h₂ hd hsupp x
  have h0 : almostExt χ k (x, 0) = χ x := by
    have h1 : cutoff (0 : ℝ) = 1 := by
      refine cutoff.one_of_mem_closedBall (Metric.mem_closedBall_self ?_)
      exact cutoff.rIn_pos.le
    rw [almostExt, h1, taylorSum, Finset.sum_range_succ']
    simp
  have e : ∀ q : ℝ × ℝ, dbarExt χ k q / (((x - q.1 : ℝ) : ℂ) - Complex.I * q.2) =
      (g₁ q + Complex.I * g₂ q) / (((x - q.1 : ℝ) : ℂ) - Complex.I * q.2) / 2 := by
    intro q
    have hsum : taylorSum χ (k + 4) 1 q = taylorSum χ (k + 3) 1 q +
        (Complex.I * q.2) ^ (k + 3) / ((k + 3).factorial : ℂ) * ((iteratedDeriv (k + 4) χ q.1 : ℝ) : ℂ) :=
      Finset.sum_range_succ _ _
    rw [div_right_comm]
    congr 1
    rw [dbarExt, hg₁, hg₂]
    dsimp only
    rw [hsum]
    congr 1
    linear_combination (-((cutoff q.2 : ℝ) : ℂ) * taylorSum χ (k + 3) 1 q) * Complex.I_sq
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_div, h, h0]
  ring

end QD.IncrementsColumns
