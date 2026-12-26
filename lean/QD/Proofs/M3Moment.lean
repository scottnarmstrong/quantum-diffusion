module

public import QD.Statements.M3.M3Moment
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M2.M2Interp
public import QD.Statements.M3.M3Separated
public import QD.Statements.M2.M2DampingClaim
public import QD.Statements.Exist.ExistDampedMoment
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.M1.WalkScalarClaim
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists
public import QD.Proofs.M3Moment.Stochastic
public import QD.Lib.Lattice

/-!
# Proof of lemma 7.12: the moment of order two hundred

Paper proof. With `f = h^{-202} = (1 + η - t)^{101}` (so `f' = -101 h² f`), Itô's product
rule (`QD.ItoFormula.Stmt`, via `QD.M3Moment.exists_itoIntegral_scale`) shows that the martingale part of `f Y^{[200eᵢ]}` is that of
the damped moment `Yᵢ` (uniqueness, `QD.ItoIntegralExists.Stmt`), so `f Y^{[200eᵢ]} - Yᵢ` solves, path by path and entry by entry,
the damped equation with forcing `f (YSX⁺ + K⁺SY)^{[200eᵢ]}` (`∂ₜK⁺ = K⁺SK⁺`). Duhamel's formula and the forcing bound
(`‖K⁺‖ ≤ h²`, (7.45), interpolation (6.14), `‖S^{[leᵢ]}‖ ≤ 1`) give (7.48); (7.49) follows, and
`𝗍 = 2 log(h/h₀)`.

Live times may lie in `(1, 1 + η)`; there `‖K⁺‖ ≤ h²` and the walk moments are proved by rescaling to time one
(`QD.M3Moment.walkKernel_norm_le`, `QD.M3Moment.walk_moments`), fix (A).
-/

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.M3Moment

open QD.Lib.Moment

theorem proof : QD.M2Continuation.Stmt → QD.M2Interp.Stmt → QD.M3Separated.Stmt → QD.M2DampingClaim.Stmt →
    QD.ExistDampedMoment.Stmt → QD.ExitStopping.Stmt → QD.WalkScalarClaim.Stmt → QD.ItoFormula.Stmt →
    QD.ItoIntegralExists.Stmt → QD.M3Moment.Stmt := by
  intro _ hInt hSep _ _ _ _ hIto hIE cstar hc0 hc12 a b ha hab hb C₀ hC₀
  obtain ⟨CI, hCI, hinterp⟩ := interp_moments hInt
  obtain ⟨C₂, hC₂, hwalk⟩ := walk_moments hSep hc0 hc12 ha hab hb hC₀
  have h4 : (0 : ℝ) ≤ 4 ^ 200 := pow_nonneg (by norm_num) _
  have hCf0 : 0 ≤ 4 ^ 200 * CI * (2 * C₂ + CI + 1) := mul_nonneg (mul_nonneg h4 hCI.le) (by linarith)
  refine ⟨4 ^ 200 * CI * (2 * C₂ + CI + 1) + 1, 1, by linarith, one_pos, ?_⟩
  intro ε₂ hε hε1 n Λ hΛ c hc hdeg M hM E η hE hη hη1 Ω mΩ P ℱ W hW sIn σ hσ hsIn H' g S Wc z m hr h h₀ K G Gc X
    mi live ε₃ _ _ _ _ _ hh₀ hlive hdint hincr i Yi hYi
  -- the constants of the kernel bounds
  have hEA : |E| ≤ max |a| |b| := abs_le_max_abs_abs hE.1 hE.2
  have hA2 : max |a| |b| < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hh₀0 : 0 < h₀ := by linarith
  -- live times are before `1 + η`
  have hpos : ∀ ω t, live t ω → 0 < 1 - (t : ℝ) + η := fun ω t ht =>
    pos_of_height_le hh₀ (fun t' h1 h2 => (hlive t' ω ⟨h1, h2⟩).2.2.1) t ht.1 ht.2
  -- the stochastic part
  obtain ⟨MX, hMX, hMXeq⟩ := hincr
  obtain ⟨MY, hMY, hYeq⟩ := hYi
  have hW' : IsBrownianFamily P ℱ Wc := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  have hX0 : ∀ ω, MX sIn ω = 0 := by
    intro ω
    have h1 := hMXeq sIn ω le_rfl
    beta_reduce at h1
    rw [min_eq_left (hsIn ω), sub_self] at h1
    ext p q
    have h2 := congrFun (congrFun h1 p) q
    simpa [M3.matTimeIntegral, timeIntegral] using h2.symm
  have hst := stochastic_part hIto hIE hW' (damp_contDiff η) i sIn hMX hMY hX0 (fun j s ω => by
      by_cases hs : sIn < s ∧ s ≤ σ ω
      · simp only [hs, Finset.mem_univ, and_self, ite_true]
        rw [damp_eq (hpos ω s ⟨hs.1.le, hs.2⟩)]
        ext p q
        simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
      · ext p q
        simp [hs, dsp, siteDisplace])
    (fun j s ω hs => by simp [not_lt.2 hs])
  filter_upwards [hst] with ω hω
  obtain ⟨hcX, hcY, hY0, hprodω⟩ := hω
  intro mstar hmstar t ht td
  -- the real interval `[s_in, t]`
  have hs : (sIn : ℝ) ≤ t := NNReal.coe_le_coe.2 ht.1
  have hv0 : ∀ v ∈ Icc (sIn : ℝ) t, 0 ≤ v := fun v hv => sIn.coe_nonneg.trans hv.1
  have hvc : ∀ v ∈ Icc (sIn : ℝ) t, ((v.toNNReal : ℝ≥0) : ℝ) = v := fun v hv => Real.coe_toNNReal _ (hv0 v hv)
  have hvl : ∀ v ∈ Icc (sIn : ℝ) t, live v.toNNReal ω := fun v hv =>
    ⟨by rw [← NNReal.coe_le_coe, hvc v hv]; exact hv.1,
      le_trans (by rw [← NNReal.coe_le_coe, hvc v hv]; exact hv.2) ht.2⟩
  have hposR : ∀ v ∈ Icc (sIn : ℝ) t, 0 < 1 - v + η := fun v hv => by
    have := hpos ω _ (hvl v hv)
    rwa [hvc v hv] at this
  have hsIn' : (sIn : ℝ).toNNReal = sIn := Real.toNNReal_coe
  have ht' : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  have hmem₁ : (t : ℝ) ∈ Icc (sIn : ℝ) t := right_mem_Icc.2 hs
  have hd : ∀ (p q : Λ) (Z : Matrix Λ Λ ℂ), siteDisplace (Pi.single i 200) Z p q = dw i p q * Z p q :=
    fun _ _ _ => rfl
  -- the damping rate `b = 101 h²`
  set b : ℝ → ℝ := fun v => 101 * hr v ^ 2 with hbdef
  have hb : ContinuousOn b (Icc (sIn : ℝ) t) := by
    have : ContinuousOn (fun v : ℝ => 101 * (1 - v + η)⁻¹) (Icc (sIn : ℝ) t) :=
      continuousOn_const.mul ((by fun_prop : Continuous fun v : ℝ => 1 - v + η).continuousOn.inv₀
        fun v hv => (hposR v hv).ne')
    refine this.congr fun v hv => ?_
    change 101 * heightLength (1 - v) η ^ 2 = _
    rw [heightLength_sq (hposR v hv)]
  have hfb : ∀ v ∈ Icc (sIn : ℝ) t, deriv (damp η) v = -b v * damp η v := fun v hv => deriv_damp (hposR v hv)
  -- the kernel bounds at the live times
  have hmv : m = mval E η := (mval_eq E η).symm
  have hKbound : ∀ v : ℝ, 0 ≤ v → 0 < 1 - v + η →
      IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (v : ℂ) • cplx S) ∧
        ‖walkKernel S v m (conj m)‖ ≤ heightLength (1 - v) η ^ 2 := by
    intro v hv0' hv
    rw [hmv]
    exact walkKernel_norm_le hEA hA2 hη hη1 hcnn hdeg hv0' hv
  have hKmom : ∀ v : ℝ, 0 ≤ v → 0 < 1 - v + η → heightLength (1 - v) η ≤ C₀ * n → ∀ k ≤ 200,
      ‖dsp i k (walkKernel S v m (conj m))‖ ≤ C₂ * heightLength (1 - v) η ^ (k + 2) := by
    intro v hv0' hv hCn k hk
    rw [hmv]
    exact hwalk n Λ hΛ c hc hdeg E η hE hη hη1 v hv0' hv hCn i k hk
  -- the pathwise Duhamel formula
  have hdu := matrix_duhamel hs ((damp_contDiff η).of_le (by norm_num)) hb hfb i (Sc := cplx S)
    (x := fun v => X v.toNNReal ω) (Mx := fun v => MX v.toNNReal ω)
    (D := fun v => M3.pairDriftOn S (v.toNNReal : ℝ) (G v.toNNReal ω) (Gc v.toNNReal ω) Finset.univ)
    (Rr := fun v => M3.residualDrift S (v.toNNReal : ℝ) (G v.toNNReal ω) (Gc v.toNNReal ω) Finset.univ)
    (Kf := fun v => walkKernel S v m (conj m)) (Cm := fun v => MY v.toNNReal ω) (y := fun v => Yi v.toNNReal ω)
    (fun u hu p q => by
      have h1 := hMXeq u.toNNReal ω (hvl u hu).1
      beta_reduce at h1
      rw [min_eq_left (hvl u hu).2] at h1
      have h2 := congrFun (congrFun h1 p) q
      rw [Matrix.sub_apply, Matrix.add_apply, matTimeIntegral_apply, hvc u hu] at h2
      rw [hsIn']
      have h3 : (∫ w in (sIn : ℝ)..u, (if w.toNNReal ≤ σ ω then
          M3.pairDriftOn S (w.toNNReal : ℝ) (G w.toNNReal ω) (Gc w.toNNReal ω) Finset.univ else 0) p q) =
          ∫ w in (sIn : ℝ)..u, M3.pairDriftOn S (w.toNNReal : ℝ) (G w.toNNReal ω) (Gc w.toNNReal ω) Finset.univ p q := by
        refine intervalIntegral.integral_congr fun w hw => ?_
        rw [uIcc_of_le hu.1] at hw
        have hw' : w ∈ Icc (sIn : ℝ) t := ⟨hw.1, hw.2.trans hu.2⟩
        simp only [(hvl w hw').2, ite_true]
      rw [h3] at h2
      linear_combination h2)
    (hcX.comp continuous_real_toNNReal).continuousOn
    (by rw [hsIn', hX0])
    (fun p q => pi_entry_intervalIntegrable (hdint ω t ht) p q)
    (fun v _ => by
      have hsum : ∑ b : Root Λ, X v.toNNReal ω * cplx (rootMatrix S b) * X v.toNNReal ω =
          X v.toNNReal ω * cplx S * X v.toNNReal ω := sum_root_sandwich c _
      change _ = _ + (_ - ∑ b ∈ Finset.univ, X v.toNNReal ω * cplx (rootMatrix S b) * X v.toNNReal ω)
      rw [hsum]
      abel)
    (fun v hv p q => hasDerivAt_walkKernel_entry (hKbound v (hv0 v hv) (hposR v hv)).1 p q)
    (hcY.comp continuous_real_toNNReal).continuousOn
    (by rw [hsIn', hY0])
    (fun u hu p q => by
      have := hprodω u.toNNReal (hvl u hu).1 p q
      rwa [hvc u hu] at this)
    (fun u hu p q => by
      have h1 := hYeq u.toNNReal ω (hvl u hu).1
      have h2 := congrFun (congrFun h1 p) q
      rw [Matrix.add_apply, matTimeIntegral_apply, hvc u hu] at h2
      rw [h2]
      congr 1
      refine intervalIntegral.integral_congr fun w hw => ?_
      rw [uIcc_of_le hu.1] at hw
      have hw' : w ∈ Icc (sIn : ℝ) t := ⟨hw.1, hw.2.trans hu.2⟩
      simp only [(hvl w hw').2, ite_true, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hvc w hw', hd,
        Complex.real_smul, damp_eq (hposR w hw'), hbdef]
      push_cast
      ring)
  obtain ⟨-, -, hdu1⟩ := hdu
  have hE1 := hdu1 t hmem₁
  simp only [ht', hsIn'] at hE1
  -- the forcing is at most `(10 𝗆_* + ε₃) h²`
  have hΦb : ∀ v ∈ Icc (sIn : ℝ) t, ‖damp η v • dsp i 200 (X v.toNNReal ω * cplx S * X v.toNNReal ω -
      walkKernel S v m (conj m) * cplx S * walkKernel S v m (conj m))‖ ≤ (10 * mstar + ε₃) / 101 * b v := by
    intro v hv
    have hl := hvl v hv
    obtain ⟨-, -, -, hCn, hYn, hmi⟩ := hlive _ ω hl
    have hK' : K v.toNNReal = walkKernel S v m (conj m) := by
      change walkKernel S (v.toNNReal : ℝ) m (conj m) = _
      rw [hvc v hv]
    have hh' : h v.toNNReal = hr v := by
      change heightLength (1 - (v.toNNReal : ℝ)) η = _
      rw [hvc v hv]
    obtain ⟨Y, hY⟩ : ∃ Y, Y = X v.toNNReal ω - walkKernel S v m (conj m) := ⟨_, rfl⟩
    have hXY : X v.toNNReal ω = Y + walkKernel S v m (conj m) := by rw [hY, sub_add_cancel]
    have hmiE : ∀ j, mi j v.toNNReal ω = (hr v ^ 202)⁻¹ * ‖dsp j 200 Y‖ := fun j => by
      change displacementError (1 - (v.toNNReal : ℝ)) η j (X v.toNNReal ω) (K v.toNNReal) = _
      rw [displacementError_eq (by rw [hvc v hv]; exact hposR v hv), hK', hvc v hv, ← hY]
    have hp : 0 < hr v ^ 202 := pow_pos (heightLength_pos (hposR v hv)) _
    have hYm : ∀ j, ‖dsp j 200 Y‖ ≤ hr v ^ 202 := fun j => by
      have := hmi j
      rwa [hmiE j, inv_mul_le_iff₀ hp, mul_one] at this
    rw [hK', hh', matOpNorm_eq_norm, ← hY] at hYn
    rw [hh'] at hCn
    have hhv : 1 ≤ hr v := hh₀.trans (heightLength_mono hv.1 (hposR v hv))
    have hF := forcing_bound i (Y := Y) (K := walkKernel S v m (conj m)) (Sc := cplx S) (mstar := mstar) hhv hε hε1 hCI hC₂.le
      (norm_dsp_walk_le hcnn hdeg i) hYn (hYm i) (fun k hk => hinterp Λ Y (hr v) ε₂ hhv hε hε1 hYn hYm i k hk)
      (hKmom v (hv0 v hv) (hposR v hv) hCn) (hKbound v (hv0 v hv) (hposR v hv)).2
      (by have := hmstar _ hl; rwa [hmiE i] at this) (C200 := 4 ^ 200 * CI * (2 * C₂ + CI + 1) + 1) (by linarith)
      (inv_nonneg.2 hh₀0.le)
    rw [hXY, damp_eq (hposR v hv)]
    refine hF.trans (le_of_eq ?_)
    simp only [hbdef, ε₃]
    ring
  have hbound := duhamel_norm_bound hs hb (κ := (10 * mstar + ε₃) / 101) hΦb hE1
  -- `𝗆ᵢ = ‖h^{-202} Y^{[200eᵢ]}‖` at live times
  have hmiZ : ∀ s : ℝ≥0, live s ω →
      mi i s ω = ‖damp η s • dsp i 200 (X s ω - walkKernel S (s : ℝ) m (conj m))‖ := by
    intro s hs'
    have hp := hpos ω s hs'
    rw [norm_smul, damp_eq hp, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos (heightLength_pos hp) _))]
    exact displacementError_eq hp i _ _
  have hlive₀ : live sIn ω := ⟨le_rfl, hsIn ω⟩
  rw [← hmiZ sIn hlive₀] at hbound
  -- the damping time
  have hB : ∫ v in (sIn : ℝ)..t, b v = 101 * td := by
    simp only [hbdef]
    rw [intervalIntegral.integral_const_mul]
    rfl
  have hB0 : 0 ≤ ∫ v in (sIn : ℝ)..t, b v :=
    intervalIntegral.integral_nonneg hs fun v _ => by simp only [hbdef]; positivity
  have he : Real.exp (-101 * td) = Real.exp (-∫ v in (sIn : ℝ)..t, b v) := by rw [hB, neg_mul]
  rw [← he] at hbound
  set e := Real.exp (-101 * td) with hedef
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by rw [he]; exact Real.exp_le_one_iff.2 (neg_nonpos.2 hB0)
  -- the damped moment at `t` is bounded by its supremum
  have hYt : ENNReal.ofReal ‖Yi t ω‖ ≤ M3.dampedSup Yi sIn σ ω := by
    unfold M3.dampedSup
    exact le_iSup₂_of_le (f := fun s _ => ENNReal.ofReal (matOpNorm (Yi s ω))) t ⟨ht.1, ht.2⟩ le_rfl
  have hmain : mi i t ω ≤ e * mi i sIn ω + (1 - e) / 101 * (10 * mstar + ε₃) + ‖Yi t ω‖ := by
    have h1 := norm_sub_norm_le (damp η t • dsp i 200 (X t ω - walkKernel S (t : ℝ) m (conj m))) (Yi t ω)
    rw [← hmiZ t ht] at h1
    linarith
  have hmi0 : 0 ≤ mi i sIn ω := by rw [hmiZ sIn hlive₀]; exact norm_nonneg _
  have hmst : 0 ≤ mstar := (by rw [hmiZ t ht]; exact norm_nonneg _ : 0 ≤ mi i t ω).trans (hmstar t ht)
  have hε₃ : 0 ≤ ε₃ := mul_nonneg (by linarith) (add_nonneg (Real.rpow_nonneg hε.le _) (inv_nonneg.2 hh₀0.le))
  have htd : td = 2 * Real.log (h t / h₀) := dampingTime_eq hs (hpos ω t ht)
  refine ⟨?_, ?_, htd, fun hdbl => ?_⟩
  · calc ENNReal.ofReal (mi i t ω)
        ≤ ENNReal.ofReal (e * mi i sIn ω + (1 - e) / 101 * (10 * mstar + ε₃) + ‖Yi t ω‖) :=
          ENNReal.ofReal_le_ofReal hmain
      _ ≤ ENNReal.ofReal (e * mi i sIn ω + (1 - e) / 101 * (10 * mstar + ε₃)) + ENNReal.ofReal ‖Yi t ω‖ :=
          ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add_right hYt _
  · have h2 : e * mi i sIn ω + (1 - e) / 101 * (10 * mstar + ε₃) ≤ mi i sIn ω + 10 / 101 * mstar + 1 / 101 * ε₃ := by
      nlinarith
    calc ENNReal.ofReal (mi i t ω)
        ≤ ENNReal.ofReal (mi i sIn ω + 10 / 101 * mstar + 1 / 101 * ε₃ + ‖Yi t ω‖) :=
          ENNReal.ofReal_le_ofReal (by linarith)
      _ ≤ ENNReal.ofReal (mi i sIn ω + 10 / 101 * mstar + 1 / 101 * ε₃) + ENNReal.ofReal ‖Yi t ω‖ :=
          ENNReal.ofReal_add_le
      _ ≤ _ := add_le_add_right hYt _
  · rw [hedef, htd, hdbl, mul_div_assoc, div_self hh₀0.ne', mul_one]
    exact exp_doubling

end QD.M3Moment
