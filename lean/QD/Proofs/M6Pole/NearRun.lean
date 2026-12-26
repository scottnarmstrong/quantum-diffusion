module

public import QD.Proofs.M6Pole.NearPt
public import QD.Proofs.M6Pole.FarRun
public import QD.Lib.BlockRunNear

/-!
# Lemma 10.10, Step 3: the near run

From the end `T_f` of the far interval, Itô's formula (`QD.Lib.TimeIto.time_ito`) for the level `λ = F(c Z)` itself, `c = 1/p`
(`cInv`). The profile does not decrease in time, so `d = ∂_s log p ≥ 0` (`log_profAt_deriv_nonneg`) and the drift is at most
`X(h/f + h^{3/2}/√f)` (`near_point_drift`, `c² = 1/f`), which integrates over the near times to `X C_qN ≤ C_op/8`
((10.37)). The square sum of the martingale integrand is at most `2(C_B C_op⁴ C_P/M) h²` (`point_noise` with the test
bound `h² f`), whose integral is `≤ 2(C_B C_op⁴ C_P/M)(1 + 2b)(1 + log M)`, so the martingale stays below `C_op/8` off an event
bounded by `scalar_maximal`. Then `λ_t < λ_{T_f} + C_op/4 < 3C_op/4` if `λ_{T_f} < C_op/2` (`near_run`).
-/

@[expose] public section

open MeasureTheory Matrix QD.Lib QD.Lib.BlockRun
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

/-- The logarithm of the profile does not decrease in time, so its derivative is nonnegative. -/
lemma log_profAt_deriv_nonneg {Cpr q η s d : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (hq : 0 ≤ q)
    (hs : 0 < 1 - s + η) (hd : HasDerivAt (fun s => Real.log (profAt Cpr q η x y s)) d s) : 0 ≤ d := by
  have hmem : s ∈ Set.Iio (1 + η) := by
    simp only [Set.mem_Iio]
    linarith
  have hacc := (PerfectSpace.univ_preperfect.open_inter (isOpen_Iio (a := 1 + η))) s ⟨hmem, Set.mem_univ _⟩
  rw [Set.inter_univ] at hacc
  refine hd.hasDerivWithinAt.nonneg_of_monotoneOn hacc fun a ha b hb hab => ?_
  have ha' : 0 < 1 - a + η := by
    simp only [Set.mem_Iio] at ha
    linarith
  have hb' : 0 < 1 - b + η := by
    simp only [Set.mem_Iio] at hb
    linarith
  exact Real.log_le_log (profAt_pos x y hCq ha')
    (sqProfile_mono x y hCq hq (heightLength_pos' ha') (QD.Lib.DoublingScales.heightLength_le hab hb'))

/-- With `c ≥ 0` and `c² f = 1`, the near bound `c² h + c h^{3/2}` is `h/f + h^{3/2}/√f`. -/
lemma near_weight_eq {c f h : ℝ} (hc : 0 ≤ c) (hf : 0 < f) (hcf : c ^ 2 * f = 1) :
    c ^ 2 * h + c * h ^ (3 / 2 : ℝ) = h / f + h ^ (3 / 2 : ℝ) / √f := by
  have h1 : (c * √f) ^ 2 = 1 := by rw [mul_pow, Real.sq_sqrt hf.le]; exact hcf
  have h2 : c * √f = 1 := (pow_eq_one_iff_of_nonneg (mul_nonneg hc (Real.sqrt_nonneg _)) two_ne_zero).1 h1
  have h3 : c = (√f)⁻¹ := eq_inv_of_mul_eq_one_left h2
  rw [h3, inv_pow, Real.sq_sqrt hf.le, div_eq_mul_inv, div_eq_mul_inv]
  ring

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ} {M : ℕ} {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- **The near run.** -/
theorem near_run (hItoF : QD.ItoFormula.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hW : IsBrownianFamily P ℱ W)
    (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (hFs : ContDiff ℝ 2 F)
    (hlow : ∀ B, Cop / 16 ≤ F B) (hCop : 16 < Cop)
    {Cpr q η CB CP Cq Cm CqN L b : ℝ} {x y : Fin 3 → ℤ} (hCpr : 0 < Cpr) (hq40 : 40 ≤ q)
    (hη1 : η ≤ 1) (hCB : 0 < CB) (hCP : 0 < CP) (hCq0 : 0 ≤ Cq)
    {Z NZ DZ : ℝ≥0 → Ω → (Fin M → Fin M → ℂ)} {BZ : κ → ℝ≥0 → Ω → Matrix (Fin M) (Fin M) ℂ}
    (hZ : IsStronglyProgressive ℱ Z) (hNZ : IsItoIntegral P ℱ W (fun i t ω => (BZ i t ω : Fin M → Fin M → ℂ)) NZ)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume ((0 : ℝ≥0) : ℝ) t)
    {ρ : Ω → WithTop ℝ≥0} (hρ : IsStoppingTime ℱ ρ) {T Tf : ℝ≥0} (hρT : ∀ ω, ρ ω ≤ T)
    (hT : 0 < 1 - (T : ℝ) + η)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t)
    (hpt : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ ρ ω → Tf ≤ s →
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤
          CB * Cop ^ 4 * CP / M * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s) ∧
      (Tf < s →
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of (Z s ω)) ^ 2 ≤ Cm * profAt Cpr q η x y s ∧
        (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
          ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤ CB * Cop ^ 4 * CP / M * heightLength (1 - s) η) ∧
        ‖Matrix.of (DZ s ω)‖ ≤ Cq / (M : ℝ) ^ 2 * heightLength (1 - s) η ^ (3 / 2 : ℝ) ∧
        ‖∑ i, BZ i s ω * (BZ i s ω)ᴴ‖ ≤ CB * Cop ^ (3 / 2 : ℝ) * heightLength (1 - s) η ∧
        ‖∑ i, (BZ i s ω)ᴴ * BZ i s ω‖ ≤ CB * Cop ^ (3 / 2 : ℝ) * heightLength (1 - s) η))
    {N : Set ℝ} (hNm : MeasurableSet N) (hsub : Set.Ioc (Tf : ℝ) T ⊆ N)
    (hFi : IntegrableOn (fun s => heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s)) N)
    (hFb : ∫ s in N, (heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s)) ≤ CqN)
    (hF0 : ∀ s ∈ N, 0 ≤ heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s))
    (hsmall : (Cq / (M : ℝ) ^ 2 + 96 * CB * √Cop + 192 * CB * Cop ^ 3 * CP / M +
      384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5) * CqN ≤ Cop / 8)
    (hL : 0 < L) (hLT : heightLength (1 - T) η ≤ L) (hb0 : 0 ≤ b) (hLM : L ≤ (M : ℝ) ^ b) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (2 * Real.exp (-((Cop / 8) ^ 2 /
        (2 * (CB * Cop ^ 4 * CP / M) * ((1 + 2 * b) * (1 + Real.log M)))) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω → Tf ≤ t →
        F (cInv Cpr q η x y Tf • Matrix.of (Z Tf ω)) < Cop / 2 →
        F (cInv Cpr q η x y t • Matrix.of (Z t ω)) < 3 * Cop / 4 := by
  set c := cInv Cpr q η x y with hcdef
  have hCq : 0 < Cpr * q := mul_pos hCpr (by linarith)
  have hq0 : 0 ≤ q := by linarith
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hCop0 : 0 < Cop := by linarith
  have hFd : Differentiable ℝ F := hFs.differentiable (by norm_num)
  have hbase : ∀ s : ℝ, s ≤ T → 0 < 1 - s + η := fun s hs => by linarith
  have hcC : ∀ s : ℝ, s < 1 + η → ContDiffAt ℝ 2 c s := fun s hs => contDiffAt_cInv hCq (by linarith)
  have hderiv : ∀ s : ℝ, s ≤ T → HasDerivAt c (-(deriv (fun r => Real.log (profAt Cpr q η x y r)) s / 2 * c s)) s ∧
      0 ≤ deriv (fun r => Real.log (profAt Cpr q η x y r)) s := fun s hs => by
    have hb := hbase s hs
    have hd : HasDerivAt (fun r => Real.log (profAt Cpr q η x y r))
        (deriv (fun r => Real.log (profAt Cpr q η x y r)) s) s :=
      (((contDiffAt_profAt x y hCq hb).differentiableAt (by norm_num)).log
        (profAt_pos x y hCq hb).ne').hasDerivAt
    exact ⟨hasDerivAt_cInv hd, log_profAt_deriv_nonneg x y hCq hq0 hb hd⟩
  have htT : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ ρ ω → t ≤ T := fun ω t ht =>
    WithTop.coe_le_coe.1 (ht.trans (hρT ω))
  have hD' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume Tf t := by
    filter_upwards [hD] with ω hω t
    exact (hω Tf).symm.trans (hω t)
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, Tf ≤ t → (t : WithTop ℝ≥0) ≤ ρ ω →
      Z t ω = Z Tf ω + (NZ t ω - NZ Tf ω) + timeIntegral (fun s => DZ s ω) Tf t ∧ (t : ℝ) < 1 + η := by
    filter_upwards [hdec, hD] with ω hω hi t h1 h2
    have hTfρ : (Tf : WithTop ℝ≥0) ≤ ρ ω := (WithTop.coe_le_coe.2 h1).trans h2
    refine ⟨?_, by linarith [NNReal.coe_le_coe.2 (htT ω t h2)]⟩
    rw [hω t h2, hω Tf hTfρ]
    unfold timeIntegral
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi Tf) ((hi Tf).symm.trans (hi t))]
    abel
  obtain ⟨Nφ, hNφ, hform⟩ := QD.Lib.TimeIto.time_ito hItoF hW
    (contDiffOn_comp_lev contDiff_id hFs hcC) hρ hZ hNZ hD' hdec'
  have hN0 : ∀ᵐ ω ∂P, Nφ 0 ω = 0 := by
    have h := (hNφ LinearMap.id).2.2.2.1
    simpa using h
  -- the bracket density and its integral
  set c₀ : ℝ := 2 * (CB * Cop ^ 4 * CP / M) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  set a : ℝ≥0 → ℝ := fun s => c₀ * heightLength (1 - (s : ℝ)) η ^ 2 with ha
  obtain ⟨hai, haeq, hab⟩ := far_time_integral (t := T) hc₀0.le hT hη1 hL hLT hb0 hM1 hLM
  set E : Set Ω := {ω | ∃ s ∈ Set.Icc 0 T, Cop / 8 ≤ |Nφ s ω - Nφ 0 ω|} with hE
  refine ⟨E, ?_, ?_⟩
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ T) with hT0 | hT0
    · have e : E = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨s, hs, hv⟩ := hω
        have hs0 : s = 0 := le_antisymm (hT0 ▸ hs.2) zero_le
        rw [hs0, sub_self, abs_zero] at hv
        linarith
      rw [e, measure_empty]
      exact zero_le
    have hpos : 0 < timeIntegral a 0 T := by
      rw [haeq]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) (NNReal.coe_pos.2 hT0)
      · exact (far_integral_le hc₀0.le T.coe_nonneg hT hη1 hL hLT hb0 hM1 hLM).1
      · exact mul_pos hc₀0 (pow_pos (heightLength_pos' (hbase s hs.2.le)) 2)
    have hba : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → s ≤ T → ∑ i, ({ω' | Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω'}.indicator
        (fun ω' => fderiv ℝ (id ∘ lev F c) ((s : ℝ), Z s ω') ((0 : ℝ), (BZ i s ω' : Fin M → Fin M → ℂ))) ω) ^ 2
          ≤ a s := by
      filter_upwards [hpt] with ω hω s _ hs
      have ha0 : 0 ≤ a s := mul_nonneg hc₀0.le (sq_nonneg _)
      by_cases hl : Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω
      · have hmem : ω ∈ {ω' | Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω'} := hl
        simp only [Set.indicator_of_mem hmem]
        have hsc := (hω s hl.2 hl.1).1
        have hb := hbase s hs
        have hf0 := profAt_pos x y hCq hb (η := η)
        have hS0 : 0 ≤ CB * Cop ^ 4 * CP / M * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s := by positivity
        have hcs : HasDerivAt c (deriv c s) s := ((hcC s (by linarith)).differentiableAt (by norm_num)).hasDerivAt
        have hG : |deriv (id : ℝ → ℝ) (lev F c ((s : ℝ), Z s ω))| ≤ 1 := by rw [deriv_id, abs_one]
        refine (point_noise hM hF hFd differentiable_id hcs hS0 hG (fun i => BZ i s ω) hsc).trans_eq ?_
        have hcf := cInv_sq_mul (x := x) (y := y) hCq hb
        rw [← hcdef] at hcf
        calc (1 : ℝ) ^ 2 * (2 * (c s ^ 2 * (CB * Cop ^ 4 * CP / M * heightLength (1 - s) η ^ 2 *
              profAt Cpr q η x y s))) =
            2 * (CB * Cop ^ 4 * CP / M) * heightLength (1 - s) η ^ 2 * (c s ^ 2 * profAt Cpr q η x y s) := by
              ring
          _ = a s := by rw [hcf, mul_one]
      · have hnot : ω ∉ {ω' | Tf ≤ s ∧ (s : WithTop ℝ≥0) ≤ ρ ω'} := hl
        simp only [Set.indicator_of_notMem hnot]
        simpa using ha0
    have h1 := scalar_maximal hMax hW hNφ zero_le hai hpos hba (v := Cop / 8) (by positivity)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h2 : (Cop / 8) ^ 2 / (c₀ * ((1 + 2 * b) * (1 + Real.log M))) ≤ (Cop / 8) ^ 2 / timeIntegral a 0 T :=
      div_le_div_of_nonneg_left (by positivity) hpos hab
    linarith
  · filter_upwards [hform, hN0, hpt] with ω hf hNω hpω hEω t ht htf h0
    have htT' := htT ω t ht
    have htT'' : (t : ℝ) ≤ T := NNReal.coe_le_coe.2 htT'
    have htf' : (Tf : ℝ) ≤ t := NNReal.coe_le_coe.2 htf
    have hnoise : Nφ t ω < Cop / 8 := by
      by_contra hc'
      refine hEω ⟨t, ⟨zero_le, htT'⟩, ?_⟩
      rw [hNω, sub_zero]
      exact (not_lt.1 hc').trans (le_abs_self _)
    -- the integrated drift
    set Fn : ℝ → ℝ := fun s => heightLength (1 - s) η / profAt Cpr q η x y s +
      heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(profAt Cpr q η x y s) with hFn
    set X : ℝ := Cq / (M : ℝ) ^ 2 + 96 * CB * √Cop + 192 * CB * Cop ^ 3 * CP / M +
      384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5 with hX
    have hX0 : 0 ≤ X := by positivity
    have hsubt : Set.Ioc (Tf : ℝ) t ⊆ N := (Set.Ioc_subset_Ioc_right htT'').trans hsub
    have hCqN : 0 ≤ CqN := (setIntegral_nonneg hNm hF0).trans hFb
    have hdr : timeIntegral (fun s => fderiv ℝ (id ∘ lev F c) ((s : ℝ), Z s ω) ((1 : ℝ), DZ s ω) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (id ∘ lev F c)) ((s : ℝ), Z s ω)
          ((0 : ℝ), (BZ i s ω : Fin M → Fin M → ℂ)) ((0 : ℝ), (BZ i s ω : Fin M → Fin M → ℂ))) Tf t ≤ X * CqN := by
      unfold timeIntegral
      by_cases hDi : IntervalIntegrable (fun r : ℝ => fderiv ℝ (id ∘ lev F c) (((r.toNNReal : ℝ≥0) : ℝ),
          Z r.toNNReal ω) ((1 : ℝ), DZ r.toNNReal ω) + (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (id ∘ lev F c))
            (((r.toNNReal : ℝ≥0) : ℝ), Z r.toNNReal ω) ((0 : ℝ), (BZ i r.toNNReal ω : Fin M → Fin M → ℂ))
              ((0 : ℝ), (BZ i r.toNNReal ω : Fin M → Fin M → ℂ))) volume Tf t
      · have hFt : IntervalIntegrable Fn volume Tf t := intervalIntegrable_of_near htf' hsubt hFi
        refine (intervalIntegral.integral_mono_on_of_le_Ioo htf' hDi (hFt.const_mul X) fun r hr => ?_).trans ?_
        · have hr0 : 0 ≤ r := Tf.coe_nonneg.trans hr.1.le
          have hrc : ((r.toNNReal : ℝ≥0) : ℝ) = r := Real.coe_toNNReal r hr0
          have hrt : r.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hr.2.le
          have hrf : Tf < r.toNNReal := by rw [← NNReal.coe_lt_coe, hrc]; exact hr.1
          have hrT : r ≤ T := hr.2.le.trans htT''
          have hb := hbase r hrT
          obtain ⟨hmom, htest, hdz, hx, hy⟩ := hpω r.toNNReal ((WithTop.coe_le_coe.2 hrt).trans ht) hrf.le
            |>.2 hrf
          rw [hrc] at hmom htest hdz hx hy ⊢
          obtain ⟨hcd, hd0⟩ := hderiv r hrT
          have hcf := cInv_sq_mul (x := x) (y := y) hCq hb
          rw [← hcdef] at hcf
          have hf0 := profAt_pos x y hCq hb (η := η)
          have h2 := near_point_drift hM hF hFs hlow hCop hcC (by linarith) hcd (cInv_pos _).le hcf (by linarith)
            (heightLength_pos' hb).le hCB.le hCP.le hCq0 hMr (Z r.toNNReal ω) (DZ r.toNNReal ω)
            (fun i => BZ i r.toNNReal ω) hx hy htest hdz hmom
          refine h2.trans_eq ?_
          rw [near_weight_eq (cInv_pos _).le hf0 hcf]
        · rw [intervalIntegral.integral_const_mul]
          exact mul_le_mul_of_nonneg_left ((intervalIntegral_le_near htf' hsubt hNm hFi hF0).trans hFb) hX0
      · rw [intervalIntegral.integral_undef hDi]
        exact mul_nonneg hX0 hCqN
    have hφ := hf t htf ht
    change F (c t • Matrix.of (Z t ω)) = F (c Tf • Matrix.of (Z Tf ω)) + Nφ t ω + _ at hφ
    rw [hφ]
    linarith

end QD.M6Pole
