module

public import QD.Proofs.M6Moment.FarIto
public import QD.Proofs.M6Moment.FarPoint
public import QD.Lib.BlockRunTimeSq
public import QD.Lib.BlockRunScalar

/-!
# Lemma 10.9: the far interval

Up to a stopping time `τ ≤ T_f`, Itô's formula for `ψ(R_t)`, `R_t = Y_t/(C_mom f_t)` (`far_ito`), the pointwise drift bound
`far_point_drift` integrated with `far_integral_le` (at most `1/4`), and `ψ(R_0) = 0` give `ψ(R_t) ≤ N_t + 1/4`. Outside the
event that the martingale `N` (which starts at zero) moves by `3/4` on `[0, T_f]`, whose probability `scalar_maximal` bounds
with the bracket density `far_point_noise`, `ψ(R_t) < 1`, hence `R_t < 1/16` (`far_run`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {M : ℕ}

/-- The ratio is `Y/(C_mom f)`. -/
lemma ratio_coef_eq {Cm Cpr q η s : ℝ} (x y : Fin 3 → ℤ) (Z : Fin M → Fin M → ℂ) :
    ratio (coef ((M : ℝ) ^ (-(1 / 8 : ℝ)) / Cm) Cpr q η x y) (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)
      (s, Z) = normMoment Z / (Cm * profAt Cpr q η x y s) := by
  have e : (2 * ((8 : ℕ) : ℝ)) = 16 := by norm_num
  simp only [ratio, coef, normMoment, QD.M2Schatten.sqSchatten, e]
  ring

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The far interval.** -/
theorem far_run (hItoF : QD.ItoFormula.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hW : IsBrownianFamily P ℱ W)
    (hM : 0 < M)
    (hF1 : ∀ Z : Fin M → Fin M → ℂ, ∃ (L : (Fin M → Fin M → ℂ) →L[ℝ] ℝ) (Γ : Matrix (Fin M) (Fin M) ℂ),
      HasFDerivAt (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) L Z ∧
      (∀ Z', L Z' = (Γᴴ * Matrix.of Z').trace.re) ∧
      schattenNorm 1 Γ ≤ 2 * ((Matrix.of Z).rank : ℝ) ^ (1 / (2 * ((8 : ℕ) : ℝ))) *
        schattenNorm (2 * ((8 : ℕ) : ℝ)) (Matrix.of Z))
    {CS : ℝ}
    (hF2 : ∀ (B : κ → Matrix (Fin M) (Fin M) ℂ) (Z : Fin M → Fin M → ℂ), Z ≠ 0 →
      ContDiffAt ℝ 2 (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8) Z ∧
      (1 / 2 : ℝ) * ∑ i, fderiv ℝ (fderiv ℝ (QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8)) Z
          (B i : Fin M → Fin M → ℂ) (B i : Fin M → Fin M → ℂ) ≤
        CS * ((8 : ℕ) : ℝ) * max (schattenNorm ((8 : ℕ) : ℝ) (∑ i, (B i)ᴴ * B i))
          (schattenNorm ((8 : ℕ) : ℝ) (∑ i, B i * (B i)ᴴ)))
    {K K₁ Cm Cpr q η CB A Wk L b : ℝ} {x y : Fin 3 → ℤ}
    (hK : ∀ r, |deriv (deriv trans) r| ≤ K) (hK₁ : ∀ r, |deriv trans r| ≤ K₁) (hK₁0 : 0 < K₁) (hCS : 0 ≤ CS)
    (hCm : 0 < Cm) (hCpr : 0 < Cpr) (hq : 40 ≤ q) (hη1 : η ≤ 1) (hWk : 0 < Wk)
    {Z NZ DZ : ℝ≥0 → Ω → (Fin M → Fin M → ℂ)} {BZ : κ → ℝ≥0 → Ω → Matrix (Fin M) (Fin M) ℂ}
    (hZ : IsStronglyProgressive ℱ Z) (hNZ : IsItoIntegral P ℱ W (fun i t ω => (BZ i t ω : Fin M → Fin M → ℂ)) NZ)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume ((0 : ℝ≥0) : ℝ) t)
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {Tf : ℝ≥0} (hτTf : ∀ ω, τ ω ≤ Tf)
    (hTf : 0 < 1 - (Tf : ℝ) + η)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t)
    (hfar : ∀ s : ℝ, 0 ≤ s → s < Tf → ∃ d, HasDerivAt (fun s => Real.log (profAt Cpr q η x y s)) d s ∧
      q * heightLength (1 - s) η ^ 2 / 4 ≤ d)
    (hpt : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ τ ω →
      normMoment (Z s ω) ≤ Cm * profAt Cpr q η x y s ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤ Wk * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s) ∧
      ((s : ℝ) < Tf →
        ‖Matrix.of (DZ s ω)‖ ≤
          A * (heightLength (1 - s) η ^ 2 * profile Cpr q (heightLength (1 - s) η) x y) ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, (BZ i s ω)ᴴ * BZ i s ω) ≤
          CB * Cm * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm ((8 : ℕ) : ℝ) (∑ i, BZ i s ω * (BZ i s ω)ᴴ) ≤
          CB * Cm * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s))
    (hq128 : 2 * A / √Cm + 8 * CS * CB ≤ q / 128)
    (h0 : ∀ᵐ ω ∂P, normMoment (Z 0 ω) ≤ Cm * profAt Cpr q η x y 0 / 32)
    (hL : 0 < L) (hLT : heightLength (1 - Tf) η ≤ L) (hb0 : 0 ≤ b) (hM1 : 1 ≤ (M : ℝ)) (hLM : L ≤ (M : ℝ) ^ b)
    (hsmall : (1 / 2) * K * (4 * Wk / Cm) * ((1 + 2 * b) * (1 + Real.log M)) ≤ 1 / 4) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (2 * Real.exp (-((3 / 4) ^ 2 /
        (K₁ ^ 2 * (4 * Wk / Cm) * ((1 + 2 * b) * (1 + Real.log M)))) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        normMoment (Z t ω) < Cm * profAt Cpr q η x y t / 16 := by
  set k : ℝ := (M : ℝ) ^ (-(1 / 8 : ℝ)) with hk
  set c := coef (k / Cm) Cpr q η x y with hc
  set F := QD.M2Schatten.sqSchatten (m := Fin M) (n := Fin M) 8 with hFdef
  have hCq : 0 < Cpr * q := mul_pos hCpr (by linarith)
  have hFc : Continuous F := continuous_sqSchatten fun Z => by
    obtain ⟨L, -, hL, -⟩ := hF1 Z
    exact ⟨L, hL⟩
  have hbase : ∀ s : ℝ, s ≤ Tf → 0 < 1 - s + η := fun s hs => by linarith
  have htTf : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → t ≤ Tf := fun ω t ht =>
    WithTop.coe_le_coe.1 (ht.trans (hτTf ω))
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t ∧ (t : ℝ) < 1 + η := by
    filter_upwards [hdec] with ω hω t ht
    refine ⟨hω t ht, ?_⟩
    have := NNReal.coe_le_coe.2 (htTf ω t ht)
    linarith
  obtain ⟨Nφ, hNφ, hform⟩ := far_ito hItoF hW (c := c) (F := F) (e := 1 + η)
    (fun t ht => contDiffAt_coef x y hCq (by linarith)) hFc sqSchatten_zero
    (fun Z hZ => (hF2 (fun _ => 0) Z hZ).1) hτ hZ hNZ hD hdec'
  have hN0 : ∀ᵐ ω ∂P, Nφ 0 ω = 0 := by
    have h := (hNφ LinearMap.id).2.2.2.1
    simpa using h
  -- the bracket density and its integral
  set c₀ : ℝ := K₁ ^ 2 * (4 * Wk / Cm) with hc₀
  have hc₀0 : 0 < c₀ := mul_pos (pow_pos hK₁0 2) (div_pos (mul_pos four_pos hWk) hCm)
  set a : ℝ≥0 → ℝ := fun s => c₀ * heightLength (1 - (s : ℝ)) η ^ 2 with ha
  obtain ⟨hai, haeq, hab⟩ := far_time_integral (t := Tf) hc₀0.le hTf hη1 hL hLT hb0 hM1 hLM
  set E : Set Ω := {ω | ∃ s ∈ Set.Icc 0 Tf, 3 / 4 ≤ |Nφ s ω - Nφ 0 ω|} with hE
  refine ⟨E, ?_, ?_⟩
  · rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ Tf) with hT0 | hT0
    · have e : E = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun ω hω => ?_
        obtain ⟨s, hs, hv⟩ := hω
        have hs0 : s = 0 := le_antisymm (hT0 ▸ hs.2) zero_le
        rw [hs0, sub_self, abs_zero] at hv
        norm_num at hv
      rw [e, measure_empty]
      exact zero_le
    have hpos : 0 < timeIntegral a 0 Tf := by
      rw [haeq]
      refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun s hs => ?_) (NNReal.coe_pos.2 hT0)
      · exact (far_integral_le hc₀0.le Tf.coe_nonneg hTf hη1 hL hLT hb0 hM1 hLM).1
      · exact mul_pos hc₀0 (pow_pos (heightLength_pos' (hbase s hs.2.le)) 2)
    have hba : ∀ᵐ ω ∂P, ∀ s, 0 ≤ s → s ≤ Tf → ∑ i, ({ω' | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
        (fun ω' => fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) ((s : ℝ), Z s ω') ((0 : ℝ), (BZ i s ω' : Fin M → Fin M → ℂ))) ω) ^ 2
          ≤ a s := by
      filter_upwards [hpt] with ω hω s _ hs
      have ha0 : 0 ≤ a s := mul_nonneg hc₀0.le (sq_nonneg _)
      by_cases hl : (s : WithTop ℝ≥0) ≤ τ ω
      · have hmem : ω ∈ {ω' | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} := ⟨zero_le, hl⟩
        simp only [Set.indicator_of_mem hmem]
        obtain ⟨hmom, hsc, -⟩ := hω s hl
        have hV0 : 0 ≤ Wk * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s :=
          mul_nonneg (mul_nonneg hWk.le (sq_nonneg _)) (profAt_pos x y hCq (hbase s hs)).le
        refine (far_point_noise (B := fun i => BZ i s ω) hM hF1 hK₁ hCm hCq (hbase s hs) hmom hV0 hsc
          le_rfl).trans_eq ?_
        change K₁ ^ 2 * (4 * Wk * heightLength (1 - s) η ^ 2 / Cm) = c₀ * heightLength (1 - (s : ℝ)) η ^ 2
        rw [hc₀]
        ring
      · have hnot : ω ∉ {ω' | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} := fun h => hl h.2
        simp only [Set.indicator_of_notMem hnot]
        simpa using ha0
    have h1 := scalar_maximal hMax hW hNφ zero_le hai hpos hba (v := 3 / 4) (by norm_num)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h2 : (3 / 4 : ℝ) ^ 2 / (c₀ * ((1 + 2 * b) * (1 + Real.log M))) ≤ (3 / 4) ^ 2 / timeIntegral a 0 Tf :=
      div_le_div_of_nonneg_left (by norm_num) hpos hab
    linarith
  · filter_upwards [hform, hN0, h0, hpt] with ω hf hNω h0ω hpω hEω t ht
    have htT := htTf ω t ht
    have hdiff : |Nφ t ω - Nφ 0 ω| < 3 / 4 := by
      by_contra hc'
      exact hEω ⟨t, ⟨zero_le, htT⟩, not_lt.1 hc'⟩
    have hψ0 : trans (ratio c F ((0 : ℝ), Z 0 ω)) = 0 := by
      refine trans_of_le ?_
      rw [hc, hFdef, ratio_coef_eq]
      have hf0 := profAt_pos x y hCq (η := η) (t := 0) (by linarith [hbase 0 Tf.coe_nonneg])
      rw [div_le_iff₀ (mul_pos hCm hf0)]
      linarith
    -- the integrated drift
    have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
    have hc1 : 0 ≤ (1 / 2) * K * (4 * Wk / Cm) := by positivity
    have htb : 0 < 1 - (t : ℝ) + η := hbase t (NNReal.coe_le_coe.2 htT)
    have htL : heightLength (1 - t) η ≤ L := (QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 htT) hTf).trans hLT
    obtain ⟨hgi, -, hgb⟩ := far_time_integral (t := t) hc1 htb hη1 hL htL hb0 hM1 hLM
    have hdr := timeIntegral_le_of_lt
      (D := fun s => fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) ((s : ℝ), Z s ω) ((1 : ℝ), DZ s ω) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F)) ((s : ℝ), Z s ω)
          ((0 : ℝ), (BZ i s ω : Fin M → Fin M → ℂ)) ((0 : ℝ), (BZ i s ω : Fin M → Fin M → ℂ)))
      (g := fun s : ℝ≥0 => (1 / 2) * K * (4 * Wk / Cm) * heightLength (1 - (s : ℝ)) η ^ 2) hgi (fun s => mul_nonneg hc1 (sq_nonneg _)) (fun s hs => by
      have hsl : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.2 hs.le).trans ht
      have hsT : (s : ℝ) < Tf := lt_of_lt_of_le (NNReal.coe_lt_coe.2 hs) (NNReal.coe_le_coe.2 htT)
      obtain ⟨hmom, hsc, hfb⟩ := hpω s hsl
      obtain ⟨hdz, hx, hy⟩ := hfb hsT
      have hV0 : 0 ≤ Wk * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s :=
        mul_nonneg (mul_nonneg hWk.le (sq_nonneg _)) (profAt_pos x y hCq (hbase s hsT.le)).le
      refine (far_point_drift (B := fun i => BZ i s ω) (DZ := Matrix.of (DZ s ω)) hM hF1 (fun Z hZ => hF2 _ Z hZ) hK hCS hCm
        hCpr hq (hbase s hsT.le) (hfar s s.coe_nonneg hsT) hmom hdz hx hy hq128 hV0 hsc le_rfl).trans_eq ?_
      ring)
    have hI : trans (ratio c F ((t : ℝ), Z t ω)) < 1 := by
      rw [hf t ht, hψ0]
      have h3 : Nφ t ω ≤ |Nφ t ω - 0| := by rw [sub_zero]; exact le_abs_self _
      rw [hNω] at hdiff
      linarith
    have hR : ratio c F ((t : ℝ), Z t ω) < 1 / 16 := by
      by_contra hc'
      have := trans_of_ge (not_lt.1 hc')
      linarith
    rw [hc, hFdef, ratio_coef_eq] at hR
    have hft := profAt_pos x y hCq (η := η) (t := t) htb
    rw [div_lt_iff₀ (mul_pos hCm hft)] at hR
    linarith

end QD.M6Moment
