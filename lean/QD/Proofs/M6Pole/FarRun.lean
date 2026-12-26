module

public import QD.Proofs.M6Pole.FarPt
public import QD.Lib.TimeIto
public import QD.Lib.BlockRunScalar
public import QD.Lib.BlockRunFarIntegral
public import QD.Lib.DoublingScales
public import QD.Lib.BlockRunTimeSq

/-!
# Lemma 10.10, Step 2: the far run

Along a path `Z` with `Z_t = Z_0 + N_t + ∫ D` up to a stopping time `τ ≤ T_f`, Itô's formula (`QD.Lib.TimeIto.time_ito`) for
`φ = ψ(λ/k)`, `λ = F(c Z)`, `k = 8 C_op`, `c = 1/p` (`cInv`): the drift is at most `½(K₀/k²)·2W h²` and the square sum of the
martingale integrand at most `(K₁/k)²·2W h²` (`far_point_drift`, `point_noise`); `∫₀^{T_f} h² ≤ (1 + 2b)(1 + log M)`
(`far_time_integral`). If `λ_0 < C_op/4` (so `φ_0 = 0`), the integrated drift is `≤ 1/4` and the martingale stays below `3/4`
off an event of probability `≤ 2exp(-(9/16)/(∫ a)/2)` (`QD.Lib.BlockRun.scalar_maximal`), then `ψ(λ_t/k) < 1`, i.e.
`λ_t < C_op/2` up to `τ` (`far_run`).
-/

@[expose] public section

open MeasureTheory Matrix QD.Lib QD.Lib.BlockRun
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.M6Pole

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ} {M : ℕ} {Cop : ℝ} {F : Matrix (Fin M) (Fin M) ℂ → ℝ}

/-- **The far run.** -/
theorem far_run (hItoF : QD.ItoFormula.Stmt) (hMax : QD.M6MaximumClaim.Stmt) (hW : IsBrownianFamily P ℱ W)
    (hM : 1 ≤ M) (hF : ∀ B, M6.IsPoleLevel Cop (dilation B) (F B)) (hFs : ContDiff ℝ 2 F)
    (hlow : ∀ B, Cop / 16 ≤ F B) (hCop : 16 < Cop) {K₀ K₁ : ℝ} (hK₀ : ∀ r, |deriv (deriv trans) r| ≤ K₀)
    (hK₁ : ∀ r, |deriv trans r| ≤ K₁) (hK₁0 : 0 < K₁)
    {Cpr q η CB CP Cq Cm L b : ℝ} {x y : Fin 3 → ℤ} (hCpr : 0 < Cpr) (hq40 : 40 ≤ q) (hq : 128 * (32 * CB + 1) ≤ q)
    (hη1 : η ≤ 1) (hCB : 0 < CB) (hCP : 0 < CP)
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
      (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 16 (Matrix.of (Z s ω)) ^ 2 ≤ Cm * profAt Cpr q η x y s ∧
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (BZ ι s ω *ᵥ ψ')‖ ^ 2 ≤
          CB * Cop ^ 4 * CP / M * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s) ∧
      ((s : ℝ) < Tf →
        ‖Matrix.of (DZ s ω)‖ ≤ Cq / (M : ℝ) ^ 2 *
          (heightLength (1 - s) η ^ 2 * profile Cpr q (heightLength (1 - s) η) x y) ∧
        ‖∑ i, BZ i s ω * (BZ i s ω)ᴴ‖ ≤ CB * Cop ^ 2 * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s ∧
        ‖∑ i, (BZ i s ω)ᴴ * BZ i s ω‖ ≤ CB * Cop ^ 2 * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s))
    (hsmall : Cq / (M : ℝ) ^ 2 + 192 * CB * CP * Cop ^ 3 / M + 384 * 32 ^ 8 * CB * CP * Cm ^ 4 / Cop ^ 5 ≤ 3 * Cop)
    (h0 : ∀ᵐ ω ∂P, F (cInv Cpr q η x y 0 • Matrix.of (Z 0 ω)) < Cop / 4)
    (hL : 0 < L) (hLT : heightLength (1 - Tf) η ≤ L) (hb0 : 0 ≤ b) (hLM : L ≤ (M : ℝ) ^ b)
    (hsmallF : (1 / 2) * (K₀ / (8 * Cop) / (8 * Cop)) * (2 * (CB * Cop ^ 4 * CP / M)) *
      ((1 + 2 * b) * (1 + Real.log M)) ≤ 1 / 4) :
    ∃ E : Set Ω, P E ≤ ENNReal.ofReal (2 * Real.exp (-((3 / 4) ^ 2 /
        ((K₁ / (8 * Cop)) ^ 2 * (2 * (CB * Cop ^ 4 * CP / M)) * ((1 + 2 * b) * (1 + Real.log M)))) / 2)) ∧
      ∀ᵐ ω ∂P, ω ∉ E → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        F (cInv Cpr q η x y t • Matrix.of (Z t ω)) < Cop / 2 := by
  set c := cInv Cpr q η x y with hcdef
  set k : ℝ := 8 * Cop with hkdef
  have hk : 0 < k := by linarith
  have hCq : 0 < Cpr * q := mul_pos hCpr (by linarith)
  have hq0 : 0 ≤ q := by linarith
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 (by omega)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hFd : Differentiable ℝ F := hFs.differentiable (by norm_num)
  have hbase : ∀ s : ℝ, s ≤ Tf → 0 < 1 - s + η := fun s hs => by linarith
  have hcC : ∀ s : ℝ, s < 1 + η → ContDiffAt ℝ 2 c s := fun s hs => contDiffAt_cInv hCq (by linarith)
  have htTf : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ ω → t ≤ Tf := fun ω t ht =>
    WithTop.coe_le_coe.1 (ht.trans (hτTf ω))
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t ∧ (t : ℝ) < 1 + η := by
    filter_upwards [hdec] with ω hω t _ ht
    refine ⟨hω t ht, ?_⟩
    have := NNReal.coe_le_coe.2 (htTf ω t ht)
    linarith
  obtain ⟨Nφ, hNφ, hform⟩ := QD.Lib.TimeIto.time_ito hItoF hW
    (contDiffOn_comp_lev (contDiff_farG k) hFs hcC) hτ hZ hNZ hD hdec'
  have hN0 : ∀ᵐ ω ∂P, Nφ 0 ω = 0 := by
    have h := (hNφ LinearMap.id).2.2.2.1
    simpa using h
  -- the bracket density and its integral
  set c₀ : ℝ := (K₁ / k) ^ 2 * (2 * (CB * Cop ^ 4 * CP / M)) with hc₀
  have hc₀0 : 0 < c₀ := by positivity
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
        (fun ω' => fderiv ℝ (farG k ∘ lev F c) ((s : ℝ), Z s ω') ((0 : ℝ), (BZ i s ω' : Fin M → Fin M → ℂ))) ω) ^ 2
          ≤ a s := by
      filter_upwards [hpt] with ω hω s _ hs
      have ha0 : 0 ≤ a s := mul_nonneg hc₀0.le (sq_nonneg _)
      by_cases hl : (s : WithTop ℝ≥0) ≤ τ ω
      · have hmem : ω ∈ {ω' | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} := ⟨zero_le, hl⟩
        simp only [Set.indicator_of_mem hmem]
        obtain ⟨-, hsc, -⟩ := hω s hl
        have hb := hbase s hs
        have hf0 := profAt_pos x y hCq hb (η := η)
        have hS0 : 0 ≤ CB * Cop ^ 4 * CP / M * heightLength (1 - s) η ^ 2 * profAt Cpr q η x y s := by positivity
        have hcs : HasDerivAt c (deriv c s) s := ((hcC s (by linarith)).differentiableAt (by norm_num)).hasDerivAt
        refine (point_noise hM hF hFd ((contDiff_farG k).differentiable (by norm_num)) hcs hS0
          (abs_deriv_farG_le hk hK₁ _) (fun i => BZ i s ω) hsc).trans_eq ?_
        have hcf := cInv_sq_mul (x := x) (y := y) hCq hb
        rw [← hcdef] at hcf
        calc (K₁ / k) ^ 2 * (2 * (c s ^ 2 * (CB * Cop ^ 4 * CP / M * heightLength (1 - s) η ^ 2 *
              profAt Cpr q η x y s))) =
            (K₁ / k) ^ 2 * (2 * (CB * Cop ^ 4 * CP / M)) * heightLength (1 - s) η ^ 2 * (c s ^ 2 * profAt Cpr q η x y s) := by
              ring
          _ = a s := by rw [hcf, mul_one]
      · have hnot : ω ∉ {ω' | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'} := fun h => hl h.2
        simp only [Set.indicator_of_notMem hnot]
        simpa using ha0
    have h1 := scalar_maximal hMax hW hNφ zero_le hai hpos hba (v := 3 / 4) (by norm_num)
    refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) zero_le_two
    have h2 : (3 / 4 : ℝ) ^ 2 / (c₀ * ((1 + 2 * b) * (1 + Real.log M))) ≤ (3 / 4) ^ 2 / timeIntegral a 0 Tf :=
      div_le_div_of_nonneg_left (by norm_num) hpos hab
    have e : (K₁ / (8 * Cop)) ^ 2 * (2 * (CB * Cop ^ 4 * CP / M)) * ((1 + 2 * b) * (1 + Real.log M)) =
        c₀ * ((1 + 2 * b) * (1 + Real.log M)) := rfl
    rw [e]
    linarith
  · filter_upwards [hform, hN0, h0, hpt] with ω hf hNω h0ω hpω hEω t ht
    have htT := htTf ω t ht
    have hdiff : |Nφ t ω - Nφ 0 ω| < 3 / 4 := by
      by_contra hc'
      exact hEω ⟨t, ⟨zero_le, htT⟩, not_lt.1 hc'⟩
    have hψ0 : (farG k ∘ lev F c) ((((0 : ℝ≥0)) : ℝ), Z 0 ω) = 0 := by
      refine trans_of_le ?_
      change F (c ((0 : ℝ≥0) : ℝ) • Matrix.of (Z 0 ω)) / k ≤ 1 / 32
      rw [NNReal.coe_zero, div_le_iff₀ hk]
      linarith
    -- the integrated drift
    have hK0 : 0 ≤ K₀ := (abs_nonneg _).trans (hK₀ 0)
    have hc1 : 0 ≤ (1 / 2) * (K₀ / k / k) * (2 * (CB * Cop ^ 4 * CP / M)) := by positivity
    have htb : 0 < 1 - (t : ℝ) + η := hbase t (NNReal.coe_le_coe.2 htT)
    have htL : heightLength (1 - t) η ≤ L :=
      (QD.Lib.DoublingScales.heightLength_le (NNReal.coe_le_coe.2 htT) hTf).trans hLT
    obtain ⟨hgi, -, hgb⟩ := far_time_integral (t := t) hc1 htb hη1 hL htL hb0 hM1 hLM
    have hdr := timeIntegral_le_of_lt
      (D := fun s => fderiv ℝ (farG k ∘ lev F c) ((s : ℝ), Z s ω) ((1 : ℝ), DZ s ω) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (farG k ∘ lev F c)) ((s : ℝ), Z s ω)
          ((0 : ℝ), (BZ i s ω : Fin M → Fin M → ℂ)) ((0 : ℝ), (BZ i s ω : Fin M → Fin M → ℂ)))
      (g := fun s : ℝ≥0 => (1 / 2) * (K₀ / k / k) * (2 * (CB * Cop ^ 4 * CP / M)) * heightLength (1 - (s : ℝ)) η ^ 2)
      hgi (fun s => mul_nonneg hc1 (sq_nonneg _)) (fun s hs => by
      have hsl : (s : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.2 hs.le).trans ht
      have hsT : (s : ℝ) < Tf := lt_of_lt_of_le (NNReal.coe_lt_coe.2 hs) (NNReal.coe_le_coe.2 htT)
      obtain ⟨hmom, hsc, hfb⟩ := hpω s hsl
      obtain ⟨hdz, hx, hy⟩ := hfb hsT
      have hb := hbase s hsT.le
      obtain ⟨d₀, hd₀, hd₀q⟩ := hfar s s.coe_nonneg hsT
      have hcs := hasDerivAt_cInv hd₀
      rw [← hcdef] at hcs
      have hcf := cInv_sq_mul (x := x) (y := y) hCq hb
      have hcp := cInv_mul_profile (x := x) (y := y) hCpr hq40 hb
      rw [← hcdef] at hcf hcp
      refine (far_point_drift hM hF hFs hlow hCop hK₀ hcC (by linarith) hcs (cInv_pos _).le hcp hcf
        (by linarith) hq0 hq (profAt_pos x y hCq hb).le hCB.le hCP.le hMr hsmall (Z s ω) (DZ s ω) (fun i => BZ i s ω)
        hx hy hsc hdz hmom).trans_eq ?_
      ring)
    have hI : (farG k ∘ lev F c) ((t : ℝ), Z t ω) < 1 := by
      rw [hf t zero_le ht, hψ0]
      have h3 : Nφ t ω ≤ |Nφ t ω - 0| := by rw [sub_zero]; exact le_abs_self _
      rw [hNω] at hdiff
      have h4 := hdr.trans hgb
      have h5 : (1 / 2) * (K₀ / k / k) * (2 * (CB * Cop ^ 4 * CP / M)) * ((1 + 2 * b) * (1 + Real.log M)) ≤ 1 / 4 :=
        hsmallF
      linarith
    have hR : F (c t • Matrix.of (Z t ω)) / k < 1 / 16 := by
      by_contra hc'
      have := trans_of_ge (not_lt.1 hc')
      exact absurd hI (by change ¬ trans (F (c t • Matrix.of (Z t ω)) / k) < 1; rw [this]; exact lt_irrefl 1)
    rw [div_lt_iff₀ hk] at hR
    linarith

end QD.M6Pole
