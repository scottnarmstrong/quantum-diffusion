module

public import QD.Proofs.M8DampingClaim.MainStretchBridgeNum
public import QD.Proofs.M8DampingClaim.MainStretchCore

/-!
# Main part of (13.21): the one-stretch bound `StretchHyp` from the inputs (proof of Lemma 13.8)

`stretchHyp`: the inputs give `StretchHyp` (`MainUnion`) through `stretch_core` (`MainStretchCore`).

The constants are taken on the interval `[min a 0, max b 0]`, which contains the real part `E' = √s_fin E` of every
parameter (`QD.Lib.M8Shared.param_re_mem`; `E'` need not lie in `[a, b]`): `δ_I = energyMargin (max(a², b²))`,
`μ_max = muMax C₂₀₀ (min ε₂₀ ε₂₀') δ_I` (Lemma 7.12, Lemma 7.13), `μ₀,max = μ/2`, `q*₀ = 0` (the order condition is
(13.10), a hypothesis), `C = cutC`, `c' = cutc`, and `M₁` making `ℓ_in` large (`LargeLength`, `exists_M₀_ellIn`).
For a stretch with no time `t ∈ (s_a, s_b)` with `h̃(t) ≤ 2h_j(t)` the bad set is empty; otherwise `h̃(s_a) ≤ 2h_j(s_a)`
(`ratio_of_later`), which bounds `n' = h̃(s_a)ℓ_in^{4·10⁻⁸}` by `2h_j(s_a)ℓ_in^{4·10⁻⁸}` in (13.20).

**Names.** `radius_facts`, `stretchHyp`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8DampingClaim

open QD.Lib.M8Stretch

/-- The radius bounds of `liveAt_of_clauses` for `R = ℓ_in^{10⁻¹⁶}`. -/
lemma radius_facts {L : ℝ} (hL : 1 ≤ L) (h2 : 2 ≤ L ^ ((10 : ℝ) ^ (-16 : ℤ)))
    (hs : L ^ (-0.01 : ℝ) ≤ ((L ^ ((10 : ℝ) ^ (-16 : ℤ))) ^ 2)⁻¹ / 10) :
    M8.radius L + L ^ (-0.01 : ℝ) ≤ M3.lengthR L (1 / 10 ^ 16) ^ 2 ∧
      (M3.lengthR L (1 / 10 ^ 16) ^ 2)⁻¹ ≤ (M8.radius L)⁻¹ - L ^ (-0.01 : ℝ) := by
  have eR : M3.lengthR L (1 / 10 ^ 16) = M8.radius L := by
    rw [M3.lengthR, M8.radius]
    norm_num
  rw [eR, M8.radius]
  set r := L ^ ((10 : ℝ) ^ (-16 : ℤ)) with hr
  have hr0 : 0 < r := by linarith
  have h1 : L ^ (-0.01 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num)
  have hq : 0 < (r ^ 2)⁻¹ := by positivity
  have e : r⁻¹ = r * (r ^ 2)⁻¹ := by field_simp
  constructor
  · nlinarith
  · rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h2 hq.le]

/-- **The one-stretch bound from the inputs.** -/
theorem stretchHyp (hstab : QD.Stability.Stmt) (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hDamped : QD.ExistDampedMoment.Stmt) (haug : QD.AugmentBrownian.Stmt)
    (hrc : QD.BrownianRightCont.Stmt) (hexit : QD.ExitStopping.Stmt) (hmom : QD.M3Moment.Stmt)
    (hcut : QD.M3Cutoff.Stmt) : StretchHyp := by
  intro cstar hc0 hc1 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁' hC₁
  have ha' : -2 < min a 0 := lt_min ha (by norm_num)
  have hab' : min a 0 ≤ max b 0 := (min_le_right _ _).trans (le_max_right _ _)
  have hb' : max b 0 < 2 := max_lt hb (by norm_num)
  have hKe := energyBound_lt ha hab hb
  have hδI := energyMargin_pos hKe
  have hC200 := momC200_pos hmom hc0 hc1 ha' hab' hb'
  refine ⟨muMax (momC200 hmom hc0 hc1 ha' hab' hb')
      (min (momEps hmom hc0 hc1 ha' hab' hb') (cutEps hcut hc0 hc1 ha' hab' hb')) (energyMargin (max (a ^ 2) (b ^ 2))),
    muMax_pos hC200 (lt_min (momEps_pos hmom hc0 hc1 ha' hab' hb') (cutEps_pos hcut hc0 hc1 ha' hab' hb')) hδI,
    muMax_le _ _ _, fun μ hμ hμ' => ?_⟩
  obtain ⟨hμe, hμC⟩ := mu_facts hC200 hμ.le hμ'
  have hμ16 : μ ≤ 1 / 16 := hμ'.trans (muMax_le _ _ _)
  refine ⟨μ / 2, by positivity, by linarith, fun μ₀ _ _ b₁ b₂ _ _ Cvol hCvol qpol _ =>
    ⟨0, fun qStar _ qin cbox _ Cgrid _ δ hδ => ?_⟩⟩
  obtain ⟨B, -, hB⟩ := exists_bound_one_sub_cutoff isCubeCutoff_stdCutoff
  obtain ⟨L₀, -, hL₀⟩ := exists_largeLength
    (max (max (1024 / (4 - max (a ^ 2) (b ^ 2))) B)
      (max (4 * momC200 hmom hc0 hc1 ha' hab' hb') (cutL hcut hc0 hc1 ha' hab' hb')))
    Cvol (cutC_pos hcut hc0 hc1 ha' hab' hb') (cutC200_pos hcut hc0 hc1 ha' hab' hb') hδ
  obtain ⟨M₁, hM₁1, hM₁⟩ := exists_M₀_ellIn L₀
  refine ⟨cutC hcut hc0 hc1 ha' hab' hb', cutc hcut hc0 hc1 ha' hab' hb', M₁, (cutC_pos hcut hc0 hc1 ha' hab' hb').le,
    cutc_pos hcut hc0 hc1 ha' hab' hb', ?_⟩
  intro M hM Θ ℓ hset hcell E hE Λ _ hcube Λobs hobs hobsc c hc hdeg 𝒢 hgrid hord Ω mΩ P ℱ W hW sF hsF F hF hPF
    ℱ' What Hdot hlaw g₀ Ytilde hYm hrule sa sb hsa hsb hsab hcons j hj i v hv0 hv1
  have hM1 : 1 ≤ M := by exact_mod_cast hM₁1.trans hM
  have hLg := hL₀ _ (hM₁ M hM b₁ b₂ cbox Θ ℓ hset)
  obtain ⟨-, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  have hL1 : 1 ≤ M8.ellIn M Θ := by linarith [hLg.ge28]
  have hL0 : 0 < M8.ellIn M Θ := by linarith
  have hX := hLg.geX
  have hX1 := le_of_max_le_left hX
  have hX2 := le_of_max_le_right hX
  -- the orders
  have hΘ : 0 ≤ Θ := (Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hset.2.2.2.1
  have hord' : ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ M8.ellIn M Θ ^ Cvol := by linarith [hord.1]
  have hℓ2 : M8.ellIn M Θ ^ 2 ≤ ℓ ^ 2 := pow_le_pow_left₀ hL0.le hLℓ 2
  have hC2 : 2 ≤ Cvol := by
    have h : M8.ellIn M Θ ^ (2 : ℝ) ≤ M8.ellIn M Θ ^ Cvol := by
      rw [Real.rpow_two]
      linarith [sq_nonneg (M : ℝ), pow_nonneg (Nat.cast_nonneg (α := ℝ) (M8.sideLength ℓ)) 3]
    exact (Real.rpow_le_rpow_left_iff (by linarith [hLg.ge28])).1 h
  -- the times
  obtain ⟨sa, rfl⟩ : ∃ x : ℝ≥0, (x : ℝ) = sa :=
    ⟨sa.toNNReal, Real.coe_toNNReal _ (mem_Icc_of_correctionTime hL1 hLℓ hsa).1⟩
  obtain ⟨sb, rfl⟩ : ∃ x : ℝ≥0, (x : ℝ) = sb :=
    ⟨sb.toNNReal, Real.coe_toNNReal _ (mem_Icc_of_correctionTime hL1 hLℓ hsb).1⟩
  by_cases hex : ∃ t : ℝ, (sa : ℝ) < t ∧ t < sb ∧ heightLength (1 - t) 0 ≤ 2 * heightLength (1 - t) (M8.eta ℓ j)
  swap
  · refine (measure_mono (t := (∅ : Set Ω)) ?_).trans (by rw [measure_empty]; exact zero_le)
    rintro ω ⟨t, h1, h2, -, hr, -⟩
    exact (hex ⟨t, h1, h2, hr⟩).elim
  obtain ⟨t, ht1, ht2, htr⟩ := hex
  obtain ⟨-, hsb1, -, -, -⟩ := stretch_times hL1 hLℓ hj hsa hsb hsab hcons
  have hℓi : 0 < (ℓ ^ 2)⁻¹ := by positivity
  have hratio := ratio_of_later (eta_nonneg (by linarith) j) ht1.le (by linarith) htr
  -- the numeric data
  have hn := stretchNum_of (c := c) (μ := μ) hM1 hLg.ge28 hLℓ hord' hord.2.2.1 hCvol hcube ha hab hb hE hj hμ
    (by linarith) hsa hsb hsab hcons (le_of_max_le_left hX1) (fun v => (hB v).trans (le_of_max_le_right hX1))
    hLg.eight hLg.log_le
  have hE' := QD.Lib.M8Shared.param_re_mem hE
    (by rw [M8.finTime]; linarith [Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ ℓ) (-2 : ℝ)]) j
  obtain ⟨hRb, hRi⟩ := radius_facts hL1 hLg.two_le hLg.small
  have hsa_sb : (sa : ℝ) ≤ sb := hsab.le
  have hh1 := hn.one_le_h sa le_rfl hsa_sb
  have hh2 := hn.half_le_h sa le_rfl hsa_sb
  have hε₃ := eps3_le_one (h₀ := heightLength (1 - sa) (M8.eta ℓ j)) hμC hC200 (by linarith [le_of_max_le_left hX2])
  have hcont := hLg.cont (1 / 10 ^ 16) le_rfl _ _ (by linarith) (by linarith [hn.n'_ge, hn.d_pos])
    (mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hL0.le _))
  have hthr := (add_le_add (add_le_add hcont le_rfl) le_rfl).trans (hLg.thr Cvol (by linarith))
  exact stretch_core hstab hIto hFormula hEx hDamped haug hrc hexit hmom hcut hc0 hc1 ha' hab' hb'
    (isBox_of_cube hcube) hcube hc hdeg hn hE' hL1 hLℓ
    (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) hL0.le) (Nat.cast_nonneg _) hj
    (Complex.ext rfl (param_im E ℓ j)) hRb hRi rfl hcons hδI (half_add_energyMargin_le (sq_le_energyBound hE') hKe.le)
    (two_mul_lt_of_le_muMax hδI hμ') (hμe.trans (min_le_left _ _)) hε₃ (le_of_max_le_right hX2)
    (hμe.trans (min_le_right _ _)) (Real.rpow_le_one_of_one_le_of_nonpos hL1 (by norm_num))
    (Real.one_le_rpow hL1 (by norm_num)) (bTail_nonneg hL0.le Cvol) hδ.le hthr hlaw.2.1 hYm
    (fun ω s hs => isHermitian_Ytilde (hrule ω) hs) i hv0 hv1

end QD.M8DampingClaim
