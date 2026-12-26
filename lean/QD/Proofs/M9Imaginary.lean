module

public import QD.Statements.M9.M9Imaginary
public import QD.Statements.M5.Multiaffine
public import QD.Statements.M7.Propagation
public import QD.Lib.BulkInterval
public import QD.Lib.BranchRegularity.RightClosed
public import QD.Lib.GridDiameter
public import QD.Lib.InitialParams
public import QD.Lib.Walk
public import QD.Proofs.M9Imaginary.Core
public import QD.Proofs.M9Imaginary.Select

/-!
# Lemma 14.7 (low-rank change of the imaginary part)

The constants are those of Lemma 14.6 (on the window `[-w, w]`, `w = 3/2 + A/4`,
`A = max |a| |b|`, which contains the real parts `E_*` of the shifted energies), of Proposition 11.6 and of Corollary 12.2; the
thresholds in `M` make `Θ = C_cnt log J` large, so that every previous length `J_- ≥ Θ` is large. The argument at one length is
`QD.M9Imaginary.core`. The hypothesis `QD.Propagation.Stmt` is not used: Proposition 11.6 carries the event of Proposition
11.1.
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder Topology Matrix.Norms.L2Operator

namespace QD.M9Imaginary

/-- The real part of the shifted energy at a long level lies in the window `[-w, w]`. -/
lemma re_normalizedShift_mem {J E A : ℝ} (hJ : 0 < J) (hA : A < 2) (hA0 : 0 ≤ A) (ht : J ^ (-2 : ℝ) ≤ (2 - A) / 24)
    (hE : |E| ≤ 1 + A / 2 + (2 - A) / 8) :
    (normalizedShift J E).re ∈ Set.Icc (-(3 / 2 + A / 4)) (3 / 2 + A / 4) := by
  set t := J ^ (-2 : ℝ) with htd
  have ht0 : 0 ≤ t := Real.rpow_nonneg hJ.le _
  set z : ℂ := (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) with hz
  have hzim : 0 < z.im := by
    have : z.im = J ^ (-10 : ℝ) := by
      rw [hz, Complex.add_im, Complex.ofReal_im, Complex.I_mul_im, Complex.ofReal_re, zero_add]
    rw [this]
    exact Real.rpow_pos_of_pos hJ _
  set m := scStieltjes z with hm
  have hm1 : |m.re| ≤ 1 := (Complex.abs_re_le_norm m).trans (QD.Lib.BranchRegularity.scStieltjes_mem hzim).2.le
  have hre : (normalizedShift J E).re = (E + t * m.re) / √(1 - t) := by
    rw [normalizedShift, Complex.div_ofReal_re, scalarShift, ← hz, ← hm, ← htd, timeOf, ← htd]
    congr 1
    rw [Complex.add_re, Complex.re_ofReal_mul, hz, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re,
      Complex.ofReal_im, neg_zero, add_zero]
  have ht1 : t ≤ 1 := by linarith
  have hsq : 1 - t ≤ √(1 - t) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < √(1 - t) := Real.sqrt_pos.2 (by linarith)
  have hnum : |E + t * m.re| ≤ |E| + t := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_of_nonneg ht0]
    exact mul_le_of_le_one_right ht0 hm1
  have hw : |E| + t ≤ (3 / 2 + A / 4) * (1 - t) := by
    have h1 : t * (3 / 2 + A / 4 + 1) ≤ t * 3 := mul_le_mul_of_nonneg_left (by linarith) ht0
    linarith
  rw [Set.mem_Icc, ← abs_le, hre, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  exact hnum.trans (hw.trans (mul_le_mul_of_nonneg_left hsq (by linarith)))

/-- The cells of a grid of level `ℓ_J` have diameter at most `6J`. -/
lemma gridDiameter_le_six {Λ : Finset (Fin 3 → ℤ)} {𝒢 : Finpartition Λ} {J : ℝ} (hJ : 1 ≤ J)
    (h : IsGridOfLevel (ellOf J) Λ 𝒢) : (M3.gridDiameter 𝒢 : ℝ) ≤ 6 * J := by
  have h1 : (M3.gridDiameter 𝒢 : ℝ) ≤ 3 * (ellOf J : ℝ) := by
    exact_mod_cast QD.Lib.GridDiameter.gridDiameter_le h
  have h2 : (ellOf J : ℝ) ≤ J ^ Numbers.cellExp + 1 :=
    (Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)).le
  have h3 : J ^ Numbers.cellExp ≤ J :=
    (Real.rpow_le_rpow_of_exponent_le hJ (by norm_num [Numbers.cellExp])).trans_eq (Real.rpow_one J)
  linarith

/-- The thresholds in `M`. -/
lemma eventually_M {Ccnt μ Θbig δ M₁ M₂ : ℝ} (hC : 0 < Ccnt) (hμ : 0 < μ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ M : ℕ, N ≤ M → 1 ≤ M ∧ M₁ ≤ M ∧ M₂ ≤ M ∧ 2 * (M : ℝ) ^ (-0.40 : ℝ) ≤ μ ∧
      Θbig ≤ Ccnt * (M : ℝ) ^ Numbers.lengthExp ∧ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ δ := by
  have hcast : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hlen : 0 < Numbers.lengthExp := by norm_num [Numbers.lengthExp]
  have hpow := (tendsto_rpow_atTop hlen).comp hcast
  have h4 := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 0.40 by norm_num)).comp hcast).eventually
    (Iic_mem_nhds (half_pos hμ))
  have h5 := (hpow.const_mul_atTop hC).eventually_ge_atTop Θbig
  have h6 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hpow.const_mul_atTop two_pos)).eventually (Iic_mem_nhds hδ)
  refine eventually_atTop.1 ?_
  filter_upwards [eventually_ge_atTop 1, hcast.eventually_ge_atTop M₁, hcast.eventually_ge_atTop M₂, h4, h5, h6]
    with M g1 g2 g3 g4 g5 g6
  simp only [Function.comp_apply] at g4 g5 g6
  refine ⟨g1, g2, g3, by linarith, g5, le_of_eq_of_le ?_ g6⟩
  rw [← Real.exp_mul]
  ring_nf

/-- **Lemma 14.7**. -/
theorem proof : QD.Twoheights.Stmt → QD.M9Selection.Stmt → QD.Longprofile.Stmt → QD.Multiaffine.Stmt →
    QD.Propagation.Stmt → QD.M5FreshClaim.Stmt → QD.M9SelectionremarkClaim.Stmt → QD.ExteriorPowerFormula.Stmt →
    QD.M9Imaginary.Stmt := by
  intro hTH hV2 hLP hMA _ hF hR hE a b ha hab hb cstar hc0 hc1
  obtain ⟨C, hC, -, hmom, -⟩ := hMA
  set A : ℝ := max |a| |b| with hAd
  have hA0 : 0 ≤ A := (abs_nonneg a).trans (le_max_left _ _)
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  set w : ℝ := 3 / 2 + A / 4 with hwd
  have hw1 : -2 < -w := by linarith
  have hw2 : -w ≤ w := by linarith
  have hw3 : w < 2 := by linarith
  obtain ⟨Cpr₀, Cbulk₀, h1⟩ := selection hV2 (-w) w hw1 hw2 hw3 cstar hc0 hc1
  refine ⟨max Cpr₀ 1, max Cbulk₀ 0, fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans hCpr
  have hCb0 : 0 ≤ Cbulk := (le_max_right _ _).trans hCbulk
  obtain ⟨ν₀max, γ₂max, hν, hγ, Cemp₀, qStar₀, m₀, h2⟩ :=
    h1 Cpr Cbulk ((le_max_left _ _).trans hCpr) ((le_max_left _ _).trans hCbulk)
  choose qL hqL using fun (Cemp : ℝ) (h : 0 < Cemp) => lp_blocks hLP hc0 hc1 hw1 hw2 hw3 hCpr1 h
  choose qT hqT using fun (Cemp : ℝ) (h : 0 < Cemp) => th_blocks hTH hc0 hc1 hw1 hw2 hw3 hCpr1 h
  refine ⟨ν₀max, γ₂max, hν, hγ, fun ν b₀ b₃ => max (Cemp₀ ν b₀ b₃) 1, fun Cemp =>
    if h : 0 < Cemp then max (qStar₀ Cemp) (max (qL Cemp h) (max (qT Cemp h) (10 ^ 14 + 1))) else 0, m₀,
    fun p hp i1 i2 i3 i4 hpν hpγ Cemp hCemp hq1 hq2 hq3 Ccnt hCcnt => ?_⟩
  have hCemp0 : 0 < Cemp := zero_lt_one.trans_le ((le_max_right _ _).trans hCemp)
  beta_reduce at hq1
  rw [dite_eq_left hCemp0, max_le_iff, max_le_iff, max_le_iff] at hq1
  obtain ⟨hqV, hqLp, hqTp, hq14⟩ := hq1
  obtain ⟨μV, hμV, u₀, J₀V, hsel⟩ :=
    h2 p hp i1 i2 i3 i4 hpν hpγ Cemp ((le_max_left _ _).trans hCemp) hqV hq2 hq3
  obtain ⟨hν0, hν16, hpb, hpb3, hpq, hpb0, hpb4, -, -, -, -, -, hpB, -⟩ := hp
  obtain ⟨kq, hkq⟩ := i1
  obtain ⟨k₀, hk₀⟩ := i3
  have hq8 : (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * kq := by
    rw [hkq] at hq14
    have h3 : (10 : ℝ) ^ 14 < kq := by linarith
    rw [zpow_neg, lt_inv_mul_iff₀ (by positivity)]
    exact lt_of_eq_of_lt (by norm_num) h3
  have hqk : (10 : ℝ) ^ (13 : ℕ) * ((kq : ℝ) + 1) < k₀ := by
    rw [← hk₀, ← hkq]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hpq
    linarith [le_max_left p.qStar p.m]
  have hqLn : qL Cemp hCemp0 ≤ kq := by exact_mod_cast hqLp.trans_eq hkq
  have hqTn : qT Cemp hCemp0 ≤ kq := by exact_mod_cast hqTp.trans_eq hkq
  obtain ⟨μL, hμL, hL⟩ := hqL Cemp hCemp0 kq hqLn hq8 k₀ hqk
  obtain ⟨μT, hμT, hT⟩ := hqT Cemp hCemp0 kq hqTn hq8 k₀ hqk
  have hν16' : p.ν₀ ≤ 10 ^ (-16 : ℝ) := by
    rw [show (-16 : ℝ) = ((-16 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]
    exact hν16
  obtain ⟨M₀L, J₀L, hL'⟩ := hL p.ν₀ hν0 hν16'
  obtain ⟨M₀T, J₀T, hT'⟩ := hT p.ν₀ hν0 hν16'
  have hνhalf : p.ν₀ ≤ 1 / 2 := hν16.trans (by norm_num)
  have hBs : 1 ≤ p.Bs := by
    have h3 : (0 : ℝ) ≤ p.q₀ := hk₀ ▸ Nat.cast_nonneg _
    unfold M9.Params.Bs M9.Params.B₀
    linarith
  have hb0 : (10 : ℝ) ^ 21 ≤ p.b₀ := by
    have h3 : (10 : ℝ) ^ 19 ≤ 10 ^ 3 / p.ν₀ := by
      rw [le_div_iff₀ hν0]
      refine (mul_le_mul_of_nonneg_left hν16 (by positivity)).trans_eq ?_
      norm_num
    have h4 : (10 : ℝ) ^ 21 = 100 * 10 ^ 19 := by norm_num
    linarith
  have hB2 : 2 ≤ p.B := by
    have h3 : 1000 * p.b₃ ≤ p.B := (le_max_left _ _).trans ((le_max_right _ _).trans hpB.le)
    have h4 : (1 : ℝ) ≤ 26000 * 10 ^ 16 := by norm_num
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ, ∀ x, X ≤ x → 2 ≤ x ^ (0.2 * p.ν₀) ∧ 4 ≤ x ^ (0.00002 : ℝ) ∧ 125 ≤ x ^ (0.5 : ℝ) := by
    refine eventually_atTop.1 ?_
    exact ((tendsto_rpow_atTop (by linarith : 0 < 0.2 * p.ν₀)).eventually_ge_atTop 2).and
      (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.00002)).eventually_ge_atTop 4).and
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.5)).eventually_ge_atTop 125))
  set Θbig : ℝ := max 48 (max (C + 1) (max J₀V (max J₀L (max J₀T (max u₀ X))))) with hΘbig
  set μ : ℝ := min μV (min μL μT) with hμd
  have hμ0 : 0 < μ := lt_min hμV (lt_min hμL hμT)
  set δ : ℝ := min (1 / 2) (min ((2 - A) / 24) ((2 - A) / (16 * (Cbulk + 1)))) with hδd
  have hδ0 : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
  obtain ⟨N, hN⟩ := eventually_M (Θbig := Θbig) (M₁ := M₀L) (M₂ := M₀T) hCcnt hμ0 hδ0
  refine ⟨800000, N, fun M hM c hc hd Ω mΩ P ℱ W hW j _ => ?_⟩
  intro J Θ E hEJ Es Jm hJmΘ hΘJm hs Λ n hΛ hn20 _ hMν _ hsetup η₁ η₂ hη2 hη21 hη1 𝒢 h𝒢 S s τ μs St hprob Q _ _ hQ
    H₁ PQ
  obtain ⟨hM1, hML, hMT, hMμ, hMΘ, hMr⟩ := hN M hM
  -- the level `J` and `Θ`
  have hJ0 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ≤ J :=
    QD.Lib.BulkInterval.lengthJ_zero_le (by linarith : 1 ≤ p.B) j
  have hJpos : 0 < J := (Real.exp_pos _).trans_le hJ0
  have hΘ : Θbig ≤ Θ := by
    refine hMΘ.trans (mul_le_mul_of_nonneg_left ?_ hCcnt.le)
    exact (Real.le_log_iff_exp_le hJpos).2 hJ0
  simp only [hΘbig, max_le_iff] at hΘ
  obtain ⟨hΘ48, hΘC, hΘV, hΘL, hΘT, hΘu, hΘX⟩ := hΘ
  have hJm48 : 48 ≤ Jm := hΘ48.trans hΘJm
  have hJm1 : 1 ≤ Jm := by linarith
  obtain ⟨hX1, hX2, hX3⟩ := hX Jm (hΘX.trans hΘJm)
  obtain ⟨hΘx, hQx⟩ := theta_facts hJm1 (by linarith : 1 ≤ Θ) hb0 hJmΘ hX2 hX3
  -- the shifted energy
  have hJr : J ^ (-2 : ℝ) ≤ δ :=
    (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hJ0 (by norm_num)).trans hMr
  have hEs : Es ∈ Set.Icc (-w) w := by
    refine re_normalizedShift_mem hJpos hA2 hA0 (hJr.trans ((min_le_right _ _).trans (min_le_left _ _))) ?_
    have h3 := QD.Lib.BulkInterval.abs_le_of_mem_intervalJ (A := A) hab (fun x hx => abs_le_max_abs_abs hx.1 hx.2) hEJ
    have h4 := QD.Lib.BulkInterval.bulkEnlargement_le (M := M) hB2 hCb0 j (hMr.trans (min_le_left _ _))
    have h5 : Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) ≤ (2 - A) / (16 * (Cbulk + 1)) :=
      hMr.trans ((min_le_right _ _).trans (min_le_right _ _))
    have h6 : Cbulk * (2 * Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ)) ≤ (2 - A) / 8 := by
      have h7 := (le_div_iff₀ (show (0 : ℝ) < 16 * (Cbulk + 1) by linarith)).1 h5
      have h8 : 0 ≤ Real.exp ((M : ℝ) ^ Numbers.lengthExp) ^ (-2 : ℝ) := Real.rpow_nonneg (Real.exp_pos _).le _
      linarith
    linarith
  -- the two parameters
  have hn1 : (1 : ℝ) ≤ n := (Real.one_le_rpow hJm1 (by norm_num)).trans hsetup.2.2.2.1
  have hb4 : 3 ≤ p.b₄ := by linarith
  have hhsJ : Jm ≤ hs :=
    (Real.rpow_one Jm).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hJm1 (by linarith))
  have hhs1 : 1 ≤ hs := hJm1.trans hhsJ
  have hη20 : 0 < η₂ := (Real.rpow_pos_of_pos (by linarith) _).trans_le hη2
  have hη10 : 0 < η₁ := hη20.trans_le hη21
  have hη1J : η₁ ≤ Jm ^ (-10 : ℝ) := hη1.trans (Real.rpow_le_rpow_of_nonpos (by linarith) hhsJ (by norm_num))
  have hp1 : M6.IsInitialParams Jm n [(⟨Es, η₁⟩ : ℂ)] :=
    QD.Lib.InitialParams.isInitialParams_singleton hJm1 hη10.le (hη2.trans hη21) hη1J
  have hp2 : M6.IsInitialParams Jm n [(⟨Es, η₂⟩ : ℂ)] :=
    QD.Lib.InitialParams.isInitialParams_singleton hJm1 hη20.le hη2 (hη21.trans hη1J)
  have hh1 : 2 * Jm ^ 2 ≤ hs := by
    have h3 : Jm ^ (3 : ℕ) ≤ hs := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hJm1 (by exact_mod_cast hb4)
    refine le_trans ?_ h3
    rw [pow_succ' Jm 2]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hh2 : hs ≤ n := (Real.self_le_rpow_of_one_le hhs1 (by norm_num)).trans hn20
  have hgrid := gridDiameter_le_six hJm1 h𝒢
  have hμs : 0 < 2 * (M : ℝ) ^ (-0.40 : ℝ) := mul_pos two_pos (Real.rpow_pos_of_pos (by exact_mod_cast hM1) _)
  -- the correction
  obtain ⟨Vsel, hVsel, hbad⟩ := hsel Jm (hΘV.trans hΘJm) Θ hΘu hΘJm n M hsetup (by linarith) hX1 hM1 hMν
    (hMμ.trans (min_le_left _ _)) c hc hd Ω mΩ P ℱ W hW Λ hΛ 𝒢 h𝒢 ⟨Es, η₁⟩ ⟨Es, η₂⟩ hp1 hp2 hEs hEs hprob
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  refine core hE hF hR hC.le hmom S (QD.Lib.Walk.half_le_walkMatrix_diag hc' hd) hW hJm48 (hΘC.trans hΘJm) hν0
    hνhalf hBs hpb4 (by linarith) hΘx hQx hM1 hMν hη10 hη20
    (fun z H' => M6.InitialEstimateUpper S Cpr p.ν₀ Cemp p.q₀ Jm (2 * (M : ℝ) ^ (-0.40 : ℝ)) 𝒢 [z] H')
    hVsel hbad (fun z hz sJ hsJ H' hH' hr => ?_) (fun sJ hsJ H' hH' hr => ?_) Q hQ
  · have h3 : M6.IsInitialParams Jm n [z] ∧ 0 < z.im ∧ z.re ∈ Set.Icc (-w) w := by
      rcases hz with rfl | rfl
      exacts [⟨hp1, hη10, hEs⟩, ⟨hp2, hη20, hEs⟩]
    rw [hk₀]
    exact hL' M hML Jm (hΘL.trans hΘJm) n hsetup Λ hΛ c hc hd 𝒢 hgrid z h3.1 h3.2.1 h3.2.2 _ hμs
      (hMμ.trans ((min_le_right _ _).trans (min_le_left _ _))) Ω mΩ P ℱ W hW sJ hsJ H' hH' hr
  · rw [hk₀]
    exact hT' M hMT Jm (hΘT.trans hΘJm) n hsetup Λ hΛ c hc hd hs hh1 hh2 Es η₁ η₂ hEs (hη2.trans hη21) hη1 hη2
      (hη21.trans hη1) hp1 hp2 𝒢 hgrid _ hμs (hMμ.trans ((min_le_right _ _).trans (min_le_right _ _))) Ω mΩ P ℱ W hW
      sJ hsJ H' hH' hr

end QD.M9Imaginary
