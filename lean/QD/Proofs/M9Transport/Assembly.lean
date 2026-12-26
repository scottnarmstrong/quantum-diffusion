module

public import QD.Proofs.M9Transport.StepProb
public import QD.Proofs.M9Transport.BoxDevice
public import QD.Proofs.M9Transport.ChainFacts
public import QD.Proofs.M9Transport.ArithTrace
public import QD.Proofs.M9Transport.Core
public import QD.Proofs.M9Transport.Geometry
public import QD.Proofs.M9Transport.CompareStep
public import QD.Proofs.M9Transport.CompareEvent
public import QD.Proofs.M9Transport.LevelQuarter
public import QD.Proofs.M9Transport.FirstStep
public import QD.Proofs.M9Transport.GoodMeas
public import QD.Statements.M9.M9Transport
public import QD.Statements.M9.M9Imaginary
public import QD.Statements.M9.M9Start
public import QD.Statements.M9.M9NormalizedClaim
public import QD.Lib.CubeBox
public import QD.Lib.GridSingleton

/-!
# Lemma 14.8: the assembly

The constants: `C_pr, C_bulk, ν₀, γ₂, C_emp, q_*, m` from Lemma 14.7, Lemma 14.4, (14.5) and the first step
(maxima and minima); `c, C` of Proposition 13.2 give `c_tr = c`, `C_tr = C_diag = C`; `C_p = 3 + 4/log B`. For `M` large and
every
`j ≥ 1`: the chain of `Levels.lean` from `x = b₀ log T` (`level_facts`), the box start `box_device` with the grid of
Lemma 14.4 (first case) or the singleton grid (second case), every step `chain_step`, and `core_bound`;
`prob_not_good_scaled` passes from `s_J^{-1/2}H_{s_J}` to `H₁`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.M9Transport

/-- The grid diameter is at most any bound on the diameters of the cells. -/
lemma gridDiameter_le_of_cells {Λ : Finset (Fin 3 → ℤ)} (𝒢 : Finpartition Λ) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ D) : (M3.gridDiameter 𝒢 : ℝ) ≤ D := by
  have : M3.gridDiameter 𝒢 ≤ ⌊D⌋₊ := by
    unfold M3.gridDiameter
    refine Finset.sup_le fun Q hQ => Finset.sup_le fun x hx => Finset.sup_le fun y hy => ?_
    exact Nat.le_floor (h Q hQ x hx y hy)
  exact (Nat.cast_le.2 this).trans (Nat.floor_le hD)

/-- A failure probability at most `1/10` leaves probability at least `9/10`. -/
lemma nine_tenths {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {A : Ω → Prop}
    (h : P {ω | ¬ A ω} ≤ ENNReal.ofReal (1 / 10)) : (9 / 10 : ℝ≥0∞) ≤ P {ω | A ω} := by
  have e : ENNReal.ofReal (1 / 10) = 1 / 10 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
  rw [e] at h
  have h1 : (1 : ℝ≥0∞) ≤ P {ω | A ω} + 1 / 10 := by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ ≤ P ({ω | A ω} ∪ {ω | ¬ A ω}) := measure_mono (fun ω _ => by by_cases hA : A ω <;> simp [hA])
      _ ≤ P {ω | A ω} + P {ω | ¬ A ω} := measure_union_le _ _
      _ ≤ P {ω | A ω} + 1 / 10 := add_le_add le_rfl h
  by_contra hlt
  push Not at hlt
  have h2 : P {ω | A ω} + 1 / 10 < 9 / 10 + 1 / 10 := ENNReal.add_lt_add_right (by simp) hlt
  have h3 : (9 / 10 + 1 / 10 : ℝ≥0∞) = 1 := by
    rw [ENNReal.div_add_div_same, show (9 : ℝ≥0∞) + 1 = 10 by norm_num, ENNReal.div_self (by norm_num) (by simp)]
  rw [h3] at h2
  exact absurd h1 (not_le.2 h2)

lemma one_le_ellIn {M : ℕ} {Θ : ℝ} (hM : 1 ≤ M) (hΘ : 1 ≤ Θ) : 1 ≤ M8.ellIn M Θ := by
  unfold M8.ellIn
  split_ifs
  · exact Real.one_le_rpow hΘ (by positivity)
  · exact Real.one_le_rpow (by exact_mod_cast hM) (by positivity)

lemma lengthJ_eq_exp' (M : ℕ) (B : ℝ) (j : ℕ) : lengthJ M B j = Real.exp ((M : ℝ) ^ (0.9 : ℝ) * B ^ j) := by
  have e : Numbers.lengthExp = (0.9 : ℝ) := rfl
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, e]

/-- **The assembly of Lemma 14.8.** -/
theorem assembly (hGrid : QD.M1Grid.Stmt) (hClip : QD.M5Clipping.Stmt) (hImag : QD.M9Imaginary.Stmt)
    (hStart : QD.M9Start.Stmt) (hBox : QD.Box.Stmt) (hEvery : QD.Everylength.Stmt) (hInit : QD.Initial.Stmt)
    (hLP : QD.Longprofile.Stmt) (hNets : QD.M7aBlockNetsClaim.Stmt) (hExpC : QD.M7aExpConjClaim.Stmt)
    (hNorm : QD.M9NormalizedClaim.Stmt) : QD.M9Transport.Stmt := by
  intro a b ha hab hb cstar hc0 hc1
  obtain ⟨CprI, CbulkI, hI⟩ := hImag a b ha hab hb cstar hc0 hc1
  obtain ⟨CprS, CbulkS, hS⟩ := hStart a b ha hab hb cstar hc0 hc1
  obtain ⟨CbulkN, c₁, C₁, hc₁, hN⟩ := hNorm a b ha hab hb
  obtain ⟨b', hb'1, hb'2, hb'3, hbulk⟩ := bulk_interval ha hab hb
  obtain ⟨CprF, hF⟩ := first_step hEvery hInit hLP hGrid hNets (-b') b' hb'1 hb'2 hb'3 cstar hc0 hc1
  obtain ⟨cE, CE, cE', hcE, hCE, hcE', hcmpE⟩ := compare_event hNets hExpC
  refine ⟨max (max CprI CprS) (max CprF 1), max (max CbulkI CbulkS) (max CbulkN 0),
    fun Cpr Cbulk hCpr hCbulk => ?_⟩
  have hCprI : CprI ≤ Cpr := (le_max_left _ _).trans ((le_max_left _ _).trans hCpr)
  have hCprS : CprS ≤ Cpr := (le_max_right _ _).trans ((le_max_left _ _).trans hCpr)
  have hCprF : CprF ≤ Cpr := (le_max_left _ _).trans ((le_max_right _ _).trans hCpr)
  have hCpr1 : 1 ≤ Cpr := (le_max_right _ _).trans ((le_max_right _ _).trans hCpr)
  have hCbI : CbulkI ≤ Cbulk := (le_max_left _ _).trans ((le_max_left _ _).trans hCbulk)
  have hCbS : CbulkS ≤ Cbulk := (le_max_right _ _).trans ((le_max_left _ _).trans hCbulk)
  have hCbN : CbulkN ≤ Cbulk := (le_max_left _ _).trans ((le_max_right _ _).trans hCbulk)
  have hCb0 : 0 ≤ Cbulk := (le_max_right _ _).trans ((le_max_right _ _).trans hCbulk)
  obtain ⟨νI, γI, hνI, hγI, CempI, qI, mI, hI⟩ := hI Cpr Cbulk hCprI hCbI
  obtain ⟨νS, γS, hνS, hγS, CempS, qS, mS, hS⟩ := hS Cpr Cbulk hCprS hCbS
  obtain ⟨CempF, q₀F, hF⟩ := hF Cpr hCprF
  obtain ⟨μ₀, hμ₀, hBD⟩ := box_device hBox hc0 hc1 hb'1 hb'2 hb'3 hCpr1
  refine ⟨min νI νS, min γI γS, lt_min hνI hνS, lt_min hγI hγS,
    fun ν bb b₃ => max (max (CempI ν bb b₃) (CempS ν bb b₃)) (CempF ν bb),
    fun C => max (max (qI C) (qS C)) (q₀F C), fun q => max (mI q) (mS q), ?_⟩
  intro p hp hqS hmK hq₀K hqMK hν hγ Cemp hCemp hqStar hqm hm₀
  obtain ⟨kS, hkS⟩ := hqS
  have hsf := size_facts hp (by rw [hkS]; positivity)
  have hI := hI p hp ⟨kS, hkS⟩ hmK hq₀K hqMK (hν.trans (min_le_left _ _)) (hγ.trans (min_le_left _ _)) Cemp
    ((le_max_left _ _).trans ((le_max_left _ _).trans hCemp)) ((le_max_left _ _).trans ((le_max_left _ _).trans hqStar))
    hqm ((le_max_left _ _).trans hm₀)
  have hS := hS p hp ⟨kS, hkS⟩ hmK hq₀K hqMK (hν.trans (min_le_right _ _)) (hγ.trans (min_le_right _ _)) Cemp
    ((le_max_right _ _).trans ((le_max_left _ _).trans hCemp))
    ((le_max_right _ _).trans ((le_max_left _ _).trans hqStar)) hqm ((le_max_right _ _).trans hm₀)
  obtain ⟨kq, hkq⟩ := hq₀K
  have hq0F : q₀F Cemp ≤ (kq : ℝ) := by
    have h1 : 10 ^ 13 * (1 + max p.qStar p.m) < p.q₀ := hp.2.2.2.2.1
    have h2 : q₀F Cemp ≤ p.qStar := (le_max_right _ _).trans hqStar
    have h3 : p.qStar ≤ max p.qStar p.m := le_max_left _ _
    have h4 : (0 : ℝ) ≤ p.qStar := by rw [hkS]; positivity
    rw [← hkq]; nlinarith
  obtain ⟨MF, hMF⟩ := hF p.ν₀ hsf.ν₀_pos hsf.ν₀_le p.b hp.2.2.1 Cemp ((le_max_right _ _).trans hCemp) kq hq0F
  obtain ⟨qin₀, hqin⟩ := hBD p.b₁ p.b₂ hsf.b₁_ge hsf.b₁_le
  obtain ⟨cB, CB, hcB, hCB, hBD⟩ := hqin (max qin₀ 1) (le_max_left _ _)
  obtain ⟨t₀, hlv⟩ := level_sizes hsf
  obtain ⟨m₀', hfs⟩ := first_sizes hsf
  have hB1 : 1 < p.B := by linarith [hsf.B_ge]
  refine ⟨cB, CB, CB, 3 + 4 / Real.log p.B, hcB, fun CG => ?_⟩
  obtain ⟨D₀S, hS⟩ := hS CG
  refine ⟨max D₀S 1, fun D₀ hD₀ Ca Ce Ccnt cbox hCcnt hcbox ε hε => ?_⟩
  obtain ⟨Crk, MI, hMI⟩ := hI Ccnt hCcnt
  obtain ⟨C₁S, MS, hMS⟩ := hS D₀ ((le_max_left _ _).trans hD₀) Ca Ce Ccnt cbox hCcnt hcbox μ₀ hμ₀ (max qin₀ 1)
    (le_max_right _ _)
  obtain ⟨MB, hMB⟩ := hBD cbox Ccnt p.B hcbox hCcnt hB1 (max C₁S 1) (lt_of_lt_of_le one_pos (le_max_right _ _))
  obtain ⟨Θ₀, -, hcmp⟩ := compare_step hcE hCE hcE' hCcnt hcmpE
  obtain ⟨MN, hMN⟩ := hN Cbulk hCbN p.B hB1
  obtain ⟨Mε, hMε⟩ := ε_arith hCcnt hB1 hε
  obtain ⟨Mtr, hMtr⟩ := trace_arith (Crk := Crk) hCcnt hB1 hcB hcbox
  obtain ⟨Mbk, hMbk⟩ := hbulk Cbulk hCb0 p.B hsf.B_ge
  obtain ⟨MLF, hLF⟩ := level_facts hsf hCcnt hcbox (max Θ₀ Ccnt⁻¹) t₀ m₀' c₁ C₁ CG hc₁
  refine ⟨max (max (max MI MS) (max MB MF)) (max (max MN Mε) (max Mtr (max Mbk MLF))), fun M hM => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨⟨⟨hMI', hMS'⟩, hMB', hMF'⟩, ⟨hMN', hMε'⟩, hMtr', hMbk', hMLF'⟩ := hM
  obtain ⟨hM2, hm₀M, hMm, hlog95, hform, hsame, hLF⟩ := hLF M hMLF'
  intro c hc hdeg Ω mΩ P ℱ W hW j hj hIH
  have : IsProbabilityMeasure P := hW.1
  have hΘeq : countTheta Ccnt (lengthJ M p.B j) = thetaOf Ccnt p.B M j := countTheta_eq Ccnt M p.B j
  have LF := hLF j hj
  dsimp only
  rw [hΘeq]
  intro Λ n hΛ hn80 hn100 E hE x₀ σ hx₀ hσ hQsub
  obtain ⟨a₀, rfl⟩ := hΛ
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hm1 : (1 : ℝ) ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
  have hm0 : (0 : ℝ) ≤ (M : ℝ) ^ (0.9 : ℝ) := by positivity
  have hBj : (1 : ℝ) ≤ p.B ^ j := one_le_pow₀ hB1.le
  have hb5 : (0 : ℝ) ≤ p.b₅ := by linarith [hsf.b₅_ge]
  have hJ := lengthJ_eq_exp' M p.B j
  have hn80' : Real.exp (80 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) ≤ n := by
    rw [hJ, exp_rpow] at hn80
    exact (le_of_eq (congrArg Real.exp (by ring))).trans hn80
  have hn100' : (n : ℝ) ≤ 3 * Real.exp (100 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) := by
    rw [hJ, exp_rpow] at hn100
    exact hn100.trans (le_of_eq (congrArg (fun t => 3 * Real.exp t) (by ring)))
  obtain ⟨-, hzlo, hzhi, hzI, -⟩ := hMN M hMN' j hj E hE
  have hJ2 : lengthJ M p.B j ^ (-2 : ℝ) = Real.exp (-2 * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j)) := by
    rw [hJ, exp_rpow]; exact congrArg Real.exp (by ring)
  rw [hJ2] at hzlo hzhi
  have hEs' := hMbk M hMbk' 0 _ (hzI 0 hj)
  have himag : ImagProp p Cpr Cemp Crk (thetaOf Ccnt p.B M j) (normalizedShift (lengthJ M p.B j) E).re M c P W := by
    have h := hMI M hMI' c hc hdeg Ω mΩ P ℱ W hW j hj E hE
    dsimp only at h
    rw [hΘeq] at h
    exact h
  have hcmp' : CmpProp Ccnt (thetaOf Ccnt p.B M j) M c P W := by
    intro ns nb Λs Λb h hs hb hns hnb z hz ht Q d hQs hd hface
    exact hcmp _ ((le_max_left _ _).trans LF.hΘ₀) h hs hb hns hnb c (fun x i => hc0.le.trans (hc x i)) hdeg M
      (by omega) Ω mΩ P ℱ W hW z hz ht Q d hQs hd hface
  have hlev : ∀ i < j, ∀ (Λb : Finset (Fin 3 → ℤ)) (nb : ℕ), IsCubeOfSide Λb nb → lengthJ M p.B i ^ (90 : ℝ) ≤ nb →
      (nb : ℝ) ≤ lengthJ M p.B i ^ (p.B ^ 3) → ∀ η₁ η₂ : ℝ, (nb : ℝ) ^ (-2 : ℝ) ≤ η₁ →
      η₁ ≤ lengthJ M p.B i ^ (-10 : ℝ) → (nb : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ lengthJ M p.B i ^ (-10 : ℝ) →
      ∀ 𝒢 : Finpartition Λb, IsGridOfLevel (ellOf (lengthJ M p.B i)) Λb 𝒢 →
        JointQuarter p Cpr Cemp (normalizedShift (lengthJ M p.B j) E).re M c P W (lengthJ M p.B i) Λb 𝒢 η₁ η₂ := by
    intro i hi Λb nb hcb h90 hB3 η₁ η₂ h1 h1' h2 h2' 𝒢 h𝒢
    have hJi : (2 : ℝ) ≤ lengthJ M p.B i := by
      rw [lengthJ_eq_exp']
      have h1 := Real.add_one_le_exp ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ i)
      have h2 : 1 ≤ (M : ℝ) ^ (0.9 : ℝ) * p.B ^ i := one_le_mul_of_one_le_of_one_le hm1 (one_le_pow₀ hB1.le)
      linarith
    have hnb4 : (4 : ℝ) ≤ nb := by
      have h3 : (2 : ℝ) ^ (2 : ℝ) ≤ lengthJ M p.B i ^ (90 : ℝ) :=
        (Real.rpow_le_rpow (by norm_num) hJi (by norm_num)).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
      have e : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
      linarith
    have hD : (nb : ℝ) ^ (-D₀) ≤ 1 / 4 := by
      have hD1 : 1 ≤ D₀ := (le_max_right _ _).trans hD₀
      calc (nb : ℝ) ^ (-D₀) ≤ (nb : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = (nb : ℝ)⁻¹ := Real.rpow_neg_one _
        _ ≤ 1 / 4 := by rw [one_div]; exact inv_anti₀ (by norm_num) hnb4
    exact level_quarter hIH hi hcb h90 hB3 (hzI i hi) h𝒢 h1 h1' h2 h2' (by linarith) hsf.ν₀_pos.le (by linarith)
      hsf.q₀_pos.le hform hsame hD
  have hfst : ∀ Jm : ℝ, (M : ℝ) ^ p.b ≤ Jm → ∀ (Λb : Finset (Fin 3 → ℤ)) (nb : ℕ), IsCubeOfSide Λb nb →
      Jm ^ (90 : ℝ) ≤ nb → Real.log ((nb : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) → ∀ η₁ η₂ : ℝ, (nb : ℝ) ^ (-2 : ℝ) ≤ η₁ →
      η₁ ≤ Jm ^ (-10 : ℝ) → (nb : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ Jm ^ (-10 : ℝ) →
      ∀ 𝒢 : Finpartition Λb, IsGridOfLevel (ellOf Jm) Λb 𝒢 →
        JointQuarter p Cpr Cemp (normalizedShift (lengthJ M p.B j) E).re M c P W Jm Λb 𝒢 η₁ η₂ := by
    intro Jm hJm Λb nb hcb h90 hlog η₁ η₂ h1 h1' h2 h2' 𝒢 h𝒢
    unfold JointQuarter
    rw [hkq]
    exact hMF M hMF' c hc hdeg Ω mΩ P ℱ W hW Jm hJm Λb nb hcb h90 hlog _ hEs' η₁ η₂ h1 h1' h2 h2' 𝒢 h𝒢
  obtain ⟨K, lam, hch⟩ := exists_chain hj hB1.le (by positivity : (0 : ℝ) < (M : ℝ) ^ (0.9 : ℝ)) LF.hx0 LF.hxtop
  obtain ⟨u, hu, hQu⟩ := exists_box_of_orientedBox hσ LF.hnobs1 hQsub
  have hηs := (LF.hηlo n hn80').trans hzlo
  have hηs' := hzhi.trans LF.hηhi
  have hηs0 : 0 < (normalizedShift (lengthJ M p.B j) E).im := lt_of_lt_of_le (mul_pos hc₁ (Real.exp_pos _)) hzlo
  have hK1 : 0 < K := hch.1
  have hΘ1 : 1 ≤ thetaOf Ccnt p.B M j := by linarith [LF.hΘ4]
  have hΘm : Ccnt * (M : ℝ) ^ (0.9 : ℝ) ≤ thetaOf Ccnt p.B M j := by
    unfold thetaOf
    calc Ccnt * (M : ℝ) ^ (0.9 : ℝ) = Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * 1) := by ring
      _ ≤ Ccnt * ((M : ℝ) ^ (0.9 : ℝ) * p.B ^ j) := by gcongr
  have hKsteps : (K : ℝ) ≤ 1 + 2 * Real.log (thetaOf Ccnt p.B M j) / Real.log p.B := by
    have h := steps_le hCcnt hB1 (by omega : 1 ≤ M) j K hch.2.1 (by rw [hΘeq]; exact (le_max_right _ _).trans LF.hΘ₀)
    rw [hΘeq] at h; exact h
  set Θ := thetaOf Ccnt p.B M j with hΘdef
  set nobs := M8.nObs M Θ cbox with hnobsdef
  set Es := (normalizedShift (lengthJ M p.B j) E).re with hEsdef
  set ηs := (normalizedShift (lengthJ M p.B j) E).im with hηsdef
  have hQbox : IsBox (M8.orientedBox x₀ σ 0 nobs) := by
    rw [orientedBox_eq_cube hσ]; exact QD.Lib.CubeBox.isBox_of_isCubeOfSide ⟨_, rfl⟩ LF.hnobs1
  have hQd : ∀ x ∈ M8.orientedBox x₀ σ 0 nobs, ∀ y ∈ M8.orientedBox x₀ σ 0 nobs,
      (supDist x y : ℝ) ≤ 2 * Θ ^ (1.05 : ℝ) := by
    intro x hx y hy
    rw [orientedBox_eq_cube hσ] at hx hy
    exact (Nat.cast_le.2 (supDist_le_of_mem_cube hx hy)).trans LF.hnobs2
  have hmono : ∀ k < K, nestCube a₀ u n nobs (chainSide p.b₅ K lam n k) ⊆
      nestCube a₀ u n nobs (chainSide p.b₅ K lam n (k + 1)) := fun k hk =>
    nestCube_mono a₀ u (chainSide_mono hch hm0 hB1.le LF.hside hn80' hb5 hk)
  have hsub : ∀ k, nestCube a₀ u n nobs (chainSide p.b₅ K lam n k) ⊆ cube a₀ n := fun k =>
    nestCube_subset_cube a₀ u (chainSide_le hch hm0 hB1.le LF.hside hn80' hb5 k)
  have hKc : nestCube a₀ u n nobs (chainSide p.b₅ K lam n K) = cube a₀ n := by
    have : chainSide p.b₅ K lam n K = n := by simp [chainSide]
    rw [this, nestCube_self]
  have hQ0 : M8.orientedBox x₀ σ 0 nobs ⊆ nestCube a₀ u n nobs (chainSide p.b₅ K lam n 0) := fun y hy =>
    mem_nestCube (nobs_le_chainSide hch hb5 LF.hnobs hK1) hu (hQu y hy)
  -- the box start
  set ℓ₀ := Real.exp (p.b₅ * lam 0) with hℓ₀
  have hℓ₁ : topOf Ccnt p.B M j ^ p.b₁ ≤ ℓ₀ :=
    LF.hℓ₁.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hch.2.2.1 0 hK1) hb5))
  have hℓ₂ : ℓ₀ ≤ topOf Ccnt p.B M j ^ p.b₂ :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hch.2.2.2.1 hb5)).trans LF.hℓ₂
  have hside0 : M8.sideLength ℓ₀ = chainSide p.b₅ K lam n 0 := by
    simp only [M8.sideLength, chainSide, hK1, ite_true]
    rw [hℓ₀, exp_rpow]; congr 2; ring
  have hcube0 : IsCubeOfSide (nestCube a₀ u n nobs (chainSide p.b₅ K lam n 0)) (M8.sideLength ℓ₀) := by
    rw [hside0]; exact isCubeOfSide_nestCube _ _ _ _ _
  have hobs : IsCubeOfSide (M8.orientedBox x₀ σ 0 nobs) nobs := by
    rw [orientedBox_eq_cube hσ]; exact ⟨_, rfl⟩
  have hparams := box_params (κ := Ccnt * p.B ^ j) hM2 (mul_pos hCcnt (pow_pos (by linarith) j)) cbox
  have hκm : Ccnt * p.B ^ j * (M : ℝ) ^ (0.9 : ℝ) = Θ := by rw [hΘdef]; unfold thetaOf; ring
  have hell1 : 1 ≤ M8.ellIn M Θ := one_le_ellIn (by omega) hΘ1
  obtain ⟨𝒢, h𝒢d, h𝒢s⟩ : ∃ 𝒢 : Finpartition (nestCube a₀ u n nobs (chainSide p.b₅ K lam n 0)),
      (M3.gridDiameter 𝒢 : ℝ) ≤ max C₁S 1 * M8.ellIn M Θ ∧
      (M8.IsSmallOrbitalCase M Θ → (9 / 10 : ℝ≥0∞) ≤ P {ω | M8.InitialEstimate
        (walkMatrix c (nestCube a₀ u n nobs (chainSide p.b₅ K lam n 0))) (cellAverage 𝒢) Cpr (max qin₀ 1) μ₀ Es ℓ₀
        (M8.ellIn M Θ) (M8.orientedBox x₀ σ 0 nobs) (hermitianBM (walkMatrix c
          (nestCube a₀ u n nobs (chainSide p.b₅ K lam n 0))) W (M8.startTime (M8.ellIn M Θ)).toNNReal ω)}) := by
    by_cases hsm : M8.IsSmallOrbitalCase M Θ
    · have hT : topOf Ccnt p.B M j = Θ := by
        have h1 : M8.IsSmallOrbitalCase M ((M : ℝ) ^ (0.9 : ℝ) * max (Ccnt * p.B ^ j) 1) :=
          hparams.2.2.1.2 (by rw [hκm]; exact hsm)
        rw [← hκm]; exact hparams.2.2.2 h1
      obtain ⟨𝒢, hcells, hprob⟩ := hMS M hMS' c hc hdeg Ω mΩ P ℱ W hW j hj hIH E hE (by rw [hΘeq]; exact hsm) ℓ₀
        (by rw [hΘeq, ← hT]; exact hℓ₁) (by rw [hΘeq, ← hT]; exact hℓ₂) _ hcube0 _ hQ0
        (by rw [hΘeq]; exact hobs)
      rw [hΘeq] at hcells
      refine ⟨𝒢, gridDiameter_le_of_cells 𝒢 (mul_nonneg (zero_le_one.trans (le_max_right _ _)) (by linarith))
        fun Q hQ x hx y hy => ?_, fun _ => nine_tenths ?_⟩
      · exact ((hcells Q hQ).2 x hx y hy).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
      · rw [hΘeq] at hprob; exact hprob
    · exact ⟨M6.singletonGrid _, by
        rw [QD.Lib.GridSingleton.gridDiameter_singletonGrid, Nat.cast_zero]
        exact mul_nonneg (zero_le_one.trans (le_max_right _ _)) (by linarith),
        fun h => absurd h hsm⟩
  have hst0 : 0 ≤ M8.startTime (M8.ellIn M Θ) := by
    unfold M8.startTime
    have : M8.ellIn M Θ ^ (-2 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hell1 (by norm_num)
    linarith
  have hbox := hMB M hMB' j ℓ₀ hℓ₁ hℓ₂ Es hEs' _ hcube0 _ hQ0 hobs c hc hdeg 𝒢 h𝒢d Ω mΩ P ℱ W hW _
    (Real.coe_toNNReal _ hst0) h𝒢s
  have hz0 : (⟨Es, chainEta p.b₅ K lam ηs 0⟩ : ℂ) = (Es : ℂ) + Complex.I * ((ℓ₀ ^ (-2 : ℝ) : ℝ) : ℂ) := by
    have e : chainEta p.b₅ K lam ηs 0 = ℓ₀ ^ (-2 : ℝ) := by
      simp only [chainEta, hK1, ite_true]; rw [hℓ₀, exp_rpow]; exact congrArg Real.exp (by ring)
    apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, e] <;> ring
  have hcore := core_bound (L := M8.ellIn M Θ) (ε := ε) (nobs := nobs) (small := M8.IsSmallOrbitalCase M Θ) hClip P c W (fun k => nestCube a₀ u n nobs (chainSide p.b₅ K lam n k)) hsub K hmono hKc
    hQ0 (fun k => ⟨Es, chainEta p.b₅ K lam ηs k⟩) (fun k => chainEta_pos hηs0 k) (by linarith)
    (fun _ => Θ⁻¹) (fun _ => Θ⁻¹) (fun _ => ⌊max Crk 0 * (Θ + 1)⌋₊) (fun _ => by positivity) (fun _ => by positivity)
    hz0 (Real.exp_pos _).le (by positivity) hbox
    (fun k hk => chain_step hsf hlv hfs himag hcmp' hj hCcnt rfl hΘ1 hch LF.hx₀ LF.hxΘ LF.hx4 LF.hxM hm₀M LF.hxm
      hMm LF.hMb hlog95 hn80' hn100' LF.hside LF.hnobs hu hQbox hQu hQd hηs hηs' hlev hfst hk (hmono k hk))
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact hMε M hMε' Θ hΘm K hKsteps)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; exact hMtr M hMtr' Θ hΘm K hKsteps)
  have hs0 : 0 < timeOf (lengthJ M p.B j) := by
    unfold timeOf
    have : lengthJ M p.B j ^ (-2 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by
        rw [hJ]; exact (lt_add_of_pos_left 1 (by positivity)).trans_le (Real.add_one_le_exp _)) (by norm_num)
    linarith
  have key := prob_not_good_scaled (Λ := cube a₀ n) hW c (fun x i => hc0.le.trans (hc x i)) hdeg
    (Real.toNNReal_pos.2 hs0) (by linarith : (0 : ℝ) ≤ M8.ellIn M Θ) hε.le cB CB CB nobs (M8.orientedBox x₀ σ 0 nobs)
    (M8.IsSmallOrbitalCase M Θ) hηs0
  rw [Real.coe_toNNReal _ hs0.le] at key
  have hzK : (⟨Es, chainEta p.b₅ K lam ηs K⟩ : ℂ) = normalizedShift (lengthJ M p.B j) E := by
    have e : chainEta p.b₅ K lam ηs K = ηs := by unfold chainEta; simp
    apply Complex.ext
    · simp [hEsdef]
    · exact e
  rw [hzK] at hcore
  refine (le_of_eq key).trans (hcore.trans (ENNReal.ofReal_le_ofReal ?_))
  exact prob_arith hB1 hΘ1 hKsteps

end QD.M9Transport
