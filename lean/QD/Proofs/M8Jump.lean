module

public import QD.Statements.M8.M8Jump
public import QD.Statements.M1.M1Inverse
public import QD.Statements.M8.M8Insert
public import QD.Statements.M8.M8Weight
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M1.Stability
public import QD.Statements.M2.M2SplitClaim
public import QD.Statements.M8.M8BasicClaim
public import QD.Proofs.M8Jump.Perturb
public import QD.Proofs.M8Jump.At
public import QD.Lib.M8Shared
public import QD.Lib.M8Sizes
public import QD.Lib.BlockTools
public import QD.Lib.M8Lengths
public import QD.Lib.MomentKernel
public import QD.Lib.HeightLength
public import QD.Lib.OrdersUpTo
public import QD.Lib.UpperUniqueHermitian

/-!
# Proof of Lemma 13.7 (Change at a correction)

Step 1: `G(u, w)` is the inverse of `G⁻¹ + Y`, `Y = uỸ' - τ diag(S w)`; the weight `Ψ₋` of
(13.12) and (13.15) make `‖Ψ₋^{1/2} Y^{(k')} Ψ₋^{1/2}‖` small and (13.13) bounds the outer factors
(`QD.Proofs.M8Jump.Perturb`). Step 2: the trace equation is solved near the old trace field by the contraction with
`𝓘 = (1 - τ X⁺⁺ S)⁻¹`, whose rows are bounded by Lemma 5.4, and uniqueness of the upper solution identifies it
(`QD.Proofs.M8Jump.Solve`, `Core`, `Deriv`, `Setup`, `At`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder
open Filter QD.Lib.M8Shared QD.Lib.M8Sizes QD.Lib.OrbDisplaceZero

namespace QD.M8Jump

theorem proof :
    QD.M1Inverse.Stmt → QD.M8Insert.Stmt → QD.M8Weight.Stmt → QD.M4Coefficients.Stmt → QD.Orbitalbounds.Stmt →
      QD.Stability.Stmt → QD.M2SplitClaim.Stmt → QD.M8BasicClaim.Stmt → QD.M8Jump.Stmt := by
  intro inv insert weight coeff orb _ split basic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  obtain ⟨μ1, hμ1, hμ1', HI⟩ := insert cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  obtain ⟨μ2, hμ2, -, HW⟩ := weight cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  obtain ⟨μ3, hμ3, -, HB⟩ := basic cstar hc0 hc12 a b ha hab hb Cpr hCpr c₁ C₁ hc₁ hc₁2 hC₁
  refine ⟨min μ1 (min μ2 μ3), lt_min hμ1 (lt_min hμ2 hμ3), (min_le_left _ _).trans hμ1', fun μ hμ hμm => ?_⟩
  have hμ16 : μ ≤ 1 / 16 := hμm.trans ((min_le_left _ _).trans hμ1')
  obtain ⟨ν1, hν1, hν1', HI⟩ := HI μ hμ (hμm.trans (min_le_left _ _))
  obtain ⟨ν2, hν2, -, HW⟩ := HW μ hμ (hμm.trans ((min_le_right _ _).trans (min_le_left _ _)))
  obtain ⟨ν3, hν3, -, HB⟩ := HB μ hμ (hμm.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨min ν1 (min ν2 ν3), lt_min hν1 (lt_min hν2 hν3), lt_of_le_of_lt (min_le_left _ _) hν1', fun μ₀ h0 h0m => ?_⟩
  intro b₁ b₂ hb1 hb2 Cvol hCvol qpol hqpol
  obtain ⟨q1, HI⟩ := HI μ₀ h0 (h0m.trans (min_le_left _ _)) b₁ b₂ hb1 hb2 Cvol hCvol qpol hqpol
  obtain ⟨q2, HW⟩ := HW μ₀ h0 (h0m.trans ((min_le_right _ _).trans (min_le_left _ _))) b₁ b₂ hb1 hb2 Cvol hCvol qpol
    hqpol
  obtain ⟨q3, HB⟩ := HB μ₀ h0 (h0m.trans ((min_le_right _ _).trans (min_le_right _ _))) b₁ b₂ hb1 hb2 Cvol hCvol qpol
    hqpol
  refine ⟨max q1 (max q2 (max q3 1)), fun qStar hqs qin cbox hcbox Cgrid hCgrid => ?_⟩
  simp only [max_le_iff] at hqs
  obtain ⟨hq1, hq2, hq3, hqs1⟩ := hqs
  obtain ⟨M1, HI⟩ := HI qStar hq1 qin cbox hcbox Cgrid hCgrid
  obtain ⟨M2, HW⟩ := HW qStar hq2 qin cbox hcbox Cgrid hCgrid
  obtain ⟨Cw, -, M3', HB⟩ := HB qStar hq3 qin cbox hcbox Cgrid hCgrid
  obtain ⟨Cq, hCq0, hco⟩ := coeff
  obtain ⟨L₀, horb⟩ := mthree orb hc0 hc12 ha hab hb qpol qStar
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Cq qStar := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (qStar : ℝ) + 10 + 6 * Cvol := ⟨_, rfl⟩
  have hK10 : 10 ≤ K := by
    have := Nat.cast_nonneg (α := ℝ) qStar
    linarith
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = max |a| |b| := ⟨_, rfl⟩
  have hA2 : A < 2 := hAdef ▸ max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb⟩)
  obtain ⟨CK, hCK⟩ : ∃ CK : ℝ, CK = 256 / (4 - A ^ 2) := ⟨_, rfl⟩
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 ((large_length Cvol).and ((eventually_ge_atTop L₀).and
    ((eventually_ge_atTop (1600 * K ^ 4)).and ((eventually_ge_atTop (16 * C ^ 2)).and
    ((eventually_ge_atTop (4 * CK)).and (eventually_ge_atTop (1000 : ℝ)))))))
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₁ |>.and (eventually_ge_atTop 1))
  refine ⟨max M1 (max M2 (max M3' N₀)), fun M hM Θ ℓ hset hcell E hE Λ _ hcube Λobs hobs hcubeobs cf hcf hdeg 𝒢 h𝒢
    hord => ?_⟩
  simp only [max_le_iff] at hM
  obtain ⟨hMI, hMW, hMB, hMN⟩ := hM
  intro S 𝒬 ℓin s₀ sFin jfin H₀ hH₀ hr₀ hinit g₀ hg₀ t htc ht0 ht1 qm H hH hstop G gs hGs hT γ hj Ψj isq Y' hY' hrange
    N B assign xQ hbox Ψhat part Yt z Hu Ysub j hjle u hu0 hu1
  obtain ⟨hML, hM1⟩ := hN₀ M (by exact_mod_cast hMN)
  have hM0 : 0 < M := hM1
  obtain ⟨hlow, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  obtain ⟨⟨_, _, hlog, _⟩, hLL₀, h1600, h16C, h4CK, h1000⟩ := hL₁ ℓin (le_trans hML hlow)
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hℓ0 : 0 < ℓ := by linarith
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  -- the times
  have hLm : ℓin ^ (-2 : ℝ) ≤ 1 / 1000 := by
    refine (Real.rpow_le_rpow_of_exponent_le hL1 (show (-2 : ℝ) ≤ -1 by norm_num)).trans ?_
    rw [Real.rpow_neg_one, one_div]
    exact inv_anti₀ (by norm_num) h1000
  have hℓm : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hstrict : ℓ ^ (-2 : ℝ) < ℓin ^ (-2 : ℝ) :=
    Real.rpow_lt_rpow_of_neg hL0 (ellIn_lt hM1 hset (show 28 ≤ ℓin by linarith)) (by norm_num)
  have hs₀ : s₀ = 1 - ℓin ^ (-2 : ℝ) := rfl
  have hsFin : sFin = 1 - ℓ ^ (-2 : ℝ) := rfl
  have ht00 : 0 ≤ t := by linarith
  have ht11 : t ≤ 1 := by linarith
  have hthalf : 1 / 2 ≤ t := by linarith
  have hτ0 : 0 < 1 - t := by linarith
  have hτL : 1 - t ≤ ℓin ^ (-2 : ℝ) := by linarith
  -- lengths
  have hzim : ∀ i, (M8.param E ℓ i).im = M8.eta ℓ i := fun i => by simp [M8.param]
  have hη0 : ∀ i, 0 < M8.eta ℓ i := fun i => mul_pos (by positivity) hℓm
  have hsum0 : ∀ i, 0 < 1 - t + M8.eta ℓ i := fun i => add_pos hτ0 (hη0 i)
  have hjpos : ∀ i, 0 < hj i := fun i => Real.rpow_pos_of_pos (hsum0 i) _
  have hjsq : ∀ i, hj i ^ 2 = (1 - t + M8.eta ℓ i)⁻¹ := fun i => QD.Lib.HeightLength.heightLength_sq (hsum0 i)
  have hTsq : hT ^ 2 = (1 - t + 0)⁻¹ := QD.Lib.HeightLength.heightLength_sq (by linarith)
  have hτT : (1 - t) * hT ^ 2 = 1 := by rw [hTsq, add_zero, mul_inv_cancel₀ hτ0.ne']
  have hT1 : 1 ≤ hT := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hjT : ∀ i, hj i ≤ hT := fun i => by
    have := hη0 i
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hγf := QD.Lib.jumpDenominators_facts (qstar := qStar) hL1 le_rfl hT1
  have hγ : IsDenominatorSeq γ := ⟨fun i => lt_of_lt_of_le one_pos (hγf.1 i), hγf.2.1⟩
  -- the orders and the volume
  have hord1 : Θ + ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol := hord.1
  have hΘ0 : 0 ≤ Θ := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hset.2.2.2.1
  have hn0 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by
    have := sq_nonneg (M : ℝ)
    linarith
  have hlog1 : 1 ≤ Real.log ℓin := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hKl : K * Real.log ℓin ≤ K * ℓin := mul_le_mul_of_nonneg_left (Real.log_le_self hL0.le) (by linarith)
  have hjfK : (jfin : ℝ) + 1 ≤ K * ℓin := by
    refine le_trans ?_ hKl
    have h1 : (jfin : ℝ) ≤ 2 * Cvol * Real.log ℓin + 1 := (jFin_facts hL1 hCvol.le hℓ0 hℓ2).1
    have h2 := mul_le_mul_of_nonneg_right (show 2 * Cvol + 2 ≤ K by
      have := Nat.cast_nonneg (α := ℝ) qStar
      linarith) (show 0 ≤ Real.log ℓin by linarith)
    linear_combination h1 + h2 + 2 * hlog1
  have hqmK : (qm : ℝ) + 1 ≤ K * Real.log ℓin := by
    have h1 := correctionsFrom_le (t := t) hL1 hCvol.le ((le_self_pow₀ hℓ1 two_ne_zero).trans hℓ2)
    have h2 : (qm : ℝ) = qStar + 3 * (M8.correctionsFrom ℓ ℓin t : ℝ) := by
      change ((qStar + 3 * M8.correctionsFrom ℓ ℓin t : ℕ) : ℝ) = _
      push_cast
      ring
    have h3 := mul_le_mul_of_nonneg_left hlog1 (show (0 : ℝ) ≤ qStar + 10 by positivity)
    rw [hK]
    linear_combination 3 * h1 + h2 + h3
  have hqm : qStar ≤ qm := Nat.le_add_right _ _
  have hcard : Λ.card = M8.sideLength ℓ ^ 3 := by
    obtain ⟨a₀, ha₀⟩ := hcube
    rw [ha₀, cube, box, Pi.card_Icc]
    simp
  have hbox' : IsBox Λ := by
    obtain ⟨a₀, ha₀⟩ := hcube
    have hn : 1 ≤ M8.sideLength ℓ := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)
    refine ⟨fun i => a₀ i + 1, fun i => a₀ i + M8.sideLength ℓ, fun i => ?_, ha₀⟩
    change a₀ i + 1 ≤ a₀ i + (M8.sideLength ℓ : ℤ)
    omega
  -- `R`
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = M8.radius ℓin := ⟨_, rfl⟩
  have hR1 : 1 ≤ R := hRdef ▸ Real.one_le_rpow hL1 (by positivity)
  have hR0 : 0 < R := by linarith
  have hRsmall : R ≤ ℓin ^ (1 / 4 : ℝ) := hRdef ▸ Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hR7 : R ^ 7 ≤ ℓin := by
    rw [hRdef, M8.radius, ← Real.rpow_mul_natCast hL0.le]
    conv_rhs => rw [← Real.rpow_one ℓin]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hRL : R ≤ ℓin := (le_self_pow₀ hR1 (by norm_num : (7 : ℕ) ≠ 0)).trans hR7
  have hR5 : R ^ 5 ≤ ℓin := (pow_le_pow_right₀ hR1 (by norm_num)).trans hR7
  -- the data at every parameter: `M8BasicClaim` and (8.7)
  have hbasic := fun i (hi : i ≤ jfin) => HB M hMB Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs cf hcf hdeg 𝒢 h𝒢
    hord H₀ hH₀ hr₀ hinit g₀ hg₀ t ht0 ht1 qm H hH hstop i hi (gs i) (hGs i hi).1
  have hall : ∀ i, i ≤ jfin → ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm →
      ‖orbDisplaceNorm γ k (G i)‖ ≤ 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * hj i ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k (G i)‖ ≤ 5 * R ^ 2 * hj i ∧
        ‖orbDisplaceNorm γ k (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * hj i := by
    intro i hi k hk
    obtain ⟨hup, hGi⟩ := hGs i hi
    have hηi : (M8.param E ℓ i).im = M8.eta ℓ i := hzim i
    obtain ⟨g', hg', hst⟩ := hstop i hi
    obtain rfl : g' = gs i := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH hcf0 hdeg ht00 ht11 hg' hup
    have htests := jumpTests_of_strict hst.2.2.2.2.1
    have hpow := card_pow_le (Λ := Λ) hcube hM1 hL1 hCvol hqpol (show ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤
      ℓin ^ Cvol by linarith)
    have hqpol0 : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
    have hmain := horb ℓin hLL₀ (M8.sideLength ℓ) Λ hcube cf hcf hdeg M hM0 (M8.param E ℓ i)
      (param_re_mem hE (by change sFin ≤ 1; linarith) i) (by rw [hηi]; exact (hη0 i).le)
      (by rw [hηi]; exact eta_le_one hℓ1 (by linarith) hi) s₀ sFin t (by linarith) (by linarith) (by linarith) ht0 ht1
      H₀ H (g₀ i) (gs i) hH₀ hH (hg₀ i hi) hup hqpol0 hpow hqs1 qm hqm (by rw [hηi]; exact (hbasic i hi).1) htests k hk
    rw [← hRdef] at hmain
    have ehj : hj i = heightLength (1 - t) (M8.param E ℓ i).im := by rw [hηi]
    rw [hGi, ehj]
    exact hmain
  -- the retained weight `Ψ₋`
  obtain ⟨Ψm, hΨm⟩ : ∃ Ψm, Ψm = M8.weightRetained jfin qm ℓin γ hj G := ⟨_, rfl⟩
  have hret : ∀ k ∈ M8.ordersUpTo (qm - 3), multiIndexAbs k ≤ qm := fun k hk =>
    (QD.Lib.OrdersUpTo.mem_ordersUpTo.1 hk).trans (Nat.sub_le _ _)
  have hΨpos : Ψm.PosDef := hΨm ▸
    (weight_facts (Finset.range (jfin + 1)) (M8.ordersUpTo (qm - 3)) hL0 γ hjpos G).1
  have hΨn : ‖Ψm‖ ≤ ℓin ^ 13 * hT ^ 2 := by
    rw [hΨm]
    exact norm_retained_le hjpos hL1 hR0.le hRL hRsmall (by linarith) h1600 hT1 hjT hjfK (hqmK.trans hKl) hall
  have hPn' : (1 - t) * ‖Ψm‖ ≤ ℓin ^ 13 := by
    refine (mul_le_mul_of_nonneg_left hΨn hτ0.le).trans_eq ?_
    linear_combination (ℓin ^ 13) * hτT
  -- the parameter `z_j`
  obtain ⟨hup, hGj⟩ := hGs j hjle
  have hh0 : 0 < hj j := hjpos j
  have hτh : (1 - t) * hj j ^ 2 ≤ 1 := by
    rw [hjsq, mul_inv_le_iff₀ (hsum0 j), one_mul]
    have := hη0 j
    linarith
  obtain ⟨-, hevol, -, -⟩ := hbasic j hjle
  change M4.EvolutionCore S t (M8.eta ℓ j) (scStieltjes (z j)) (M8.sideLength ℓ) (M8.radius ℓin) μ
    (shiftedResolvent H S t (z j) (gs j)) (gs j) at hevol
  rw [← hGj, ← hRdef] at hevol
  obtain ⟨-, hIm, -, hXK, -, -⟩ := hevol
  have hzj : (z j).im = M8.eta ℓ j := hzim j
  have hzpos : 0 < (z j).im := hzj ▸ hη0 j
  have hz1 : (z j).im ≤ 1 := hzj ▸ eta_le_one hℓ1 (by linarith) hjle
  have hzre : |(z j).re| ≤ A := by
    have h1 := param_re_mem hE (show M8.finTime ℓ ≤ 1 by change sFin ≤ 1; linarith) j
    change (z j).re ∈ Set.Icc (min a 0) (max b 0) at h1
    rw [abs_le, hAdef]
    refine ⟨le_trans (le_min ?_ (neg_nonpos.2 ((abs_nonneg a).trans (le_max_left _ _)))) h1.1,
      h1.2.trans (max_le ((le_abs_self b).trans (le_max_right _ _)) ((abs_nonneg a).trans (le_max_left _ _)))⟩
    exact le_trans (neg_le_neg (le_max_left _ _)) (neg_abs_le a)
  have hcard' : (Fintype.card Λ : ℝ) ≤ ℓin ^ Cvol := by
    rw [Fintype.card_coe, hcard, Nat.cast_pow]
    have := sq_nonneg (M : ℝ)
    have := sq_nonneg ℓ
    linarith
  -- the orders below a retained one
  have hdown : ∀ k ∈ M8.ordersUpTo (qm - 3), ∀ c ≤ k, c ∈ M8.ordersUpTo (qm - 3) := fun k hk c hc =>
    QD.Lib.OrdersUpTo.mem_ordersUpTo.2 ((Finset.sum_le_sum fun i _ => hc i).trans
      (QD.Lib.OrdersUpTo.mem_ordersUpTo.1 hk))
  have hsplit : ∀ k ∈ M8.ordersUpTo (qm - 3), SplitBound γ k C := by
    rw [hCdef]
    exact fun k hk => SplitBound.of_le fun c hc =>
      (hco.2 ℓin (by linarith) hT (by linarith) qStar qm hqs1 c (hret c (hdown k hk c hc))).2.1
  have h0mem : (0 : Fin 3 → ℕ) ∈ M8.ordersUpTo (qm - 3) :=
    QD.Lib.OrdersUpTo.mem_ordersUpTo.2 (le_of_eq_of_le Finset.sum_const_zero (Nat.zero_le _))
  have hσ : ∀ x : Λ, ‖siteProj M x * G j‖ ≤ 5 * R ^ 2 * hj j ∧ ‖G j * siteProj M x‖ ≤ 5 * R ^ 2 * hj j := by
    intro x
    have h1 := (hall j hjle 0 (hret 0 h0mem)).2 x
    rwa [orbDisplaceNorm_zero hγ.2] at h1
  have hW := HW M hMW Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs cf hcf hdeg 𝒢 h𝒢 hord H₀ hH₀ hr₀ hinit g₀ hg₀ t
    htc ht0 ht1 H hH hstop G gs hGs j hjle
  obtain ⟨hWk, -, -, hW3, -⟩ := hW
  have hIn := HI M hMI Θ ℓ hset hcell E hE Λ hcube Λobs hobs hcubeobs cf hcf hdeg 𝒢 h𝒢 hord H₀ hH₀ hr₀ hinit g₀ hg₀ t
    htc ht0 ht1 H hH hstop G gs hGs Y' hY' hrange N B assign xQ hbox
  obtain ⟨hYt, hparts, hins, -⟩ := hIn
  change Yt = ∑ i, part i at hYt
  change ∀ i, (part i).IsHermitian ∧ _ at hparts
  have hu : |u| ≤ 1 := by
    rw [abs_of_nonneg hu0]
    exact hu1
  have hHu : Hu u = H + (u : ℂ) • ∑ i, part i := by
    change H + (u : ℂ) • Yt = _
    rw [hYt]
  have hat := jump_at (cf := cf) (t := t) (z := z j) (g := gs j) (L := ℓin) (R := R) (Cvol := Cvol) (C := C) (μ := μ)
    (A := A) (γ := γ) (𝒦 := M8.ordersUpTo (qm - 3)) (Ψm := Ψm) inv split hc0 hc12 hbox' hcf hdeg hM0 hH hthalf ht11 hA2
    hzre hzpos hz1 hup G j jfin hGj h1000 h16C hR1 hR7 hCvol (hRdef ▸ hlog) hcard' hτL (hCK ▸ h4CK) hμ hμ16 hj hjpos hτh
    hIm hXK hγ h0mem hdown hsplit hΨm hPn' hσ (hΨm ▸ hWk) hW3 part (fun i => (hparts i).1) (hΨm ▸ hins) hu
  rw [hHu]
  refine ⟨fun gu hgu => ?_, fun T gc hgc => ?_⟩
  · have h := hat.1 gu hgu
    exact ⟨h.norm, h.weighted⟩
  · obtain ⟨dG, h1, h2⟩ := hat.2 T gc hgc
    exact ⟨dG, h1, h2.norm, h2.weighted⟩

end QD.M8Jump
