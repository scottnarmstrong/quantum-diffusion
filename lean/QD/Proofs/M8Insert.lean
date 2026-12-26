module

public import QD.Statements.M8.M8Insert
public import QD.Statements.M4.M4Coefficients
public import QD.Statements.M4.Orbitalbounds
public import QD.Statements.M2.M2SplitClaim
public import QD.Statements.M8.M8AverageClaim
public import QD.Proofs.M8Insert.Weights
public import QD.Proofs.M8Insert.Bounds
public import QD.Lib.M8Sizes
public import QD.Lib.M8Lengths
public import QD.Lib.HeightLength
public import QD.Lib.OrdersUpTo
public import QD.Lib.UpperUniqueHermitian

/-!
# Proof of Lemma 13.6 (Truncation of the drift integral)

(8.7) of Proposition 8.8 at every parameter gives the sizes `‖Ψ‖ ≤ ℓ_in^{13} h̃²` and
`‖Ψ_{xx}‖ ≤ ℓ_in^{13}` ((13.12)), hence those of the box weights `Ψ_Q`. The first bound of (13.15) passes from `Ψ₋`
to the Fejér average ((13.14)), expands the displacement about `x_Q` and sums the boxes, whose outer factors have
orthogonal ranges unless the boxes are near; the rank bound is the Hilbert-Schmidt norm of `Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder ComplexConjugate
open Filter QD.Lib.M8Shared QD.Lib.M8Sizes
open QD.Lib.TruncatedPart (truncatedPart_facts)
open QD.Lib.TruncatedPartExposed (boxIncl)

namespace QD.M8Insert

/-- The powers of `ℓ_in` in the rank bound. -/
lemma rank_arith {ℓin θ hT r m Y : ℝ} (h28 : 28 ≤ ℓin) (hm : 1 ≤ m) (hθ : θ = ℓin ^ (-10000 : ℝ)) (hY : 0 ≤ Y)
    (h : θ ^ 2 * r ≤ 7 * (ℓin ^ 28 * hT ^ 2) * Y) : r ≤ ℓin ^ (20040 : ℝ) * m * hT ^ 2 * Y := by
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  set U : ℝ := ℓin ^ (20000 : ℝ) with hU
  have hU0 : 0 ≤ U := Real.rpow_nonneg hL0.le _
  have hUθ : U * θ ^ 2 = 1 := by
    rw [hU, hθ, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0]
    norm_num
  have h40 : ℓin ^ (20040 : ℝ) = U * ℓin ^ 40 := by
    rw [hU, ← Real.rpow_natCast ℓin 40, ← Real.rpow_add hL0]
    norm_num
  have h7 : 7 * ℓin ^ 28 ≤ ℓin ^ 40 := by
    rw [show ℓin ^ 40 = ℓin ^ 12 * ℓin ^ 28 by rw [← pow_add]]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_self_pow₀ hL1 (by norm_num))) (pow_nonneg hL0.le _)
    linarith
  have hbig : 0 ≤ ℓin ^ (20040 : ℝ) := Real.rpow_nonneg hL0.le _
  calc r = U * (θ ^ 2 * r) := by rw [← mul_assoc, hUθ, one_mul]
    _ ≤ U * (7 * (ℓin ^ 28 * hT ^ 2) * Y) := mul_le_mul_of_nonneg_left h hU0
    _ = U * (7 * ℓin ^ 28) * (hT ^ 2 * Y) := by ring
    _ ≤ U * ℓin ^ 40 * (hT ^ 2 * Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h7 hU0) (mul_nonneg (sq_nonneg _) hY)
    _ = ℓin ^ (20040 : ℝ) * 1 * (hT ^ 2 * Y) := by rw [h40, mul_one]
    _ ≤ ℓin ^ (20040 : ℝ) * m * (hT ^ 2 * Y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hbig) (mul_nonneg (sq_nonneg _) hY)
    _ = ℓin ^ (20040 : ℝ) * m * hT ^ 2 * Y := by ring

theorem proof :
    QD.M4Coefficients.Stmt → QD.Orbitalbounds.Stmt → QD.M2SplitClaim.Stmt → QD.M8AverageClaim.Stmt → QD.M8Insert.Stmt := by
  intro coeff orb split average cstar hc0 hc12 a b ha hab hb Cpr _ c₁ C₁ hc₁ _ hC₁
  refine ⟨1 / 16, by norm_num, le_rfl, fun μ hμ _ => ?_⟩
  refine ⟨μ / 2, by positivity, by linarith, fun μ₀ _ _ => ?_⟩
  intro b₁ b₂ _ _ Cvol hCvol qpol hqpol
  refine ⟨3, fun qStar hqs qin cbox _ Cgrid _ => ?_⟩
  have hqs1 : 1 ≤ qStar := le_trans (by norm_num) hqs
  obtain ⟨Cq, hCq0, hco⟩ := coeff
  obtain ⟨L₀, horb⟩ := mthree orb hc0 hc12 ha hab hb qpol qStar
  set K : ℝ := (qStar : ℝ) + 10 + 6 * Cvol with hK
  have hK10 : 10 ≤ K := by
    have := Nat.cast_nonneg (α := ℝ) qStar
    linarith
  obtain ⟨ℓ₀, havg⟩ := average.2 qStar K (by linarith)
  set D : ℝ := ((4 * C₁ + 5) / c₁) ^ 3 with hD
  have hD0 : 0 ≤ D := pow_nonneg (div_nonneg (by linarith) hc₁.le) _
  obtain ⟨L₁, hL₁⟩ := eventually_atTop.1 (((large_length Cvol).and
    (eventually_large K (Cq qStar * D) (max L₀ ℓ₀) (C₁ + 1))))
  have hexp : (0 : ℝ) < 9 / 10 * (10 : ℝ) ^ (-9 : ℤ) := by positivity
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (((tendsto_rpow_atTop hexp).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L₁ |>.and (eventually_ge_atTop 1))
  refine ⟨N₀, fun M hM Θ ℓ hset _ E hE Λ _ hcube Λobs _ _ cf hcf hdeg 𝒢 _ hord => ?_⟩
  intro S 𝒬 ℓin s₀ sFin jfin H₀ hH₀ _ hinit g₀ hg₀ t _ ht0 ht1 qm H hH hstop G gs hGs hT γ hj Ψm Y' hY' hrange N B
    assign xQ hbox Ψhat part Yt
  obtain ⟨hML, hM1⟩ := hN₀ M (by exact_mod_cast hM)
  have hM0 : 0 < M := hM1
  obtain ⟨hlow, hLℓ, hℓ1⟩ := QD.Lib.M8Lengths.ellIn_bounds hM1 hset
  obtain ⟨⟨_, _, hlog, hsmall⟩, h28, hrpow, h1600, hlog3, hCD, hL0ℓ⟩ := hL₁ ℓin (le_trans hML hlow)
  have hLL₀ : L₀ ≤ ℓin := (le_max_left _ _).trans hL0ℓ
  have hLℓ₀ : ℓ₀ ≤ ℓin := (le_max_right _ _).trans hL0ℓ
  have hL0 : 0 < ℓin := by linarith
  have hL1 : 1 ≤ ℓin := by linarith
  have hL28 : 28 ≤ ℓin := h28
  have hℓ0 : 0 < ℓ := by linarith
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hc0.le.trans (hcf x j)
  -- the times
  have hstrict : ℓin < ℓ := ellIn_lt hM1 hset h28
  have hLm : ℓin ^ (-2 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg hL0.le, Real.rpow_two, one_div]
    refine inv_anti₀ two_pos (le_trans ?_ (le_self_pow₀ hL1 two_ne_zero))
    linarith
  have hs₀ : 1 / 2 ≤ s₀ := by
    change 1 / 2 ≤ 1 - ℓin ^ (-2 : ℝ)
    linarith
  have hsF : s₀ < sFin := by
    have h1 : ℓ ^ (-2 : ℝ) < ℓin ^ (-2 : ℝ) := Real.rpow_lt_rpow_of_neg hL0 hstrict (by norm_num)
    change 1 - ℓin ^ (-2 : ℝ) < 1 - ℓ ^ (-2 : ℝ)
    linarith
  have hℓm : 0 < ℓ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hℓ0 _
  have hsF1 : sFin < 1 := sub_lt_self _ hℓm
  have ht00 : 0 ≤ t := le_trans (by linarith) ht0
  have ht11 : t ≤ 1 := by linarith
  have hτ0 : 0 < 1 - t := by linarith
  have hτ1 : 1 - t ≤ 1 := by linarith
  have hτL : 1 - t ≤ ℓin ^ (-2 : ℝ) := by
    have : 1 - ℓin ^ (-2 : ℝ) ≤ t := ht0
    linarith
  -- the parameters and lengths
  have hzim : ∀ i, (M8.param E ℓ i).im = M8.eta ℓ i := fun i => by simp [M8.param]
  have hη0 : ∀ i, 0 < M8.eta ℓ i := fun i => mul_pos (by positivity) hℓm
  have hsum0 : ∀ i, 0 < 1 - t + M8.eta ℓ i := fun i => add_pos hτ0 (hη0 i)
  have hjpos : ∀ i, 0 < hj i := fun i => Real.rpow_pos_of_pos (hsum0 i) _
  have hjsq : ∀ i, hj i ^ 2 = (1 - t + M8.eta ℓ i)⁻¹ := fun i => QD.Lib.HeightLength.heightLength_sq (hsum0 i)
  have hT1 : 1 ≤ hT := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hT0 : 0 < hT := by linarith
  have hjT : ∀ i, hj i ≤ hT := fun i => by
    have := hη0 i
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by norm_num)
  have hγf := QD.Lib.jumpDenominators_facts (qstar := qStar) hL1 le_rfl hT1
  have hγ : IsDenominatorSeq γ := ⟨fun i => lt_of_lt_of_le one_pos (hγf.1 i), hγf.2.1⟩
  -- the orders
  have hord1 : Θ + ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol := hord.1
  have hΘ0 : 0 ≤ Θ := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hset.2.2.2.1
  have hn0 : (0 : ℝ) ≤ (M8.sideLength ℓ : ℝ) ^ 3 := by positivity
  have hℓ2 : ℓ ^ 2 ≤ ℓin ^ Cvol := by
    have := sq_nonneg (M : ℝ)
    linarith
  have hℓC : ℓ ≤ ℓin ^ Cvol := (le_self_pow₀ hℓ1 two_ne_zero).trans hℓ2
  have hlog1 : 1 ≤ Real.log ℓin := by
    rw [Real.le_log_iff_exp_le hL0]
    have := Real.exp_one_lt_d9
    linarith
  have hlogL : Real.log ℓin ≤ ℓin := Real.log_le_self hL0.le
  obtain ⟨hjfK, hqmK⟩ := orders_bounds (t := t) qStar hL1 hCvol.le hℓ0 hℓ2 hℓC hlog1
  change (jfin : ℝ) + 1 ≤ K * Real.log ℓin at hjfK
  change (qm : ℝ) + 1 ≤ K * Real.log ℓin at hqmK
  have hqm : qStar ≤ qm := Nat.le_add_right _ _
  -- `R`
  set R : ℝ := M8.radius ℓin with hRdef
  have hR1 : 1 ≤ R := Real.one_le_rpow hL1 (by positivity)
  have hR0 : 0 < R := by linarith
  have hRsmall : R ≤ ℓin ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hRL : R ≤ ℓin := by
    refine hRsmall.trans ?_
    conv_rhs => rw [← Real.rpow_one ℓin]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  -- the logarithm
  have hlogn : Real.log ((M8.sideLength ℓ : ℝ) + M) ≤ R := by
    have hn1 : (1 : ℝ) ≤ M8.sideLength ℓ := by
      exact_mod_cast Nat.ceil_pos.2 (Real.rpow_pos_of_pos hℓ0 _)
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have h1 : (M8.sideLength ℓ : ℝ) + M ≤ ℓin ^ Cvol := by
      have h2 := le_self_pow₀ hn1 (three_ne_zero)
      have h3 := le_self_pow₀ hMr (two_ne_zero)
      have h4 := sq_nonneg ℓ
      linarith
    refine (Real.log_le_log (by linarith) h1).trans ?_
    rw [Real.log_rpow hL0]
    exact hlog
  -- (8.7) at every parameter
  have hall : ∀ i, i ≤ jfin → ∀ k : Fin 3 → ℕ, multiIndexAbs k ≤ qm →
      ‖orbDisplaceNorm γ k (G i)‖ ≤ 28 * R * ℓin ^ (1 / 10 ^ 4 : ℝ) * hj i ^ 2 ∧
      ∀ x : Λ, ‖siteProj M x * orbDisplaceNorm γ k (G i)‖ ≤ 5 * R ^ 2 * hj i ∧
        ‖orbDisplaceNorm γ k (G i) * siteProj M x‖ ≤ 5 * R ^ 2 * hj i := by
    intro i hi k hk
    obtain ⟨hup, hGi⟩ := hGs i hi
    set z := M8.param E ℓ i with hz
    have hηi : z.im = M8.eta ℓ i := hzim i
    have hηL : M8.eta ℓ i ≤ 2 * ℓin ^ (-2 : ℝ) := eta_le hL1 hLℓ hi
    obtain ⟨g', hg', hst⟩ := hstop i hi
    obtain rfl : g' = gs i := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH hcf0 hdeg ht00 ht11 hg' hup
    obtain ⟨-, -, hchange, -, htests, -⟩ := hst
    obtain ⟨-, hini⟩ := hinit
    obtain ⟨g₁, hg₁, hcl⟩ := hini i hi
    obtain rfl : g₁ = g₀ i := QD.Lib.UpperUniqueHermitian.upperSolution_unique hM0 hH₀ hcf0 hdeg
      (by linarith) (by linarith) hg₁ (hg₀ i hi)
    obtain ⟨⟨-, hIm, -⟩, -⟩ := hcl
    have hheight : ℓin / 2 ≤ heightLength (1 - t) z.im := by
      rw [hηi]
      refine (sq_le_sq₀ (by positivity) (hjpos i).le).1 ?_
      change _ ≤ hj i ^ 2
      rw [hjsq, show (ℓin / 2) ^ 2 = (4 * (ℓin ^ 2)⁻¹)⁻¹ by field_simp; ring]
      refine inv_anti₀ (hsum0 i) ?_
      have e : ℓin ^ (-2 : ℝ) = (ℓin ^ 2)⁻¹ := by rw [Real.rpow_neg hL0.le, Real.rpow_two]
      have h0 : 0 ≤ (ℓin ^ 2)⁻¹ := by positivity
      linarith
    have hbb : M4.BasicBounds (M8.sideLength ℓ) ℓin R (heightLength (1 - t) z.im)
        (shiftedResolvent H₀ S s₀ z (g₀ i)) (shiftedResolvent H S t z (gs i)) :=
      ⟨hlogn, hheight, fun x => ⟨(hIm x).1, (hIm x).2, (hchange x x).le.trans hsmall⟩⟩
    have hzre : z.re ∈ Set.Icc (min a 0) (max b 0) := param_re_mem hE hsF1.le i
    have hzη1 : z.im ≤ 1 := by
      rw [hηi]
      exact eta_le_one hℓ1 h28 hi
    have hpow := card_pow_le (Λ := Λ) hcube hM1 hL1 hCvol hqpol (show ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤
      ℓin ^ Cvol by linarith)
    have hqpol0 : (0 : ℝ) < qpol := lt_of_lt_of_le (by positivity) hqpol
    have hmain := horb ℓin hLL₀ (M8.sideLength ℓ) Λ hcube cf hcf hdeg M hM0 z hzre (by rw [hηi]; exact (hη0 i).le) hzη1
      s₀ sFin t hs₀ hsF hsF1 ht0 ht1 H₀ H (g₀ i) (gs i) hH₀ hH (hg₀ i hi) hup hqpol0 hpow hqs1 qm hqm hbb
      (jumpTests_of_strict htests) k hk
    have ehj : hj i = heightLength (1 - t) z.im := by rw [hηi]
    rw [hGi, ehj]
    exact hmain
  -- the sizes of `Ψ` ((13.12))
  set Ψ := M8.weightFull jfin qm ℓin γ hj G with hΨdef
  have habsO : ∀ k ∈ M8.ordersUpTo qm, multiIndexAbs k ≤ qm := fun k hk => QD.Lib.OrdersUpTo.mem_ordersUpTo.1 hk
  have hPs : ∀ i ∈ Finset.range (jfin + 1), i ≤ jfin := fun i hi => Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have hKlog : 0 ≤ K * Real.log ℓin := mul_nonneg (by linarith) (by linarith)
  have hKl : K * Real.log ℓin ≤ K * ℓin := mul_le_mul_of_nonneg_left hlogL (by linarith)
  have hPc : ((Finset.range (jfin + 1)).card : ℝ) ≤ K * ℓin := by
    rw [Finset.card_range, Nat.cast_add_one]
    exact hjfK.trans hKl
  have hKc : ((M8.ordersUpTo qm).card : ℝ) ≤ (K * Real.log ℓin) ^ 3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg _) zero_le_one) hqmK 3)
    exact_mod_cast card_ordersUpTo_le qm
  obtain ⟨hΨn, hΨx⟩ : ‖Ψ‖ ≤ ℓin ^ 13 * hT ^ 2 ∧ ∀ x : Λ, ‖siteProj M x * Ψ * siteProj M x‖ ≤ ℓin ^ 13 :=
    weight_sizes (Finset.range (jfin + 1)) (M8.ordersUpTo qm) (γ := γ) (G := G) hjpos hL1 hR0.le hRL hRsmall
      (by linarith) h1600 hT1 (fun i _ => hjT i) hPc (hKc.trans (pow_le_pow_left₀ hKlog hKl 3))
      (fun i hi k hk => hall i (hPs i hi) k (habsO k hk))
  -- the Fejér average
  obtain ⟨hav, hdiag, hnorm⟩ := average.1 Λ M hT Ψ hT0
  have hΨhat : Ψhat = M8.fejerAverage hT Ψ := rfl
  have hPSD : ((((ℓin ^ 80 : ℝ)) : ℂ) • Ψhat - Ψm).PosSemidef := by
    refine havg ℓin hLℓ₀ jfin qm (le_trans hqs hqm) ?_ hT hT1 Λ M hj G hjpos
    linarith
  have hΨmpos : Ψm.PosDef :=
    (weight_facts (Finset.range (jfin + 1)) (M8.ordersUpTo (qm - 3)) hL0 γ hjpos G).1
  have h80 : (0 : ℝ) < ℓin ^ 80 := pow_pos hL0 _
  have hhatpos : Ψhat.PosDef := by
    have h1 : (((ℓin ^ 80 : ℝ) : ℂ) • Ψhat).PosDef := by
      have := hΨmpos.add_posSemidef hPSD
      rwa [add_sub_cancel] at this
    have h2 := h1.smul (Complex.zero_lt_real.2 (inv_pos.2 h80))
    rwa [smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ h80.ne', Complex.ofReal_one, one_smul] at h2
  have hhatn : ‖Ψhat‖ ≤ ℓin ^ 13 * hT ^ 2 := hnorm.trans hΨn
  have hhatx : ∀ x : Λ, ‖siteProj M x * Ψhat * siteProj M x‖ ≤ ℓin ^ 13 := by
    intro x
    have e : siteProj M x * Ψhat * siteProj M x = siteProj M x * Ψ * siteProj M x := by
      ext p q
      simp only [siteProj, Matrix.mul_diagonal, Matrix.diagonal_mul]
      split_ifs with hp hq
      · have h := congrFun (congrFun (hdiag x) p.2) q.2
        have ep : p = (x, p.2) := Prod.ext hp rfl
        have eq : q = (x, q.2) := Prod.ext hq rfl
        rw [ep, eq]
        change 1 * block Ψhat x x p.2 q.2 * 1 = 1 * block Ψ x x p.2 q.2 * 1
        rw [hΨhat, h]
      all_goals simp
    rw [e]
    exact hΨx x
  -- the boxes
  obtain ⟨hsub, hpart, hsides, hassign, hcorner⟩ := hbox
  set Q : Fin N → Finset (Fin 3 → ℤ) := fun i => M8.layerEnlarge Λ (B i) with hQ
  have hS1 : ∀ i k, ‖(M8.boxMultiplier (Q i) (xQ i) γ k :
      Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ)‖ ≤ 1 := fun i k =>
    norm_boxMultiplier_le_one (by linarith) hT1 hL1 hrpow hsides hcorner hγ.1 i k
  have hWf := fun i => boxWeight_facts (Q := Q i) (xQ := xQ i) (γ := γ) (q := qm) hhatpos.posSemidef hhatn hhatx (hS1 i)
  set W : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => M8.boxWeight (Q i) (xQ i) γ qm Ψhat with hWdef
  have hWpos : ∀ i, (W i).PosDef := fun i => (hWf i).1
  set Y : (i : Fin N) → Matrix (M8.BoxSites Λ (Q i) × Fin M) (M8.BoxSites Λ (Q i) × Fin M) ℂ :=
    fun i => M8.boxRestrict (Q i) (assignedPart assign Y' i) with hY
  have hYH : ∀ i, (Y i).IsHermitian := fun i => (isHermitian_assignedPart assign hY' i).submatrix _
  set θ : ℝ := ℓin ^ (-10000 : ℝ) with hθ
  have hθ0 : 0 < θ := Real.rpow_pos_of_pos hL0 _
  have hparteq : ∀ i, part i = M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Y i)) := by
    intro i
    change _ = M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (M8.boxRestrict (Q i) (assignedPart assign Y' i)))
    rw [assignedPart_eq]
  have hYt : Yt = ∑ i, part i := rfl
  refine ⟨hYt, fun i => ?_, fun T k hk => ?_, ?_⟩
  · rw [hparteq]
    exact truncatedPart_facts (Q i) (hWpos i) (hYH i) hθ0.le
  · -- (13.15)
    have hk' : multiIndexAbs k ≤ qm := (QD.Lib.OrdersUpTo.mem_ordersUpTo.1 hk).trans (Nat.sub_le _ _)
    have habs : ∀ k₁ : Fin 3 → ℕ, k₁ ≤ k → k₁ ∈ M8.ordersUpTo qm := fun k₁ h =>
      QD.Lib.OrdersUpTo.mem_ordersUpTo.2 ((Finset.sum_le_sum fun i _ => h i).trans hk')
    have hcoef : ∑ a ∈ Finset.Iic k, splitCoeff γ a (k - a) 0 ≤ Cq qStar :=
      (hco.2 ℓin (by linarith) hT hT0 qStar qm hqs1 k hk').2.1
    have hfar : ∀ i j, ¬ Near hT (Q i) (Q j) → (boxIncl M Λ (Q i))ᴴ * Ψhat * boxIncl M Λ (Q j) = 0 := by
      intro i j h
      rw [hΨhat, hav]
      exact boxIncl_fejer_eq_zero (M := M) (Λ := Λ) hT0 h Ψ
    have hXn := insert_bound split hγ Q xQ hhatpos hfar hWpos (fun i a ha => (hWf i).2.1 a ha) Y hYH hθ0.le hD0 T
      (fun i S hS => card_near_le hc₁ (by linarith) hT1 hsub hpart hsides i S hS) habs hcoef
    have hsum : (∑ i ∈ T, part i) = ∑ i ∈ T, M8.boxEmbed (Q i) (M8.truncatedBoxPart θ (W i) (Y i)) :=
      Finset.sum_congr rfl fun i _ => hparteq i
    change ‖cfc Real.sqrt Ψm * orbDisplaceNorm γ k (∑ i ∈ T, part i) * cfc Real.sqrt Ψm‖ ≤ ℓin ^ (-9800 : ℝ)
    rw [hsum]
    refine (norm_sqrt_conj_le hΨmpos hhatpos h80.le hPSD _).trans ?_
    refine (mul_le_mul_of_nonneg_left hXn h80.le).trans ?_
    have h1 : Cq qStar * (D * θ) ≤ ℓin * θ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hCD hθ0.le
    refine (mul_le_mul_of_nonneg_left h1 h80.le).trans ?_
    have e : ℓin ^ 80 * (ℓin * θ) = ℓin ^ ((81 : ℝ) + -10000) := by
      rw [← mul_assoc, ← pow_succ, Real.rpow_add hL0, hθ]
      congr 1
      exact (Real.rpow_natCast ℓin 81).symm
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  · -- the rank of the discarded part
    set K₂ : ℝ := ℓin ^ 28 * hT ^ 2 with hK₂
    have hcardO : 2 * ((M8.ordersUpTo qm).card : ℝ) ≤ ℓin := (mul_le_mul_of_nonneg_left hKc zero_le_two).trans hlog3
    have hsize : ∀ Z : ℝ, 1 ≤ Z → 1 + ((M8.ordersUpTo qm).card : ℝ) * (ℓin ^ 13 * Z) ≤ ℓin ^ 14 * Z := by
      intro Z hZ
      have h1 : 1 ≤ ℓin ^ 13 * Z := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hL1) hZ
      have h2 : (((M8.ordersUpTo qm).card : ℝ) + 1) ≤ ℓin := by linarith
      have h3 := mul_le_mul_of_nonneg_right h2 (zero_le_one.trans h1)
      rw [add_mul, one_mul] at h3
      rw [pow_succ' ℓin 13, mul_assoc]
      linarith
    have hWn : ∀ i, ‖W i‖ ≤ ℓin ^ 14 * hT ^ 2 := fun i => (hWf i).2.2.1.trans (hsize _ (one_le_pow₀ hT1))
    have hWx : ∀ i w, ‖siteProj M w * W i * siteProj M w‖ ≤ ℓin ^ 14 := by
      intro i w
      refine ((hWf i).2.2.2 w).trans ?_
      have h := hsize 1 le_rfl
      rwa [mul_one, mul_one] at h
    have hWP : ∀ i w, ‖W i * siteProj M w‖ ^ 2 ≤ K₂ := by
      intro i w
      refine (norm_mul_sq_le (hWpos i) (boxSiteProj_facts (Q i) w).1).trans ?_
      refine (mul_le_mul (hWn i) (hWx i w) (norm_nonneg _) (mul_nonneg (pow_nonneg hL0.le _) (sq_nonneg _))).trans_eq ?_
      rw [hK₂]
      ring
    have hYt' : Yt = ∑ i, M8.boxEmbed (M8.layerEnlarge Λ (B i)) (M8.truncatedBoxPart θ (W i)
        (M8.boxRestrict (M8.layerEnlarge Λ (B i)) (assignedPart assign Y' i))) :=
      hYt.trans (Finset.sum_congr rfl fun i _ => hparteq i)
    have h1 : θ ^ 2 * ((Y' - Yt).rank : ℝ) ≤ 7 * K₂ * ∑ p, ∑ q, ‖Y' p q‖ ^ 2 := by
      rw [hYt']
      exact rank_bound B assign hassign hY' hrange W hWpos hθ0.le (mul_nonneg (pow_nonneg hL0.le _) (sq_nonneg _)) hWP
    have hhs : hsNorm Y' ^ 2 = ∑ p, ∑ q, ‖Y' p q‖ ^ 2 := by
      rw [hsNorm, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    rw [hhs]
    have hY0 : 0 ≤ ∑ p, ∑ q, ‖Y' p q‖ ^ 2 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact rank_arith hL28 (by exact_mod_cast hM1) hθ hY0 h1

end QD.M8Insert
