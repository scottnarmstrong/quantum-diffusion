module

public import QD.Proofs.Initial.Path
public import QD.Proofs.Initial.Second
public import QD.Proofs.Initial.AssemblyOmega
public import QD.Proofs.Initial.AssemblyBranch
public import QD.Proofs.Initial.UnionNum
public import QD.Proofs.Initial.UnionProb
public import QD.Proofs.Initial.HamNorm
public import QD.Lib.BranchRegularity.PathRight
public import QD.Lib.M6Path
public import QD.Lib.MomentKernel
public import QD.Statements.M6.M6TraceClaim
public import QD.Statements.M6.M6Repeated
public import QD.Statements.M6.M6DistanceClaim
public import QD.Statements.M6.M6Moment
public import QD.Statements.M6.M6Pole
public import QD.Statements.M6.M6Rows
public import QD.Statements.M6.M6RefboundClaim
public import QD.Statements.M6.M6MaximumClaim

/-!
# Proposition 10.3: the first paragraph (§10.2)

The constants in the order (`C_pos`, the working order `q_w`, `C_mom`, `C_op`, `M₀`), the exceptional
events of the inputs and their union (item 4), and, outside it, along the path of `ω`: the strict bounds at every live time
(`strict_of_good`), the continuity argument (`live_of_strict`), and the bounds of the first paragraph at the
prescribed order (`bounds_of_live`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Initial

/-- The modulus of a complex number with zero imaginary part and nonnegative real part is its real part. -/
lemma norm_eq_re_of_im_eq_zero {w : ℂ} (h0 : w.im = 0) (h1 : 0 ≤ w.re) : ‖w‖ = w.re := by
  have e : w = (w.re : ℂ) := Complex.ext rfl (by simp [h0])
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1, Complex.ofReal_re]

theorem first_holds (hTrace : QD.M6TraceClaim.Stmt) (hRep : QD.M6Repeated.Stmt) (hDist : QD.M6DistanceClaim.Stmt)
    (hMom : QD.M6Moment.Stmt) (hPole : QD.M6Pole.Stmt) (hRows : QD.M6Rows.Stmt) (hRefb : QD.M6RefboundClaim.Stmt)
    (hProf : QD.M6Profiles.Stmt) (hMono : QD.M6MonotoneClaim.Stmt) (hMax : QD.M6MaximumClaim.Stmt)
    (hNets : QD.M2NetsClaim.Stmt) (hPL : QD.M6PoleLevelClaim.Stmt) (hstop : QD.M6ToStopClaim.Stmt)
    (hstab : QD.Stability.Stmt) : First := by
  intro a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprT, -, hT⟩ := hTrace.1 a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprR, -, hR⟩ := hRep a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprD, -, hD⟩ := hDist.1 a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprD', -, hD'⟩ := hDist.2 a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprMo, -, hMo⟩ := hMom a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprPo, -, hPo⟩ := hPole a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨CprRo, -, hRo⟩ := hRows a b' ha hab hb' cstar hc0 hc1 A hA
  obtain ⟨Cref, cref, hCref, -, CprRef, -, hRef⟩ := hRefb a b' ha hab hb' cstar hc0 hc1 A hA
  set Cpr₀ : ℝ := max (max (max (max 1 CprT) (max CprR CprD)) (max (max CprD' CprMo) (max CprPo CprRo))) CprRef
    with hCpr₀
  refine ⟨Cpr₀, le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))), fun Cpr hCpr => ?_⟩
  have hCpr1 : 1 ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _))))
    hCpr
  have hCprT : CprT ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _))))
    hCpr
  have hCprR : CprR ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_left _ _))))
    hCpr
  have hCprD : CprD ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_right _ _))))
    hCpr
  have hCprD' : CprD' ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (le_max_left _ _))))
    hCpr
  have hCprMo : CprMo ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (le_max_right _ _))))
    hCpr
  have hCprPo : CprPo ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))))
    hCpr
  have hCprRo : CprRo ≤ Cpr := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))))
    hCpr
  have hCprRef : CprRef ≤ Cpr := le_trans (le_max_right _ _) hCpr
  set CH : ℝ := 1296 with hCHdef
  set Cpos : ℝ := 4 * Cref + 5 with hCposdef
  have hCH : 0 < CH := by norm_num
  have hCpos0 : 0 ≤ Cpos := by linarith
  have hCpos4 : 4 < Cpos := by linarith
  refine ⟨max CH Cpos, lt_max_of_lt_left hCH, fun b hb qp hqp => ?_⟩
  obtain ⟨CP, hCP, hPq⟩ := hProf Cpr hCpr1
  obtain ⟨q₀D, -, hD2⟩ := hD Cpr hCprD CH Cpos hCH hCpos4 b hb
  obtain ⟨q₀M, -, hMo2⟩ := hMo Cpr hCprMo CH Cpos hCH hCpos4 b hb
  obtain ⟨q₀P, -, hPo2⟩ := hPo Cpr hCprPo CH Cpos hCH hCpos4 b hb
  set κ : ℝ := 2 * Real.exp (√2 / Cpr) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set qw : ℝ := max (max (max 10003 qp) (max q₀D q₀M)) (max q₀P (8 * CP * κ * Cpos + 1)) with hqw
  have hqw10003 : 10003 ≤ qw := le_max_of_le_left (le_max_of_le_left (le_max_left _ _))
  have hqwp : qp ≤ qw := le_max_of_le_left (le_max_of_le_left (le_max_right _ _))
  have hqwD : q₀D ≤ qw := le_max_of_le_left (le_max_of_le_right (le_max_left _ _))
  have hqwM : q₀M ≤ qw := le_max_of_le_left (le_max_of_le_right (le_max_right _ _))
  have hqwP : q₀P ≤ qw := le_max_of_le_right (le_max_left _ _)
  have hqwF : 8 * CP * κ * Cpos + 1 ≤ qw := le_max_of_le_right (le_max_right _ _)
  obtain ⟨Cmom, hCmom4, hMo3⟩ := hMo2 qw hqwM
  obtain ⟨Cop, hCop16, hPo3⟩ := hPo2 qw hqwP Cmom hCmom4
  obtain ⟨Cmo, cmo, hCmo, hcmo, M₀mo, hMoF⟩ := hMo3 Cmom le_rfl Cop hCop16
  obtain ⟨Cpo, cpo, hCpo, hcpo, M₀po, hPoF⟩ := hPo3 Cop le_rfl
  obtain ⟨CqT, cT, hCqT, hcT, M₀T, hTF⟩ := hT Cpr hCprT CH Cpos Cmom Cop hCH hCpos4 hCmom4 hCop16 qw hqw10003 b hb
  obtain ⟨CqR, cR, hCqR, hcR, M₀R, hRF⟩ := hR Cpr hCprR CH Cpos Cmom Cop hCH hCpos4 hCmom4 hCop16 qw hqw10003 b hb
  obtain ⟨CqD, cD, hCqD, hcD, M₀D, hDF⟩ := hD2 qw hqwD Cmom Cop hCmom4 hCop16
  obtain ⟨CqD', cD', hCqD', hcD', M₀D', hD'F⟩ :=
    hD' Cpr hCprD' CH Cpos Cmom Cop hCH hCpos4 hCmom4 hCop16 qw hqw10003 b hb
  obtain ⟨CqRo, cRo, hCqRo, hcRo, hRoF⟩ := hRo Cpr hCprRo CH Cpos Cmom Cop hCH hCpos4 hCmom4 hCop16 qw hqw10003 b hb
  obtain ⟨Cc, hCc, hPw, -⟩ := hPq qw (by linarith)
  obtain ⟨M₀A, hLive⟩ :=
    live_of_strict hstop hstab hPL ha hab hb' hc0 hc1 hA hCpr1 hCH hCpos4 hCmom4 hCop16 hqw10003 hb
  obtain ⟨M₀S, hStart⟩ :=
    hstop.2 a b' ha hab hb' cstar hc0 hc1 A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos4 hCmom4 hCop16 qw hqw10003 b hb
  -- the constants of Step 1
  set δ : ℝ := Cpos - Cref with hδ
  have hδ0 : 0 < δ := by linarith
  set Bc : ℝ := (Cpos + Cref) ^ 2 * κ * Cc with hBc
  have hqw0 : 0 < qw := by linarith
  obtain ⟨as, has1, has⟩ := exists_split_length (q := qw) (Cpr := Cpr) (B := (1 + qw) ^ qw * Bc) (t := δ / 4)
    hqw0 (by linarith) (by positivity) (by positivity)
  set R : ℝ := (Cref + Cpos) * √CP with hRdef
  set Kε : ℝ := (1 + qw) ^ qw * 4 * R * (as + 1) with hKε
  have hKε0 : 0 ≤ Kε := by positivity
  set ε : ℝ := δ / 4 / (Kε + 1) with hεdef
  have hε0 : 0 < ε := by positivity
  obtain ⟨M₀Ro, hRoF'⟩ := hRoF ε hε0
  refine ⟨max (max Cop CqT) CqR, by positivity, fun D hD => ?_⟩
  have hev := (large_M hCqT hCqR hCqD hCqD' hCqRo hcT hcR hcD hcD' hcRo hCmo hCpo hcmo hcpo hδ0 hD).and
    (eventually_ge_atTop (max (max (max (max M₀mo M₀po) (max M₀T M₀R)) (max (max M₀D M₀D') (max M₀Ro M₀A)))
      (max M₀S 1)))
  obtain ⟨M₀, hM₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨M₀, fun M hM n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW => ?_⟩
  obtain ⟨⟨hnT, hnR, hnD, he, h02, pT, pR, pD, pD', pRo, pH, pMo, pPo, eMo, ePo⟩, hMbig⟩ := hM₀ M hM
  have hMmo : M₀mo ≤ M := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_left _ _)))) hMbig
  have hMpo : M₀po ≤ M := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_left (le_max_right _ _)))) hMbig
  have hMT : M₀T ≤ M := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) hMbig
  have hMR : M₀R ≤ M := le_trans (le_max_of_le_left (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) hMbig
  have hMD : M₀D ≤ M := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (le_max_left _ _)))) hMbig
  have hMD' : M₀D' ≤ M := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_left (le_max_right _ _)))) hMbig
  have hMRo : M₀Ro ≤ M := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))) hMbig
  have hMA : M₀A ≤ M := le_trans (le_max_of_le_left (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))) hMbig
  have hMS : M₀S ≤ M := le_trans (le_max_of_le_right (le_max_left _ _)) hMbig
  have hM1 : 1 ≤ M := le_trans (le_max_of_le_right (le_max_right _ _)) hMbig
  intro S z m H Branch InRange Bounds
  have hM0 : 0 < M := hM1
  have hM1r : (1 : ℝ) ≤ M := Nat.one_le_cast.2 hM1
  have hη0 : 0 ≤ η := by
    rcases hη with h | h
    · rw [h]
    · exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) h.1
  have hη1 : η ≤ 1 := by
    rcases hη with h | h
    · rw [h]; norm_num
    · exact h.2
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS0 : ∀ w v, 0 ≤ walkMatrix c Λ w v := QD.Lib.Walk.walkMatrix_nonneg hc' hdeg
  have hS1 : ∀ w, ∑ v, walkMatrix c Λ w v = 1 := QD.Lib.Walk.walkMatrix_row_sum
  have hSsym : ∀ w v, walkMatrix c Λ w v = walkMatrix c Λ v w := QD.Lib.Walk.walkMatrix_symm
  have hSloc : ∀ w v, walkMatrix c Λ w v ≠ 0 → supDist w.1 v.1 ≤ 1 :=
    QD.Lib.Walk.supDist_le_one_of_walkMatrix_ne_zero
  have hm0 : (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ≠ 0 := by
    have hEA : |E| ≤ max |a| |b'| := abs_le.2 ⟨by
      have := neg_abs_le a
      have := le_max_left |a| |b'|
      linarith, le_trans (le_trans hE2 (le_abs_self b')) (le_max_right _ _)⟩
    have hA2 : max |a| |b'| < 2 := max_lt (abs_lt.2 ⟨ha, by linarith⟩) (abs_lt.2 ⟨by linarith, hb'⟩)
    have hpos := (QD.Lib.Moment.mval_facts hEA hA2 hη0 hη1).2.1
    rw [QD.Lib.Moment.mval_eq] at hpos
    intro h0
    rw [h0, Complex.zero_im] at hpos
    exact lt_irrefl 0 hpos
  set gp : ℝ≥0 → Ω → Λ → ℂ := fun s ω =>
    QD.Lib.BranchSel.branchSel (walkMatrix c Λ) s ⟨E, η⟩ (hermitianBM (walkMatrix c Λ) W s ω) with hgp
  have bT := hTF M hMT n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bR := hRF M hMR n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bD := hDF M hMD n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bD' := hD'F M hMD' n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bRo := hRoF' M hMRo n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bMo := hMoF M hMmo n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bPo := hPoF M hMpo n hn Λ hΛ c hc hdeg E hE1 hE2 η hη Ω mΩ P ℱ W hW gp
  have bH := ham_norm_bound (Λ := Λ) hMax hNets hW hc' hdeg hM0
  dsimp only at bT bR bD bD' bRo bMo bPo
  set t : ℝ := ((n : ℝ) + M) ^ (-D) with ht
  have hnM : (0 : ℝ) < (n : ℝ) + M := by positivity
  have hcard : (Fintype.card Λ : ℝ) = (n : ℝ) ^ 3 := by
    rw [QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ]; push_cast; ring
  have h6 : ((n : ℝ) ^ 3) ^ 2 ≤ ((n : ℝ) + M) ^ (6 : ℝ) := by
    rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) _
  have hexp3 : Real.exp (-(3 * (M : ℝ))) ≤ Real.exp (-(3 * (M : ℝ) ^ (0.96 : ℝ))) := by
    have : (M : ℝ) ^ (0.96 : ℝ) ≤ M := by
      have := Real.rpow_le_rpow_of_exponent_le hM1r (show (0.96 : ℝ) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at this
    exact Real.exp_le_exp.2 (by linarith)
  have hle8 : ∀ {X : ℝ}, 8 * X ≤ t → X ≤ t / 8 := fun h => by rw [le_div_iff₀ (by norm_num), mul_comm]; exact h
  have hN0 : P {ω | ¬ ((∀ i, Continuous fun t => W i t ω) ∧ ∀ i, W i 0 ω = 0)} = 0 := by
    have hcont : ∀ᵐ ω ∂P, ∀ i, Continuous fun t => W i t ω := ae_all_iff.2 fun i => (hW.2.1 i).cont
    have h0 : ∀ᵐ ω ∂P, ∀ i, W i 0 ω = 0 :=
      ae_all_iff.2 fun i => (hW.2.1 i).toIsPreBrownianReal.eval_zero_ae_eq_zero
    exact ae_iff.1 (hcont.and h0)
  have h1 := bT.trans (ENNReal.ofReal_le_ofReal (hle8 (by rw [← mul_assoc]; exact pT n hn)))
  have h2 := bR.trans (ENNReal.ofReal_le_ofReal (hle8 (by rw [← mul_assoc]; exact pR n hn)))
  have h3 := bD.trans (ENNReal.ofReal_le_ofReal (hle8 (by rw [← mul_assoc]; exact pD n hn)))
  have h4 := bD'.trans (ENNReal.ofReal_le_ofReal (hle8 (by rw [← mul_assoc]; exact pD' n hn)))
  have h5 := bRo.trans (ENNReal.ofReal_le_ofReal (hle8 (by rw [← mul_assoc]; exact pRo n hn)))
  have h6' : 4 * (Λ.card : ℝ) ^ 2 * Real.exp (-(3 * (M : ℝ))) ≤ t / 8 := by
    refine hle8 ?_
    rw [← Fintype.card_coe, hcard]
    calc 8 * (4 * ((n : ℝ) ^ 3) ^ 2 * Real.exp (-(3 * (M : ℝ))))
        ≤ 8 * (4 * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(3 * (M : ℝ) ^ (0.96 : ℝ)))) := by gcongr
      _ = (8 * 4) * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(3 * (M : ℝ) ^ (0.96 : ℝ))) := by ring
      _ ≤ t := pH n hn
  have h6 := bH.trans (ENNReal.ofReal_le_ofReal h6')
  have hu : (Fintype.card Λ : ℝ) ^ 2 * (Cmo * Real.exp (-(cmo * M / (1 + Real.log M)))) ≤ t / 8 := by
    refine hle8 ?_
    rw [hcard]
    calc 8 * (((n : ℝ) ^ 3) ^ 2 * (Cmo * Real.exp (-(cmo * M / (1 + Real.log M)))))
        ≤ 8 * (((n : ℝ) + M) ^ (6 : ℝ) * (Cmo * Real.exp (-(cmo * (M : ℝ) ^ (0.96 : ℝ))))) := by gcongr
      _ = (8 * Cmo) * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(cmo * (M : ℝ) ^ (0.96 : ℝ))) := by ring
      _ ≤ t := pMo n hn
  have hv : (Fintype.card Λ : ℝ) ^ 2 * (Cpo * Real.exp (-(cpo * M / (1 + Real.log M)))) ≤ t / 8 := by
    refine hle8 ?_
    rw [hcard]
    calc 8 * (((n : ℝ) ^ 3) ^ 2 * (Cpo * Real.exp (-(cpo * M / (1 + Real.log M)))))
        ≤ 8 * (((n : ℝ) + M) ^ (6 : ℝ) * (Cpo * Real.exp (-(cpo * (M : ℝ) ^ (0.96 : ℝ))))) := by gcongr
      _ = (8 * Cpo) * ((n : ℝ) + M) ^ (6 : ℝ) * Real.exp (-(cpo * (M : ℝ) ^ (0.96 : ℝ))) := by ring
      _ ≤ t := pPo n hn
  refine prob_union_le (ι := Λ) (by positivity) (by positivity) hN0 h1 h2 h3 h4 h5 h6 bMo bPo hu hv ?_
  intro ω hω
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
  obtain ⟨⟨⟨⟨⟨⟨⟨hN, hTω⟩, hRω⟩, hDω⟩, hD'ω⟩, hRoω⟩, hHω⟩, hMPω⟩ := hnot
  obtain ⟨hWc, hW0⟩ := not_not.1 hN
  apply hω
  have hcont : Continuous fun t => hermitianBM (walkMatrix c Λ) W t ω :=
    QD.Lib.BranchRegularity.continuous_hermitianBM (fun ι => hWc ι.toLattice)
  have hHp0 : hermitianBM (walkMatrix c Λ) W 0 ω = 0 := by
    simp only [hermitianBM, hW0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero]
  have hHR : ∀ t, (hermitianBM (walkMatrix c Λ) W t ω).IsHermitian ∧ IsRangeOne (hermitianBM (walkMatrix c Λ) W t ω) :=
    fun t => ⟨QD.Lib.M6Path.isHermitian_input _ _, QD.Lib.RangeOne.isRangeOne_sum_direction _ _⟩
  obtain ⟨⟨hB0, hG0, -⟩, -⟩ := hStart M hMS n hn Λ hΛ c hc hdeg E hE1 hE2 η hη
  have hg0 : gp 0 ω = fun _ => (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) := by
    simp only [hgp, NNReal.coe_zero, hHp0]
    exact branchSel_eq_of_branch hstab hc0 hc1 hΛ hc hdeg hM0 Matrix.isHermitian_zero le_rfl zero_le_one hη0 hB0
  have hstartG : shiftedResolvent (hermitianBM (walkMatrix c Λ) W 0 ω) (walkMatrix c Λ) ((0 : ℝ≥0) : ℝ) ⟨E, η⟩
      (gp 0 ω) = (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) • 1 := by
    rw [hHp0, hg0, NNReal.coe_zero]
    exact hG0
  have hsteps := step_constants (Bc := Bc) (Cpr := Cpr) (R := R) hδ hKε hεdef hCref.le (by linarith) hδ0 hCP.le
    hκ0 hqw0 hqwF has he hKε0
  have hstrict := strict_of_good (walkMatrix c Λ) hS0 hS1 hSsym hSloc hMono hProf hM0 hCpr1 (q := qw)
    (by linarith) hη0 hη1 (by linarith) (by linarith) (by linarith) hCref.le hCP.le hCc.le hε0.le has1 hm0
    (fun h hh x => ((hPw Λ h hh).1 x).2.1) (fun h hh x y => ((hPw Λ h hh).2.1 x y).1)
    (fun h hh x y hf => (hPw Λ h hh).2.2 x y hf)
    (fun u hu0 hu1 hb hh => by
      obtain ⟨hU, hK, hKp⟩ := hRef n Λ hΛ c hc hdeg E hE1 hE2 η hη0 hη1 u hu0 hu1 hb hh
      exact ⟨hU, fun x y => by
        rw [norm_eq_re_of_im_eq_zero (hK x y).1 (hK x y).2.1]
        exact hKp Cpr hCprRef qw (by linarith) x y⟩)
    (fun t => hermitianBM (walkMatrix c Λ) W t ω) (fun t => gp t ω) hstartG
    (fun s hs => lt_of_le_of_lt (not_not.1 hHω s hs) (by norm_num)) (not_not.1 hTω)
    (fun s hs => ⟨((not_not.1 hRω) s hs).1, fun x y => ((not_not.1 hRω) s hs).2 0 (by simp) true x y⟩)
    (not_not.1 hDω) (fun x y => not_not.1 (hMPω x y).1) (fun x y => not_not.1 (hMPω x y).2) (not_not.1 hRoω)
    hnT hnR hnD hsteps.1 hsteps.2
  exact good_path hMono hPL (walkMatrix c Λ) hM1 hCpr1 hqp hqwp hη0 hCop16
    (le_max_of_le_left (le_max_left _ _)) (by positivity) (le_max_left _ _) hCpos0 (le_max_right _ _)
    (le_max_of_le_left (le_max_right _ _)) (rep_le hM1 hCqR.le (le_max_right _ _) h02)
    (fun t => hermitianBM (walkMatrix c Λ) W t ω) (fun t => gp t ω) (not_not.1 hTω)
    (fun s hs => ((not_not.1 hRω) s hs).1) (not_not.1 hD'ω) hstrict
    (hLive M hMA n hn Λ hΛ c hc hdeg E hE1 hE2 η hη _ _ hcont hHp0 hHR (fun u hu => branch_branchSel hη0 hu))
    (fun s hs1 g hg => (branchSel_eq_of_branch hstab hc0 hc1 hΛ hc hdeg hM0 (hHR s).1 s.2 hs1 hη0 hg).symm)

end QD.Initial
