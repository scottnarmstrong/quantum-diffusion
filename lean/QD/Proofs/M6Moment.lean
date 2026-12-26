module

public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M2.M2Schatten
public import QD.Statements.M6.M6Bracket
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6NearClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.SchattenInequalities
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.M6.M6Moment
public import QD.Lib.Semicircle
public import QD.Lib.RangeOne
public import QD.Lib.Walk
public import QD.Lib.NormNearOne
public import QD.Proofs.M6Moment.Assemble
public import QD.Proofs.M6Moment.Deter
public import QD.Proofs.M6Moment.Live
public import QD.Proofs.M6Moment.Numeric
public import QD.Proofs.M6Moment.FarDrift

/-!
# Lemma 10.9: the Schatten moment of a block

Constants: `Cpr₀` of `M6Bracket` and `M6ToStopClaim`; `q₀ = max(10003, 128(8 C_S C_B + 1))`; `Cmom₀ = max(64, X⁴)` with
`X = 128 C_S C_B C_q/c_q` (near claim); `C = 4`, `c` the smaller rate of the two runs; `M₀` for the smallness in `M`. Per block
`(x, y)`: the end `T` of the live times, the end `T_f` of the far interval, the setup of the path, and `block_bound`.
-/

@[expose] public section

namespace QD.M6Moment

open QD.Lib.BlockRun

open MeasureTheory QD.Lib.M6Path
open scoped NNReal Matrix.Norms.L2Operator

theorem proof : QD.M2Ito.Stmt → QD.M2Maximal.Stmt → QD.M2Schatten.Stmt → QD.M6Bracket.Stmt → QD.M6Profiles.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6NearClaim.Stmt → QD.M6ToStopClaim.Stmt → QD.ExitStopping.Stmt →
    QD.SchattenInequalities.Stmt → QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.M6Moment.Stmt := by
  intro hIto _ hSch hBr hProf hMaxC hNear hStop _ _ hBRC hItoF a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprB, hCprB, hB1⟩ := hBr a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, -, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CprB CprT, hCprB.trans (le_max_left _ _), fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprB.trans (le_max_left _ _)).trans hCpr
  have hCpr0 : 0 < Cpr := by linarith
  obtain ⟨CB, hCB, hB2⟩ := hB1 Cpr ((le_max_left _ _).trans hCpr) CH Cpos hCH hCpos
  obtain ⟨Cst, cst, hCst, hcst, hT2⟩ := hT1 Cpr ((le_max_right _ _).trans hCpr)
  obtain ⟨CS, hCS, hS⟩ := hSch
  obtain ⟨CP, -, hP1⟩ := hProf Cpr hCpr1
  refine ⟨max 10003 (128 * (8 * CS * CB + 1)), le_max_left _ _, fun q hq => ?_⟩
  have hq1 : 10003 ≤ q := (le_max_left _ _).trans hq
  have hq128' : 128 * (8 * CS * CB + 1) ≤ q := (le_max_right _ _).trans hq
  have hq40 : 40 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  obtain ⟨cqN, CqN, hcqN, hCqN, hN⟩ := hNear Cpr hCpr1 q (by linarith)
  obtain ⟨Cq', hCq', hP2⟩ := hP1 q hq40
  have hX0 : 0 ≤ 128 * CS * CB * CqN / cqN := by positivity
  refine ⟨max 64 ((128 * CS * CB * CqN / cqN) ^ 4), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun Cmom hCmom Cop hCop => ?_⟩
  have hCm64 : 64 ≤ Cmom := (le_max_left _ _).trans hCmom
  have hCmX : (128 * CS * CB * CqN / cqN) ^ 4 ≤ Cmom := (le_max_right _ _).trans hCmom
  have hCm4 : 4 < Cmom := by linarith
  have hCm0 : 0 < Cmom := by linarith
  have hCop0 : 0 < Cop := by linarith
  obtain ⟨CqB, hCqB, M₀B, hB3⟩ := hB2 Cmom Cop hCm4 hCop q hq1 b hb
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCm4 hCop q hq1 b hb
  obtain ⟨M₀S, hS3⟩ := hStop.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCm4 hCop q hq1
    b hb
  obtain ⟨K₀, -, hK₀⟩ := exists_bound_deriv_deriv_trans
  obtain ⟨K₁', hK₁'0, hK₁'⟩ := exists_bound_deriv_trans
  have hK₁0 : 0 < K₁' + 1 := by linarith
  obtain ⟨M₁, hM₁⟩ := exists_small (tendsto_rpow_neg_nat (p := 0.49) (by norm_num)) (4 * Cst ^ 2 / cst) one_pos
  obtain ⟨M₂, hM₂⟩ := exists_small tendsto_inv_sq_nat (2 * CqB / √Cmom) one_pos
  obtain ⟨M₃, hM₃⟩ := exists_small tendsto_log_div_nat
    ((1 / 2) * K₀ * (4 * (CB * Cop ^ 4 * Cq') / Cmom) * (1 + 2 * b)) (by norm_num : (0 : ℝ) < 1 / 4)
  obtain ⟨M₄, hM₄⟩ := exists_small tendsto_inv_sq_nat (2 * √Cmom * CqB * CqN / cqN) (show 0 < Cmom / 16 by positivity)
  have hc₁ : 0 < 9 * Cmom / (128 * (K₁' + 1) ^ 2 * CB * Cop ^ 4 * Cq' * (1 + 2 * b)) := by positivity
  have hc₂ : 0 < Cmom * cqN ^ 2 / (128 * CB * Cop ^ 4 * Cq' * CqN) := by positivity
  refine ⟨4, min (9 * Cmom / (128 * (K₁' + 1) ^ 2 * CB * Cop ^ 4 * Cq' * (1 + 2 * b)))
    (Cmom * cqN ^ 2 / (128 * CB * Cop ^ 4 * Cq' * CqN)), by norm_num, lt_min hc₁ hc₂,
    max M₀B (max M₀T (max M₀S (max M₁ (max M₂ (max M₃ (max M₄ 2)))))),
    fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  intro S z m H G h Live f x y
  simp only [max_le_iff] at hM
  obtain ⟨hMB, hMT, hMS, hMa, hMb, hMc, hMd, hM2⟩ := hM
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]
      norm_num
    · exact h0.2
  -- no live time
  by_cases hstart : heightLength 1 η ≤ min ((M : ℝ) ^ b) (A * n)
  swap
  · have e : {ω | ¬ ∀ s : ℝ≥0, Live s ω → M6.blockMoment (G s ω) x y ≤ Cmom / 2 * f s x y} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hω fun s hs => absurd ?_ hstart
      have h1 := (hs 0 zero_le).2.2.1
      change heightLength (1 - ((0 : ℝ≥0) : ℝ)) η ≤ _ at h1
      rwa [NNReal.coe_zero, sub_zero] at h1
    rw [e, measure_empty]
    exact zero_le
  have hL0 : 0 < min ((M : ℝ) ^ b) (A * n) := lt_of_lt_of_le (heightLength_pos 1 η (by linarith)) hstart
  have hT0 := endTime_nonneg hL0 hη0 hstart
  have hT1' : endTime (min ((M : ℝ) ^ b) (A * n)) η ≤ 1 := min_le_left _ _
  have hTb : 0 < 1 - endTime (min ((M : ℝ) ^ b) (A * n)) η + η := endTime_base hL0
  have hTη := endTime_lt _ η hL0
  -- the walk and the semicircle value
  have hcd0 : ∀ x j, 0 ≤ cd x j := fun x j => hcs.le.trans (hcd x j)
  have hS0 : ∀ x y, 0 ≤ S x y := fun x y => QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg x y
  have hS1 : ∀ x, ∑ y, S x y = 1 := fun x => QD.Lib.Walk.walkMatrix_row_sum x
  have hSnorm : ‖cplx S‖ ≤ 1 := QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic S
    (fun x y => QD.Lib.Walk.walkMatrix_symm x y) hS0 hS1
  have hm1 : ‖m‖ ≤ 1 := by
    have hE : |E| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨hroot, hsign, hm0, -⟩ := QD.Lib.Semicircle.param_root hE hη0 true z m rfl rfl
    have hzim : |z.im| ≤ 1 := by
      change |η| ≤ 1
      rw [abs_of_nonneg hη0]
      exact hη1
    exact (QD.Lib.Semicircle.root_bounds (A := |E|) hroot le_rfl hE hzim hsign hm0).1
  -- the setup of the block
  have hCq2 : 0 < Cpr * q ^ 2 := by positivity
  have hCq1 : 0 < Cpr * q := by positivity
  set T := endTime (min ((M : ℝ) ^ b) (A * n)) η with hTdef
  set D : Setup Λ M := ⟨S, z, m, T, (M : ℝ) ^ (-0.49 : ℝ), cst, Cst⟩ with hD
  set K : Consts := ⟨Cpr, q, Cmom, Cop, CB, CqB, farTime T Cpr q η x.1 y.1⟩ with hK
  have hε1 : (M : ℝ) ^ (-0.49 : ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hM1r (by norm_num)
  have hm2 : ∀ g : Λ → ℂ, (∀ x, ‖g x - D.m‖ ≤ D.ε) → ‖g‖ ≤ 2 :=
    QD.Lib.NormNearOne.norm_le_two hm1 hε1
  have hlenB : ∀ t, D.len t ≤ min ((M : ℝ) ^ b) (A * n) := fun t => by
    unfold Setup.len
    exact heightLength_le_of_le_endTime hL0 (min_le_right t T)
  have hcond : ∀ t : ℝ, 0 ≤ t → t ≤ T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → IsRangeOne H' →
      ∀ g : Λ → ℂ, (if 0 < η then IsUpperSolution H' S t z g else IsPositiveBranch H' S t E g) →
      M6.StoppingBounds S Cpr q CH Cpos Cmom Cop t η z m H' g →
      D.Base t H' g (shiftedResolvent H' S t z g) (traceSolve S t (shiftedResolvent H' S t z g)) ∧
      Bounds D K x y t (shiftedResolvent H' S t z g) := by
    intro t ht0 htT H' hH' hR g hbr hstop
    have ht1 : t ≤ 1 := htT.trans hT1'
    have htη : η = 0 → t < 1 := fun h0 => lt_of_le_of_lt htT (hTη h0)
    have hheight : heightLength (1 - t) η ≤ min ((M : ℝ) ^ b) (A * n) := heightLength_le_of_le_endTime hL0 htT
    obtain ⟨hDb, -, -, hGn, -, -, hU, -, hJn, -⟩ :=
      hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight H' hH' hR g hbr hstop
    obtain ⟨-, -, hfar, hnear, hsc, hdr⟩ :=
      hB3 M hMB n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight H' hH' hR g hbr hstop x y
    refine ⟨base_of_stop D ht1 htT hTb hη0 hbr (fun x => (hDb x).1) hGn hU hJn hstop.2.2.2.1,
      bounds_of_bracket D K x y htT (fun h => isFarTime_of_lt x.1 y.1 hCq2 hTb ht0 h)
        (fun h => not_isFarTime_of_gt x.1 y.1 hCq2 hTb h htT hT0) (hstop.2.2.2.2.2.2.1 x y) hfar hnear hsc hdr⟩
  have huniq : ∀ t : ℝ, t ≤ D.T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Base t H' g G J → D.Base t H' g' G' J' → g = g' :=
    fun t ht H' hH' g g' G G' J J' h1 h2 => h1.unique D hM0 hSnorm hS0 hS1 hη0 hcst (Real.rpow_nonneg hMr.le _)
      (hM₁ M hMa) hm2 (ht.trans hT1') (fun h0 => lt_of_le_of_lt ht (hTη h0)) (len_sq D ht (by linarith))
      (by linarith) hH' h2
  -- the start
  obtain ⟨⟨hB0, hG0, hSb0⟩, -⟩ := hS3 M hMS n hn Λ hΛ cd hcd hdeg E hEa hEb η hη
  have hc0 := hcond 0 le_rfl hT0 0 Matrix.isHermitian_zero (fun x y _ _ => by ext i j; rfl) (fun _ => m) hB0 hSb0
  have hstartD : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good (goodF D K x y) := by
    refine ⟨⟨le_rfl, hT0⟩, fun _ => m, _, _, ?_, hc0.1.invJ, hc0.2⟩
    change D.Base 0 (input D.S 0) _ _ _
    rw [input_zero]
    exact hc0.1
  have h0 : ∀ g G J, D.Base 0 0 g G J →
      normMoment (blockL x y (Matrix.of.symm G)) ≤ Cmom * profAt Cpr q η x.1 y.1 0 / 32 := by
    intro g G' J hB
    have hg : g = fun _ => m := huniq 0 hT0 0 Matrix.isHermitian_zero _ _ _ _ _ _ hB hc0.1
    have hG' : G' = shiftedResolvent 0 S 0 z g :=
      (hB.spec D hη0 hcst (D.len_pos hTb 0) zero_le_one fun h => lt_of_le_of_lt hT0 (hTη h)).1
    rw [hG', hg, hG0]
    exact start_bound hM0 hm1 hCm64 hCq1 (by linarith) x y
  -- the Schatten functional
  obtain ⟨hi, hii, hiii⟩ := hS 8 (by norm_num) (Fin M) (Fin M)
  have hW' := hBRC Ω mΩ P ℱ _ W hW
  have hWc' : IsBrownianFamily P ℱ.rightCont (fun ι : CubeDirection Λ M => W ι.toLattice) :=
    QD.Lib.ItoTools.brownian_subfamily hW' QD.Lib.toLattice_injective
  -- the far interval
  set Tf : ℝ≥0 := (farTime T Cpr q η x.1 y.1).toNNReal with hTfdef
  have hTfN : (Tf : ℝ) = farTime T Cpr q η x.1 y.1 := Real.coe_toNNReal _ (farTime_nonneg x.1 y.1 hT0)
  have hTfT : (Tf : ℝ) ≤ T := hTfN ▸ farTime_le x.1 y.1
  -- the near times
  obtain ⟨hFi, hFb⟩ := (hN η x.1 y.1 hη0 hη1).2 T hT1' hTb
  have hbb := block_bound (K := K) (Tf := Tf) (ℓ := (supDist x.1 y.1 : ℝ)) hIto hItoF hMaxC hcs hcs' ha hab hb' hΛ cd
    hcd hdeg hM0 D rfl ⟨hEa, hEb⟩ hη0 hη1 hT1' hTb hTη hcst hCpr0 hq40 hCm0 hCB hCqB.le hCop0 x y
    (D.isClosed_good hTb hCst.le _ hlenB hm2 _ (isClosed_goodF D K hCpr0 hq0 hTb x y)) hstartD huniq h0
    (fun Z => by
      obtain ⟨L', Γ, h1, h2, -, h4⟩ := hi Z
      exact ⟨L', Γ, h1, h2, h4⟩) hCS.le (fun B Z hZ => hii (CubeDirection Λ M) B Z hZ) hW hW'
    (fun s₀ σ hσ Z N DZ B h1 h2 h4 h5 => hiii Ω mΩ P ℱ.rightCont (CubeDirection Λ M) (fun ι => W ι.toLattice) hWc' s₀ σ
      hσ Z N DZ B h1 h2 h4 h5)
    hK₀ (fun r => (hK₁' r).trans (by linarith)) hK₁0 hTfN hTfT
    (fun s hs0 hs => hP2.2 η s x.1 y.1 hη0 (by linarith) (isFarTime_of_lt x.1 y.1 hCq2 hTb hs0 (hTfN ▸ hs)))
    hCq'
    (fun t ht0 htT => by
      have hc := ((hP2.1 Λ (heightLength (1 - t) η) (inv_sqrt_two_le ht0 hη1 (by linarith))).2.1 x.1 y.1).1
      refine le_trans (le_of_eq ?_) hc
      exact Finset.sum_coe_sort Λ (fun u => M6.sqProfile Cpr q (heightLength (1 - t) η) x.1 u *
        M6.sqProfile Cpr q (heightLength (1 - t) η) u y.1))
    hcqN (Nat.cast_nonneg _)
    (fun s h1 h2 => by
      have hs0 : 0 ≤ s := (farTime_nonneg x.1 y.1 hT0).trans (hTfN ▸ h1.le)
      obtain ⟨-, h₁, h₂⟩ := (hN η x.1 y.1 hη0 hη1).1 s hs0 (h2.trans hT1') (by linarith)
        (not_isFarTime_of_gt x.1 y.1 hCq2 hTb (hTfN ▸ h1) h2 hT0)
      exact ⟨h₁, h₂⟩)
    (measurableSet_near Cpr q η x.1 y.1 T) (hTfN ▸ Ioc_farTime_subset x.1 y.1 hCq2 hTb hT0) hFi hFb
    (fun s hs => by
      have hb : 0 < 1 - s + η := by linarith [hs.2.1]
      have hp := profAt_pos x.1 y.1 hCq1 hb
      have hl := heightLength_pos' hb
      exact add_nonneg (div_nonneg hl.le hp.le) (div_nonneg (Real.rpow_nonneg hl.le _) (Real.sqrt_nonneg _)))
    (by
      have h := hM₂ M hMb
      have e : 2 * (CqB / (M : ℝ) ^ 2) / √Cmom = 2 * CqB / √Cmom * ((M : ℝ) ^ 2)⁻¹ := by ring
      rw [e]
      linarith)
    hL0 (heightLength_le_of_le_endTime hL0 hTfT) hb.le (min_le_left _ _)
    (by
      have h := hM₃ M hMc
      have e : (1 / 2) * K₀ * (4 * (CB * Cop ^ 4 * Cq' / M) / Cmom) * ((1 + 2 * b) * (1 + Real.log M)) =
          (1 / 2) * K₀ * (4 * (CB * Cop ^ 4 * Cq') / Cmom) * (1 + 2 * b) * ((1 + Real.log M) / M) := by ring
      rw [e]
      linarith)
    (by
      have h := hM₄ M hMd
      have hq := mul_rpow_three_quarters_le hX0 hCmX
      have e : (2 * √Cmom * (CqB / (M : ℝ) ^ 2) + 8 * CS * CB * Cmom ^ (3 / 4 : ℝ)) / cqN * CqN =
          2 * √Cmom * CqB * CqN / cqN * ((M : ℝ) ^ 2)⁻¹ +
            128 * CS * CB * CqN / cqN * Cmom ^ (3 / 4 : ℝ) / 16 := by
        field_simp
        ring
      rw [e]
      linarith)
    gp Live (fun s ω hs => by
      have hsT : (s : ℝ) ≤ T := by
        obtain ⟨h1, h2, h3, -⟩ := hs s le_rfl
        exact le_endTime hL0 hη0 h1 h2 h3
      refine ⟨hsT, fun u hu => ?_⟩
      obtain ⟨-, -, -, h4, h5⟩ := hs u hu
      have huT : (u : ℝ) ≤ T := (NNReal.coe_le_coe.2 hu).trans hsT
      obtain ⟨hB, hBd⟩ := hcond u u.coe_nonneg huT (hermitianBM S W u ω) (isHermitian_input _ _)
        (QD.Lib.RangeOne.isRangeOne_sum_direction _ _) (gp u ω) h4 h5
      exact ⟨_, _, hB, hB.invJ, hBd⟩)
  refine hbb.trans ?_
  have hlog1 : 1 ≤ 1 + Real.log M := by
    have := Real.log_nonneg hM1r
    linarith
  have e1 := far_exp_le (c := min (9 * Cmom / (128 * (K₁' + 1) ^ 2 * CB * Cop ^ 4 * Cq' * (1 + 2 * b)))
    (Cmom * cqN ^ 2 / (128 * CB * Cop ^ 4 * Cq' * CqN))) hK₁0 hCB hCop0 hCq' hCm0 hb.le hMr (by linarith)
    (min_le_left _ _)
  have e2 := near_exp_le (c := min (9 * Cmom / (128 * (K₁' + 1) ^ 2 * CB * Cop ^ 4 * Cq' * (1 + 2 * b)))
    (Cmom * cqN ^ 2 / (128 * CB * Cop ^ 4 * Cq' * CqN))) (ℓ := (supDist x.1 y.1 : ℝ)) hCB hCop0 hCq' hCm0 hcqN hCqN
    (Nat.cast_nonneg _) hMr hlog1 (lt_min hc₁ hc₂).le (min_le_right _ _)
  refine (add_le_add (ENNReal.ofReal_le_ofReal e1) (ENNReal.ofReal_le_ofReal e2)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QD.M6Moment
