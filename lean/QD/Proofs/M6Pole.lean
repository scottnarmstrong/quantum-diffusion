module

public import QD.Statements.M2.M2Ito
public import QD.Statements.M2.M2Maximal
public import QD.Statements.M6.M6Bracket
public import QD.Statements.M6.M6Profiles
public import QD.Statements.M6.M6FfChClaim
public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M6.M6NearClaim
public import QD.Statements.M6.M6PoleLevelClaim
public import QD.Statements.M6.M6ToStopClaim
public import QD.Statements.Exist.ExitStopping
public import QD.Statements.Background.BrownianRightCont
public import QD.Statements.Background.ItoFormula
public import QD.Statements.M6.M6Pole
public import QD.Lib.MomentKernel
public import QD.Lib.RangeOne
public import QD.Lib.Walk
public import QD.Lib.NormNearOne
public import QD.Lib.BlockRunLive
public import QD.Lib.BlockRunNumeric
public import QD.Proofs.M6Pole.Assemble
public import QD.Proofs.M6Pole.Rates
public import QD.Lib.BlockRunGoodClosed

/-!
# Lemma 10.10: the pole level of a block

The route (every helper is in `QD/Proofs/M6Pole/`):

* Step 1 ((10.38), (10.39)): `Line`, `Eigen`, `Level`, `Deriv`, `Scalar`, `Second`, `First`, `Blocks`, `Tests`,
  `Moment`, `Point` (the drift and the bracket of the level `λ = F(cZ)` at one time, `c = 1/p`).
* Step 2 (the far interval): `Calc`, `LevDrift`, `Coef`, `FarArith`, `FarPt`, `FarRun` (Itô for `ψ(λ/8C_op)`: `λ < C_op/2` before
  `T_f` off an event of probability `≤ 2exp(-c₁M/(1 + log M))`).
* Step 3 (the near interval): `NearPt`, `NearRun` (Itô for `λ` itself from `T_f`, `∂_s log p ≥ 0`, (10.37): `λ < 3C_op/4`
  off an event of probability `≤ 2exp(-c₂M/(1 + log M))`).
* `Good` (the good set, closed by `QD.Lib.BlockRun.isClosed_good_bounds`), `Facts` (the bounds at one time, the start
  `λ₀ < C_op/4`, the level of `𝒦_{xy}` is `F(c G_{xy})`),
  `Assemble` (`block_path`, the two runs, the union bound), `Rates` (the constants).

Constants: `Cpr₀ = max(C_pr⁰ of M6Bracket, of M6ToStopClaim)`, `q₀ = max(10003, 128(32 C_B + 1))`,
`Cop₀ = max(33, (3072 C_B C_qN)², K₅(1 + 32 C_qN))` with `K₅ = 384·32⁸ C_B C_q' C_mom⁴`, `C = 4`, `c = min(c₁, c₂)`, and `M₀` for the
smallness in `M`. Inputs not used: `M2Maximal`, `M6FfChClaim` (`f*f ≤ Ch` is read from `M6Profiles`), `ExitStopping`.
-/

@[expose] public section

namespace QD.M6Pole

open QD.Lib.BlockRun

open MeasureTheory QD.Lib.M6Path
open scoped NNReal Matrix.Norms.L2Operator

/-- The level claim at `r = 1`. -/
lemma level_one {M : ℕ} {Cop : ℝ} (hlev : ∀ (r : ℝ) (B : Matrix (Fin M) (Fin M) ℂ), 0 < r →
      (∃! lam : ℝ, M6.IsPoleLevel Cop (((r : ℝ) : ℂ) • dilation B) lam) ∧
      ∀ lam : ℝ, M6.IsPoleLevel Cop (((r : ℝ) : ℂ) • dilation B) lam →
        Cop / 16 ≤ lam ∧ lam ≤ Cop / 16 + matOpNorm (((r : ℝ) : ℂ) • dilation B)) (B : Matrix (Fin M) (Fin M) ℂ) :
    (∃! lam : ℝ, M6.IsPoleLevel Cop (dilation B) lam) ∧
      ∀ lam : ℝ, M6.IsPoleLevel Cop (dilation B) lam → Cop / 16 ≤ lam ∧ lam ≤ Cop / 16 + ‖dilation B‖ := by
  have h := hlev 1 B one_pos
  simp only [Complex.ofReal_one, one_smul] at h
  exact h

theorem proof : QD.M2Ito.Stmt → QD.M2Maximal.Stmt → QD.M6Bracket.Stmt → QD.M6Profiles.Stmt → QD.M6FfChClaim.Stmt →
    QD.M6MaximumClaim.Stmt → QD.M6NearClaim.Stmt → QD.M6PoleLevelClaim.Stmt → QD.M6ToStopClaim.Stmt →
    QD.ExitStopping.Stmt → QD.BrownianRightCont.Stmt → QD.ItoFormula.Stmt → QD.M6Pole.Stmt := by
  intro hIto _ hBr hProf _ hMaxC hNear hPL hStop _ hBRC hItoF a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprB, hCprB, hB1⟩ := hBr a b' ha hab hb' cstar hcs hcs' A hA
  obtain ⟨CprT, -, hT1⟩ := hStop.1 a b' ha hab hb' cstar hcs hcs' A hA
  refine ⟨max CprB CprT, hCprB.trans (le_max_left _ _), fun Cpr hCpr CH Cpos hCH hCpos b hb => ?_⟩
  have hCpr1 : 1 ≤ Cpr := (hCprB.trans (le_max_left _ _)).trans hCpr
  have hCpr0 : 0 < Cpr := by linarith
  obtain ⟨CB, hCB, hB2⟩ := hB1 Cpr ((le_max_left _ _).trans hCpr) CH Cpos hCH hCpos
  obtain ⟨Cst, cst, hCst, hcst, hT2⟩ := hT1 Cpr ((le_max_right _ _).trans hCpr)
  obtain ⟨CP, -, hP1⟩ := hProf Cpr hCpr1
  refine ⟨max 10003 (128 * (32 * CB + 1)), le_max_left _ _, fun q hq Cmom hCmom => ?_⟩
  have hq1 : 10003 ≤ q := (le_max_left _ _).trans hq
  have hq128 : 128 * (32 * CB + 1) ≤ q := (le_max_right _ _).trans hq
  have hq40 : 40 ≤ q := by linarith
  have hq0 : 0 < q := by linarith
  have hCm0 : 0 < Cmom := by linarith
  obtain ⟨cqN, CqN, hcqN, hCqN, hN⟩ := hNear Cpr hCpr1 q (by linarith)
  obtain ⟨Cq', hCq', hP2⟩ := hP1 q hq40
  have hK5 : 0 ≤ 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 := by positivity
  refine ⟨max 33 (max ((3072 * CB * CqN) ^ 2) (384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 * (1 + 32 * CqN))),
    lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun Cop hCop => ?_⟩
  have hCop33 : 33 ≤ Cop := (le_max_left _ _).trans hCop
  have hCopA : (3072 * CB * CqN) ^ 2 ≤ Cop := (le_max_left _ _).trans ((le_max_right _ _).trans hCop)
  have hCopK : 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 * (1 + 32 * CqN) ≤ Cop :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hCop)
  have hCop16 : 16 < Cop := by linarith
  have hCop0 : 0 < Cop := by linarith
  obtain ⟨CqB, hCqB, M₀B, hB3⟩ := hB2 Cmom Cop hCmom hCop16 q hq1 b hb
  obtain ⟨CqT, -, M₀T, hT3⟩ := hT2 CH Cpos Cmom Cop hCH hCpos hCmom hCop16 q hq1 b hb
  obtain ⟨M₀S, hS3⟩ := hStop.2 a b' ha hab hb' cstar hcs hcs' A hA Cpr hCpr1 CH Cpos Cmom Cop hCH hCpos hCmom hCop16 q
    hq1 b hb
  obtain ⟨K₀, -, hK₀⟩ := exists_bound_deriv_deriv_trans
  obtain ⟨K₁, hK₁0, hK₁⟩ := deriv_trans_bound
  obtain ⟨M₁, hM₁⟩ := exists_small (tendsto_rpow_neg_nat (p := 0.49) (by norm_num)) (4 * Cst ^ 2 / cst) one_pos
  obtain ⟨M₂, hM₂⟩ := exists_small tendsto_inv_sq_nat (CqB * (1 + CqN)) one_pos
  obtain ⟨M₃, hM₃⟩ := exists_small (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ))
    (192 * CB * Cq' * Cop ^ 3 * (1 + CqN)) one_pos
  obtain ⟨M₄, hM₄⟩ := exists_small tendsto_log_div_nat
    ((1 / 2) * (K₀ / (8 * Cop) / (8 * Cop)) * (2 * (CB * Cop ^ 4 * Cq')) * (1 + 2 * b)) (by norm_num : (0 : ℝ) < 1 / 4)
  set k₁ : ℝ := (K₁ / (8 * Cop)) ^ 2 * (2 * (CB * Cop ^ 4 * Cq')) with hk₁
  set k₂ : ℝ := 2 * (CB * Cop ^ 4 * Cq') with hk₂
  have hk₁0 : 0 < k₁ := by positivity
  have hk₂0 : 0 < k₂ := by positivity
  have hc₁ : 0 < (3 / 4) ^ 2 / (2 * k₁ * (1 + 2 * b)) := by positivity
  have hc₂ : 0 < (Cop / 8) ^ 2 / (2 * k₂ * (1 + 2 * b)) := by positivity
  refine ⟨4, min ((3 / 4) ^ 2 / (2 * k₁ * (1 + 2 * b))) ((Cop / 8) ^ 2 / (2 * k₂ * (1 + 2 * b))), by norm_num,
    lt_min hc₁ hc₂, max M₀B (max M₀T (max M₀S (max M₁ (max M₂ (max M₃ (max M₄ 1)))))),
    fun M hM n hn Λ hΛ cd hcd hdeg E hEa hEb η hη Ω mΩ P ℱ W hW gp => ?_⟩
  intro S z m H G h Live x y
  simp only [max_le_iff] at hM
  obtain ⟨hMB, hMT, hMS, hMa, hMb, hMc, hMd, hM1⟩ := hM
  have hM0 : 0 < M := by omega
  have hMr : (0 : ℝ) < M := Nat.cast_pos.2 hM0
  have hM1r : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hη0 : 0 ≤ η := by
    rcases hη with h0 | h0
    · rw [h0]
    · exact (Real.rpow_nonneg (Nat.cast_nonneg n) _).trans h0.1
  have hη1 : η ≤ 1 := by
    rcases hη with h0 | h0
    · rw [h0]
      norm_num
    · exact h0.2
  -- the level function
  obtain ⟨hlev, ⟨F, hF, hFs⟩, -⟩ := hPL M hM1 Cop hCop16
  have hFs2 : ContDiff ℝ 2 F := hFs.of_le (WithTop.coe_le_coe.2 le_top)
  have hlow : ∀ B, Cop / 16 ≤ F B := fun B => ((level_one hlev B).2 _ (hF B)).1
  have hup : ∀ B, F B ≤ Cop / 16 + ‖dilation B‖ := fun B => ((level_one hlev B).2 _ (hF B)).2
  have hLuniq : ∀ (B : Matrix (Fin M) (Fin M) ℂ) (l₁ l₂ : ℝ), M6.IsPoleLevel Cop (dilation B) l₁ →
      M6.IsPoleLevel Cop (dilation B) l₂ → l₁ = l₂ := fun B _ _ h1 h2 => (level_one hlev B).1.unique h1 h2
  -- no live time
  by_cases hstart : heightLength 1 η ≤ min ((M : ℝ) ^ b) (A * n)
  swap
  · have e : {ω | ¬ ∀ s : ℝ≥0, Live s ω → ∀ lam : ℝ,
        M6.IsPoleLevel Cop (M6.scaledDilation Cpr q (h s) (G s ω) x y) lam → lam ≤ 3 * Cop / 4} = ∅ := by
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
  have hSnorm : ‖cplx S‖ ≤ 1 := QD.Lib.Moment.norm_cplx_walkMatrix_le hcd0 hdeg
  have hm1 : ‖m‖ ≤ 1 := by
    have h := (QD.Lib.Moment.mval_facts (A := |E|) le_rfl (abs_lt.2 ⟨by linarith, by linarith⟩) hη0 hη1).2.2.1
    rw [QD.Lib.Moment.mval_eq] at h
    exact h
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
      PoleBounds D K x y t (shiftedResolvent H' S t z g) := by
    intro t ht0 htT H' hH' hR g hbr hstop
    have ht1 : t ≤ 1 := htT.trans hT1'
    have htη : η = 0 → t < 1 := fun h0 => lt_of_le_of_lt htT (hTη h0)
    have hheight : heightLength (1 - t) η ≤ min ((M : ℝ) ^ b) (A * n) := heightLength_le_of_le_endTime hL0 htT
    obtain ⟨hDb, -, -, hGn, -, -, hU, -, hJn, -⟩ :=
      hT3 M hMT n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight H' hH' hR g hbr hstop
    obtain ⟨-, -, hfar, hnear, hsc, hdr⟩ :=
      hB3 M hMB n hn Λ hΛ cd hcd hdeg E hEa hEb η hη t ht0 ht1 htη hheight H' hH' hR g hbr hstop x y
    refine ⟨base_of_stop D ht1 htT hTb hη0 hbr (fun x => (hDb x).1) hGn hU hJn hstop.2.2.2.1,
      poleBounds_of_bracket D K x y htT (fun h => isFarTime_of_lt x.1 y.1 hCq2 hTb ht0 h)
        (fun h => not_isFarTime_of_gt x.1 y.1 hCq2 hTb h htT hT0) (hstop.2.2.2.2.2.2.1 x y)
        (fun h => ⟨(hfar h).1, (hfar h).2.1⟩) (fun h => ⟨(hnear h).1, (hnear h).2.1⟩) hsc hdr⟩
  have huniq : ∀ t : ℝ, t ≤ D.T → ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → ∀ g g' G G' J J',
      D.Base t H' g G J → D.Base t H' g' G' J' → g = g' :=
    fun t ht H' hH' g g' G G' J J' h1 h2 => h1.unique D hM0 hSnorm
      (QD.Lib.Walk.walkMatrix_nonneg hcd0 hdeg) (fun x => QD.Lib.Walk.walkMatrix_row_sum x) hη0 hcst
      (Real.rpow_nonneg hMr.le _) (hM₁ M hMa) hm2 (ht.trans hT1') (fun h0 => lt_of_le_of_lt ht (hTη h0)) (len_sq D ht (by linarith))
      (by linarith) hH' h2
  -- the start
  obtain ⟨⟨hB0, hG0, hSb0⟩, -⟩ := hS3 M hMS n hn Λ hΛ cd hcd hdeg E hEa hEb η hη
  have hc0 := hcond 0 le_rfl hT0 0 Matrix.isHermitian_zero (fun x y _ _ => by ext i j; rfl) (fun _ => m) hB0 hSb0
  have hstartD : ((0 : ℝ), (0 : CubeDirection Λ M → ℝ)) ∈ D.good (goodP D K x y) := by
    refine ⟨⟨le_rfl, hT0⟩, fun _ => m, _, _, ?_, hc0.1.invJ, hc0.2⟩
    change D.Base 0 (input D.S 0) _ _ _
    rw [input_zero]
    exact hc0.1
  have h0 : ∀ g G J, D.Base 0 0 g G J →
      F (cInv Cpr q η x.1 y.1 0 • Matrix.of (blockL x y (Matrix.of.symm G))) < Cop / 4 := by
    intro g G' J hB
    have hg : g = fun _ => m := huniq 0 hT0 0 Matrix.isHermitian_zero _ _ _ _ _ _ hB hc0.1
    have hG' : G' = shiftedResolvent 0 S 0 z g :=
      (hB.spec D hη0 hcst (D.len_pos hTb 0) zero_le_one fun h => lt_of_le_of_lt hT0 (hTη h)).1
    rw [hG', hg, hG0]
    exact start_level hup hCop16 hm1 hCpr0 hq40 (by linarith) x y
  have hW' := hBRC Ω mΩ P ℱ _ W hW
  -- the far interval
  set Tf : ℝ≥0 := (farTime T Cpr q η x.1 y.1).toNNReal with hTfdef
  have hTfN : (Tf : ℝ) = farTime T Cpr q η x.1 y.1 := Real.coe_toNNReal _ (farTime_nonneg x.1 y.1 hT0)
  have hTfT : (Tf : ℝ) ≤ T := hTfN ▸ farTime_le x.1 y.1
  -- the near times
  obtain ⟨hFi, hFb⟩ := (hN η x.1 y.1 hη0 hη1).2 T hT1' hTb
  -- the smallness of the constants
  have hCop1 : 1 ≤ Cop := by linarith
  have hC5 : Cop ≤ Cop ^ 5 := le_self_pow₀ hCop1 (by norm_num)
  have hK5C : 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 ≤ Cop :=
    (le_mul_of_one_le_right hK5 (by linarith)).trans hCopK
  have hK5d : 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5 ≤ 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 :=
    div_le_self hK5 (by linarith)
  have hK5one : 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5 ≤ 1 :=
    (div_le_one (by positivity)).2 (hK5C.trans hC5)
  have hsmall : CqB / (M : ℝ) ^ 2 + 192 * CB * Cq' * Cop ^ 3 / M +
      384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5 ≤ 3 * Cop := by
    have h2 := hM₂ M hMb
    have h3 := hM₃ M hMc
    have e2 : CqB / (M : ℝ) ^ 2 ≤ CqB * (1 + CqN) * ((M : ℝ) ^ 2)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hCqB.le (by linarith)) (by positivity)
    have e3 : 192 * CB * Cq' * Cop ^ 3 / M ≤ 192 * CB * Cq' * Cop ^ 3 * (1 + CqN) * (M : ℝ)⁻¹ := by
      rw [div_eq_mul_inv]
      have : 0 ≤ 192 * CB * Cq' * Cop ^ 3 := by positivity
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right this (by linarith)) (by positivity)
    linarith
  have hsmallN : (CqB / (M : ℝ) ^ 2 + 96 * CB * √Cop + 192 * CB * Cop ^ 3 * Cq' / M +
      384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5) * CqN ≤ Cop / 8 := by
    have h2 := hM₂ M hMb
    have h3 := hM₃ M hMc
    have hsq : 3072 * CB * CqN ≤ √Cop := by
      have := Real.abs_le_sqrt hCopA
      rwa [abs_of_nonneg (by positivity)] at this
    have hss : √Cop * √Cop = Cop := Real.mul_self_sqrt hCop0.le
    have t1 : CqB / (M : ℝ) ^ 2 * CqN ≤ Cop / 32 := by
      have e : CqB / (M : ℝ) ^ 2 * CqN ≤ CqB * (1 + CqN) * ((M : ℝ) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv, mul_right_comm]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hCqB.le) (by positivity)
      linarith
    have t2 : 96 * CB * √Cop * CqN ≤ Cop / 32 := by
      have hp := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg Cop)
      rw [hss] at hp
      have e : 96 * CB * √Cop * CqN = 3072 * CB * CqN * √Cop / 32 := by ring
      rw [e]
      linarith
    have t3 : 192 * CB * Cop ^ 3 * Cq' / M * CqN ≤ Cop / 32 := by
      have e : 192 * CB * Cop ^ 3 * Cq' / M * CqN ≤ 192 * CB * Cq' * Cop ^ 3 * (1 + CqN) * (M : ℝ)⁻¹ := by
        have : 0 ≤ 192 * CB * Cq' * Cop ^ 3 * (M : ℝ)⁻¹ := by positivity
        calc 192 * CB * Cop ^ 3 * Cq' / M * CqN = 192 * CB * Cq' * Cop ^ 3 * (M : ℝ)⁻¹ * CqN := by ring
          _ ≤ 192 * CB * Cq' * Cop ^ 3 * (M : ℝ)⁻¹ * (1 + CqN) := mul_le_mul_of_nonneg_left (by linarith) this
          _ = _ := by ring
      linarith
    have t4 : 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5 * CqN ≤ Cop / 32 := by
      have h1 := mul_le_mul_of_nonneg_right hK5d hCqN.le
      have e : 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 * (1 + 32 * CqN) =
          384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 + 32 * (384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 * CqN) := by ring
      linarith
    have e : (CqB / (M : ℝ) ^ 2 + 96 * CB * √Cop + 192 * CB * Cop ^ 3 * Cq' / M +
        384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5) * CqN = CqB / (M : ℝ) ^ 2 * CqN + 96 * CB * √Cop * CqN +
          192 * CB * Cop ^ 3 * Cq' / M * CqN + 384 * 32 ^ 8 * CB * Cq' * Cmom ^ 4 / Cop ^ 5 * CqN := by ring
    rw [e]
    linarith
  have hsmallF : (1 / 2) * (K₀ / (8 * Cop) / (8 * Cop)) * (2 * (CB * Cop ^ 4 * Cq' / M)) *
      ((1 + 2 * b) * (1 + Real.log M)) ≤ 1 / 4 := by
    have h4 := hM₄ M hMd
    have e : (1 / 2) * (K₀ / (8 * Cop) / (8 * Cop)) * (2 * (CB * Cop ^ 4 * Cq' / M)) * ((1 + 2 * b) * (1 + Real.log M)) =
        (1 / 2) * (K₀ / (8 * Cop) / (8 * Cop)) * (2 * (CB * Cop ^ 4 * Cq')) * (1 + 2 * b) * ((1 + Real.log M) / M) := by
      ring
    rw [e]
    linarith
  have hbb := block_bound (K := K) (Tf := Tf) (F := F) hIto hItoF hMaxC hcs hcs' ha hab hb' hΛ cd hcd hdeg hM0 D rfl
    ⟨hEa, hEb⟩ hη0 hη1 hT1' hTb hTη hcst hCpr0 hq40 hq128 hCB hCqB.le hCop16 x y
    (D.isClosed_good hTb hCst.le _ hlenB hm2 _ (by
      refine (congrArg IsClosed ?_).mpr (isClosed_good_bounds D K hCpr0 hq0 hTb x y
        QD.Lib.BranchRegularity.continuous_matOpNorm (K.Cop ^ 2) (K.Cop ^ (3 / 2 : ℝ)))
      ext u
      simp only [goodP, Set.mem_inter_iff, Set.mem_ofPred_eq]
      exact and_congr_right fun _ => ⟨fun h => ⟨h.mom, h.scalar, h.drift, h.far, h.near⟩,
        fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩)) hstartD huniq hF hFs2 hlow
    hLuniq h0 hW hW' hK₀ hK₁ hK₁0 hTfN hTfT
    (fun s hs0 hs => hP2.2 η s x.1 y.1 hη0 (by linarith) (isFarTime_of_lt x.1 y.1 hCq2 hTb hs0 (hTfN ▸ hs)))
    hCq'
    (fun t ht0 htT => by
      have hc := ((hP2.1 Λ (heightLength (1 - t) η) (inv_sqrt_two_le ht0 hη1 (by linarith))).2.1 x.1 y.1).1
      refine le_trans (le_of_eq ?_) hc
      exact Finset.sum_coe_sort Λ (fun u => M6.sqProfile Cpr q (heightLength (1 - t) η) x.1 u *
        M6.sqProfile Cpr q (heightLength (1 - t) η) u y.1))
    (measurableSet_near Cpr q η x.1 y.1 T) (hTfN ▸ Ioc_farTime_subset x.1 y.1 hCq2 hTb hT0) hFi hFb
    (fun s hs => by
      have hb' : 0 < 1 - s + η := by linarith [hs.2.1]
      have hp := profAt_pos x.1 y.1 hCq1 hb'
      have hl := heightLength_pos' hb'
      exact add_nonneg (div_nonneg hl.le hp.le) (div_nonneg (Real.rpow_nonneg hl.le _) (Real.sqrt_nonneg _)))
    hsmall hsmallN hL0 (heightLength_le_of_le_endTime hL0 le_rfl) hb.le (min_le_left _ _) hsmallF gp Live
    (fun s ω hs => by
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
  have hlog1 : 0 < 1 + Real.log M := by
    have := Real.log_nonneg hM1r
    linarith
  have e1 := rate_le (v := 3 / 4) (c := min ((3 / 4) ^ 2 / (2 * k₁ * (1 + 2 * b)))
    ((Cop / 8) ^ 2 / (2 * k₂ * (1 + 2 * b)))) hk₁0 hb.le hMr hlog1
    (A := (K₁ / (8 * Cop)) ^ 2 * (2 * (CB * Cop ^ 4 * Cq' / M)) * ((1 + 2 * b) * (1 + Real.log M))) (by ring)
    (min_le_left _ _)
  have e2 := rate_le (v := Cop / 8) (c := min ((3 / 4) ^ 2 / (2 * k₁ * (1 + 2 * b)))
    ((Cop / 8) ^ 2 / (2 * k₂ * (1 + 2 * b)))) hk₂0 hb.le hMr hlog1
    (A := 2 * (CB * Cop ^ 4 * Cq' / M) * ((1 + 2 * b) * (1 + Real.log M))) (by ring) (min_le_right _ _)
  refine (add_le_add (ENNReal.ofReal_le_ofReal e1) (ENNReal.ofReal_le_ofReal e2)).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end QD.M6Pole
