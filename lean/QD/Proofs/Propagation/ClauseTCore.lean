module

public import QD.Proofs.Propagation.ClauseTStrict

/-!
# Proposition 11.1: the bounds of Definition 8.9, the cell bounds and the block bound are strict along a tracked path

proof of Proposition 11.1 ("every inequality that could cause an exit is strict"). At every time `s` of `[s_J, T]` of a
tracked path, with `R = J^{ν₀}`:

* the blocks: `‖(G_s)_{xy}‖ < R²`. The initial event already gives this: its crude bounds (`CrudeBoundsCore`, item (i) of
  Definition 10.2) give `‖(G_{s_J})_{xy}‖ ≤ R · profile ≤ R`, the block change of the stop is at most `J^{-1/4} ≤ 1`, and
  `R ≥ log(n + M) ≥ 2` (`n ≥ J^{90}`), so `R + 1 < R²`. **No stronger initial event is needed.**
* the trace field: `R^{-2} < Im g_s(x) < R²` (`R^{-1} ≤ Im g_{s_J} ≤ R` from the crude bounds, the trace changes by at most the
  block change, and `2R < J^{1/4}` for `J ≥ J₀`);
* at a real parameter, the cell root mean squares: `rmsDeviation Q g_s m < ε_d` and `√(boxMean |Im g_s - Im m|²) < ε_d`
  (`≤ μ + J^{-1/4}`, `μ < ε_d/2`, `J^{-1/4} ≤ C J^{-0.1} ≤ ε_d/2`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Propagation

variable {M : ℕ} {Λ : Finset (Fin 3 → ℤ)} {c : Cond} {U : List ℂ} {η : ℝ} {n : ℕ}
  {J ν₀ R' ε₂ εd μ : ℝ} {𝒢 : Finpartition Λ} {qStar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)} {δ M₁ : ℝ → ℝ}
  {sJ sF T : ℝ≥0} {H : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The block change of the stop at a tracked time, at the canonical branches. -/
lemma tracked_block_change (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0}
    (h1 : sJ ≤ s) (h2 : s ≤ T) {z : ℂ} (hz : z ∈ U) (x y : Λ) :
    matOpNorm (block (resOf (walkMatrix c Λ) (H s) s z - resOf (walkMatrix c Λ) (H sJ) sJ z) x y) ≤
      J ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨-, -, g, g₀, eg, eg₀, -, -, hQ⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hb := hQ.2.2.2.2.2.2.2.2.2.1 z hz x y
  rw [eg z hz, eg₀ z hz] at hb
  exact hb

/-- The trace field changes by at most `J^{-1/4}` along a tracked path. -/
lemma tracked_trace_change (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0}
    (h1 : sJ ≤ s) (h2 : s ≤ T) {z : ℂ} (hz : z ∈ U) (x : Λ) :
    ‖branchOf (walkMatrix c Λ) (H s) s z x - branchOf (walkMatrix c Λ) (H sJ) sJ z x‖ ≤ J ^ (-(1 / 4 : ℝ)) := by
  obtain ⟨-, -, g, g₀, eg, eg₀, hcore, hcore₀, -⟩ := mem_stopSet_branchOf hy hst hM (h2.trans hTF) (hT.1 s h1 h2)
  have hs₁ := solves_of_branch (hcore z hz).1
  have hs₀ := solves_of_branch (hcore₀ z hz).1
  rw [eg z hz] at hs₁
  rw [eg₀ z hz] at hs₀
  rw [hs₁.2 x, hs₀.2 x]
  have e : siteTrace (resOf (walkMatrix c Λ) (H s) s z) x - siteTrace (resOf (walkMatrix c Λ) (H sJ) sJ z) x =
      siteTrace (resOf (walkMatrix c Λ) (H s) s z - resOf (walkMatrix c Λ) (H sJ) sJ z) x := by
    simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
  exact (le_of_eq_of_le (congrArg norm e) (norm_siteTrace_le _ x)).trans
    (tracked_block_change hy hst hM hTF hT h1 h2 hz x x)

/-- `R = J^{ν₀} ≥ 2` (`R ≥ log(n + M)`, `n ≥ J^{90} ≥ 8`). -/
lemma two_le_R {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) : 2 ≤ J ^ ν₀ := by
  have hJ2 := hst.two_le
  have hn : J ^ (90 : ℝ) ≤ n := hst.setup.2.2.2.1
  have h8 : (8 : ℝ) ≤ J ^ (90 : ℝ) := by
    have e : (2 : ℝ) ^ (90 : ℝ) = 2 ^ (90 : ℕ) := Real.rpow_natCast 2 90
    have h := Real.rpow_le_rpow (by norm_num) hJ2 (show (0 : ℝ) ≤ 90 by norm_num)
    rw [e] at h
    have h' : (8 : ℝ) ≤ 2 ^ (90 : ℕ) := by norm_num
    linarith only [h, h']
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hpos : (0 : ℝ) < n + M := by linarith only [hn, h8, hM0]
  have he : Real.exp 2 ≤ n + M := by
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have h3 : Real.exp 1 * Real.exp 1 < 2.7182818286 * 2.7182818286 :=
      mul_lt_mul'' h1 h1 h0.le h0.le
    linarith only [e2, h3, hn, h8, hM0]
  exact ((Real.le_log_iff_exp_le hpos).2 he).trans hst.log_le_R

/-- `R + J^{-1/4} < R²`. -/
lemma add_rpow_lt_sq {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) :
    J ^ ν₀ + J ^ (-(1 / 4 : ℝ)) < (J ^ ν₀) ^ 2 := by
  have hR := two_le_R hst
  have hJ1 : (1 : ℝ) ≤ J := by linarith only [hst.two_le]
  have hq : J ^ (-(1 / 4 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have h2 : 2 * J ^ ν₀ ≤ J ^ ν₀ * J ^ ν₀ := mul_le_mul_of_nonneg_right hR (by linarith only [hR])
  rw [sq]
  linarith only [hR, hq, h2]

/-- **The blocks are strictly below `R²`** along a tracked path (the initial crude bound and the block change). -/
theorem clauseT_block (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0} (h1 : sJ ≤ s) (h2 : s ≤ T)
    {z : ℂ} (hz : z ∈ U) (x y : Λ) : matOpNorm (block (resOf (walkMatrix c Λ) (H s) s z) x y) < (J ^ ν₀) ^ 2 := by
  have hcr := ((init_data hy hst hM hI).2 z hz).2.1
  have hp := QD.Lib.ProfileBounds.profile_le_one (le_trans zero_le_one B.hCpr) (Nat.cast_nonneg q₀)
    (by linarith only [hst.two_le]) x.1 y.1
  have hR := two_le_R hst
  have h0 : matOpNorm (block (resOf (walkMatrix c Λ) (H sJ) sJ z) x y) ≤ J ^ ν₀ :=
    (hcr.2.2 x y).trans (by
      have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ J ^ ν₀ by linarith only [hR])
      rwa [mul_one] at this)
  have hd := tracked_block_change hy hst hM hTF hT h1 h2 hz x y
  have e : block (resOf (walkMatrix c Λ) (H s) s z - resOf (walkMatrix c Λ) (H sJ) sJ z) x y =
      block (resOf (walkMatrix c Λ) (H s) s z) x y - block (resOf (walkMatrix c Λ) (H sJ) sJ z) x y := rfl
  rw [e, QD.Lib.Moment.matOpNorm_eq_norm] at hd
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at h0 ⊢
  have ht := norm_sub_norm_le (block (resOf (walkMatrix c Λ) (H s) s z) x y)
    (block (resOf (walkMatrix c Λ) (H sJ) sJ z) x y)
  linarith only [ht, hd, h0, add_rpow_lt_sq hst]

/-- `2R < J^{1/4}` for `J ≥ J₀` (`ν₀ ≤ 10^{-16}`). -/
lemma two_R_lt (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) {q₀ : ℕ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) : 2 * J ^ ν₀ < J ^ (1 / 4 : ℝ) := by
  have hJ8 := big_of_jZero hy B qStar Cd q₀ further ν₀ hJ
  have hJ1 : (1 : ℝ) ≤ J := le_trans (one_le_pow₀ (by norm_num)) hJ8
  have hν := hst.setup.2.2.1
  have hν' : ν₀ ≤ 1 / 20 := hν.trans (by norm_num)
  have e : J ^ (1 / 4 : ℝ) = J ^ ν₀ * J ^ (1 / 4 - ν₀ : ℝ) := by
    rw [← Real.rpow_add (by linarith only [hJ1])]; ring_nf
  have h5 : J ^ (1 / 5 : ℝ) ≤ J ^ (1 / 4 - ν₀ : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hJ1 (by linarith only [hν'])
  have h64 : (64 : ℝ) ≤ 8 ^ (100000 : ℕ) := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 8 by norm_num) (show 2 ≤ 100000 by norm_num)
    norm_num at this ⊢
    exact this
  have h32 : (32 : ℝ) ≤ J := (show (32 : ℝ) ≤ 64 by norm_num).trans (h64.trans hJ8)
  have hb : (2 : ℝ) < J ^ (1 / 5 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num) h32 (show (0 : ℝ) ≤ 1 / 5 by norm_num)
    have e2 : (32 : ℝ) ^ (1 / 5 : ℝ) = 2 := by
      rw [show (32 : ℝ) = 2 ^ (5 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [e2] at h
    have h33 : (2 : ℝ) < 33 ^ (1 / 5 : ℝ) := by
      rw [← e2]; exact Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    have h33' : (33 : ℝ) ^ (1 / 5 : ℝ) ≤ J ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) ((show (33 : ℝ) ≤ 64 by norm_num).trans (h64.trans hJ8)) (by norm_num)
    linarith only [h33, h33']
  have hR : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (by linarith only [hJ1]) _
  rw [e]
  have := mul_lt_mul_of_pos_left (hb.trans_le h5) hR
  linarith only [this]

/-- **The imaginary parts of the trace field are strictly inside `(R^{-2}, R²)`** along a tracked path. -/
theorem clauseT_im (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hTF : T ≤ sF) (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0}
    (h1 : sJ ≤ s) (h2 : s ≤ T) {z : ℂ} (hz : z ∈ U) (x : Λ) :
    ((J ^ ν₀) ^ 2)⁻¹ < (branchOf (walkMatrix c Λ) (H s) s z x).im ∧
      (branchOf (walkMatrix c Λ) (H s) s z x).im < (J ^ ν₀) ^ 2 := by
  obtain ⟨-, hI0⟩ := init_data hy hst hM hI
  obtain ⟨hb, hcr, -⟩ := hI0 z hz
  have hg := (solves_of_branch hb).2 x
  have hbd := QD.Lib.SiteFacts.im_siteTrace_bounds (M := M) hM (block (resOf (walkMatrix c Λ) (H sJ) sJ z) x x)
    (hcr.2.1 x).1 (hcr.2.1 x).2
  have hb0 : (J ^ ν₀)⁻¹ ≤ (branchOf (walkMatrix c Λ) (H sJ) sJ z x).im ∧
      (branchOf (walkMatrix c Λ) (H sJ) sJ z x).im ≤ J ^ ν₀ := by
    rw [hg]; exact hbd
  have hd := tracked_trace_change hy hst hM hTF hT h1 h2 hz x
  have him : |(branchOf (walkMatrix c Λ) (H s) s z x).im - (branchOf (walkMatrix c Λ) (H sJ) sJ z x).im| ≤
      J ^ (-(1 / 4 : ℝ)) := by
    rw [← Complex.sub_im]; exact (Complex.abs_im_le_norm _).trans hd
  have ha := abs_le.1 him
  have hR := two_le_R hst
  have hRp : 0 < J ^ ν₀ := by linarith only [hR]
  refine ⟨?_, by linarith only [ha.2, hb0.2, add_rpow_lt_sq hst]⟩
  -- `R^{-2} + J^{-1/4} < R^{-1}`: `J^{-1/4} < (2R)⁻¹ ≤ R^{-1} - R^{-2}`
  have h2R := two_R_lt hy hst hJ
  have hJ0 : 0 < J := by linarith only [hst.two_le]
  have eJ : J ^ (-(1 / 4 : ℝ)) = (J ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hJ0.le _
  have hq : J ^ (-(1 / 4 : ℝ)) < (2 * J ^ ν₀)⁻¹ := by
    rw [eJ]; exact inv_strictAnti₀ (by positivity) h2R
  have hk : ((J ^ ν₀) ^ 2)⁻¹ + (2 * J ^ ν₀)⁻¹ ≤ (J ^ ν₀)⁻¹ := by
    have e1 : ((J ^ ν₀) ^ 2)⁻¹ = (J ^ ν₀)⁻¹ * (J ^ ν₀)⁻¹ := by rw [sq, mul_inv]
    have e2 : (2 * J ^ ν₀)⁻¹ = (J ^ ν₀)⁻¹ / 2 := by rw [mul_inv, div_eq_mul_inv, mul_comm]
    have hi : (J ^ ν₀)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hR
    have hi0 : 0 ≤ (J ^ ν₀)⁻¹ := inv_nonneg.2 hRp.le
    have := mul_le_mul_of_nonneg_left hi hi0
    rw [e1, e2]
    linarith only [this]
  linarith only [ha.1, hb0.1, hq, hk]

/-- **The cell root mean squares at a real parameter are strictly below `ε_d`** along a tracked path. -/
theorem clauseT_rms (hy : Hyps) {B : Base} (hst : Standing B c Λ n M J ν₀ η U 𝒢 sJ sF) (hM : 0 < M) {q₀ : ℕ}
    (hI : initAt (walkMatrix c Λ) B.Cpr ν₀ B.Cemp q₀ J μ 𝒢 η U (H sJ)) (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J)
    (hμ : μ ≤ mu0 hy B qStar Cd) (hTF : T ≤ sF)
    (hT : Tracked c U η n J (J ^ ν₀) R' ε₂ εd μ 𝒢 qStar Cd further δ M₁ sJ T sF H) {s : ℝ≥0}
    (h1 : sJ ≤ s) (h2 : s ≤ T) (h0 : η = 0) {z : ℂ} (hz : z ∈ U) {Q : Finset (Fin 3 → ℤ)} (hQ : Q ∈ 𝒢.parts) :
    √(boxMean Q (fun x => ‖(branchOf (walkMatrix c Λ) (H s) s z x).im - (mscBoundary z.re).im‖ ^ 2)) <
        εDist hy B qStar Cd ∧
      rmsDeviation Q (branchOf (walkMatrix c Λ) (H s) s z) (mscBoundary z.re) < εDist hy B qStar Cd := by
  have hrms := ((init_data hy hst hM hI).2 z hz).2.2.2.2.2 h0
  have hJ1 : (1 : ℝ) ≤ J := by linarith only [hst.two_le]
  have hJ0 : 0 ≤ J ^ (-(1 / 4 : ℝ)) := Real.rpow_nonneg (by linarith only [hJ1]) _
  have key := (rmsDeviation_le_add Q (mscBoundary z.re) hJ0
    (tracked_trace_change hy hst hM hTF hT h1 h2 hz)).trans (add_le_add (hrms.1 Q hQ) le_rfl)
  have hp : J ^ (-(1 / 4 : ℝ)) ≤ J ^ (-0.1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ1 (by norm_num)
  have h7 := seven_le_cBig hy B qStar Cd ν₀
  have t2 : J ^ (-0.1 : ℝ) ≤ cBig hy B qStar Cd ν₀ * J ^ (-0.1 : ℝ) :=
    le_mul_of_one_le_left (hJ0.trans hp) (by linarith only [h7])
  have hC := cBig_mul_rpow_le_of_jZero hy B qStar Cd q₀ further ν₀ ν₀ hJ
  have hm := mu_lt_half_εDist hy B qStar Cd hμ
  have hlt : rmsDeviation Q (branchOf (walkMatrix c Λ) (H s) s z) (mscBoundary z.re) < εDist hy B qStar Cd := by
    linarith only [key, hp, t2, hC, hm]
  exact ⟨(cellRmsIm_le Q _ _).trans_lt hlt, hlt⟩

end QD.Propagation
