module

public import QD.Proofs.M6ToStopClaim.Jacobian

/-!
# The start of the path (§10.2)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ComplexOrder Topology
open Finset

namespace QD.M6ToStopClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The start of the path -/

lemma block_smul_one (m : ℂ) (x y : Λ) :
    block (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) x y = if x = y then m • 1 else 0 := by
  ext a b
  unfold block
  split_ifs with h
  · subst h
    simp [Matrix.one_apply]
  · simp [h]

lemma twoRes_smul_one (hM : 0 < M) (m m' : ℂ) :
    twoRes (σ := Λ) (M := M) (m • 1) (m' • 1) = (m * m') • (1 : Matrix Λ Λ ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  ext x y
  unfold twoRes
  rw [Matrix.smul_apply]
  by_cases h : x = y
  · subst h
    simp [Matrix.one_apply, ite_mul]
    field_simp
  · simp [h]

lemma blockMoment_start (hM : 0 < M) {m : ℂ} (hm : ‖m‖ ≤ 1) (x y : Λ) :
    M6.blockMoment (m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) x y ≤ if x = y then 1 else 0 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  unfold M6.blockMoment
  rw [block_smul_one]
  have key : ∀ (Z : Matrix (Fin M) (Fin M) ℂ) (r : ℝ), Zᴴ * Z = (r : ℂ) • 1 → ∀ i,
      (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues i = r := by
    intro Z r h i
    set hZ := Matrix.isHermitian_conjTranspose_mul_self Z
    have h1 := hZ.mulVec_eigenvectorBasis i
    set v : Fin M → ℂ := WithLp.ofLp (hZ.eigenvectorBasis i) with hv
    have hv0 : v ≠ 0 := by
      intro h0
      have : hZ.eigenvectorBasis i = 0 := by
        rw [← WithLp.toLp_ofLp 2 (hZ.eigenvectorBasis i), ← hv, h0, WithLp.toLp_zero]
      exact hZ.eigenvectorBasis.orthonormal.ne_zero i this
    have h2 : (Zᴴ * Z) *ᵥ v = (r : ℂ) • v := by rw [h, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h2, ← Complex.coe_smul] at h1
    exact_mod_cast (smul_left_injective ℂ hv0 h1).symm
  split_ifs with h
  · set r : ℝ := ‖m‖ ^ 2 with hr
    have hZ : (m • (1 : Matrix (Fin M) (Fin M) ℂ))ᴴ * (m • 1) = (r : ℂ) • 1 := by
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, hr, ← starRingEnd_apply, Complex.conj_mul']
      push_cast
      rfl
    have hr0 : 0 ≤ r := sq_nonneg _
    have hr1 : r ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
    unfold schattenNorm
    simp only [key _ r hZ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hb : 0 ≤ (M : ℝ) * r ^ ((16 : ℝ) / 2) := mul_nonneg hM0.le (Real.rpow_nonneg hr0 _)
    have h1 : (((M : ℝ) * r ^ ((16 : ℝ) / 2)) ^ (1 / (16 : ℝ))) ^ 2 ≤ (M : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_mul_natCast hb]
      have e : (1 / (16 : ℝ)) * ((2 : ℕ) : ℝ) = 1 / 8 := by norm_num
      rw [e]
      refine Real.rpow_le_rpow hb (mul_le_of_le_one_right hM0.le ?_) (by norm_num)
      exact Real.rpow_le_one hr0 hr1 (by norm_num)
    refine (mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hM0.le _)).trans_eq ?_
    rw [← Real.rpow_add hM0]
    norm_num
  · have hZ : (0 : Matrix (Fin M) (Fin M) ℂ)ᴴ * 0 = ((0 : ℝ) : ℂ) • 1 := by simp
    unfold schattenNorm
    simp only [key _ 0 hZ]
    rw [Real.zero_rpow (by norm_num), sum_const_zero, Real.zero_rpow (by norm_num)]
    simp

lemma level_start (hM : 0 < M) {Cop lam : ℝ} (hC : 16 < Cop)
    {K : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ} (hK : ‖K‖ ≤ 1)
    (h : M6.IsPoleLevel Cop K lam) : lam ≤ Cop := by
  by_contra hlt
  rw [not_le] at hlt
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hlam : 0 ≤ lam := by linarith
  have hn : ‖(lam : ℂ)‖ = lam := by rw [Complex.norm_real, Real.norm_of_nonneg hlam]
  obtain ⟨-, hR⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (A := K) (a := (lam : ℂ)) hK
    (by rw [hn]; linarith)
  rw [hn] at hR
  set R := ((lam : ℂ) • (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ) - K)⁻¹ with hRd
  have hR' : ‖R‖ ≤ (Cop - 1)⁻¹ := hR.trans (inv_anti₀ (by linarith) (by linarith))
  have hR2 : ‖R ^ 2‖ ≤ ((Cop - 1)⁻¹) ^ 2 := by
    rw [sq, sq]
    exact (norm_mul_le _ _).trans (mul_le_mul hR' hR' (norm_nonneg _)
      (inv_nonneg.2 (by linarith)))
  have htr : ‖(R ^ 2).trace‖ ≤ 2 * M * ((Cop - 1)⁻¹) ^ 2 := by
    refine (norm_sum_le _ _).trans ?_
    refine (sum_le_sum fun i _ => (QD.Lib.Walk.norm_entry_le_norm (R ^ 2) i i).trans hR2).trans_eq ?_
    simp [two_mul]
  have he := congrArg norm h.2
  rw [← hRd, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_natCast,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)] at he
  have h1 : (2 * (M : ℝ))⁻¹ * ‖(R ^ 2).trace‖ ≤ ((Cop - 1)⁻¹) ^ 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    exact htr
  have h2 : ((Cop - 1)⁻¹) ^ 2 < ((Cop / 16) ^ 2)⁻¹ := by
    rw [inv_pow]
    refine inv_strictAnti₀ (by positivity) ?_
    exact pow_lt_pow_left₀ (by linarith) (by positivity) two_ne_zero
  linarith

lemma relNorm_zero (Φ : Matrix Λ Λ ℂ) : relNorm Φ 0 = 0 := by
  refine le_antisymm (sInf_le ?_) bot_le
  intro f w
  simp

lemma start {S : Matrix Λ Λ ℝ} {B : Matrix Λ Λ ℂ} (hS : WalkData S B) (hM : 0 < M)
    {Cpr q CH Cpos Cmom Cop η E κ : ℝ} {z m : ℂ} (hC : 1 ≤ Cpr) (hq : 10003 ≤ q) (hCH : 0 < CH)
    (hpos : 4 < Cpos) (hmom : 4 < Cmom) (hop : 16 < Cop) (hη : 0 ≤ η) (hz : z = ⟨E, η⟩)
    (hκ : 0 < κ) (hκ1 : κ ^ 2 ≤ 1 / 16) (hroot : m * m + z * m + 1 = 0) (hm : ‖m‖ ≤ 1)
    (hmim : κ ≤ m.im) (hm1 : η = 0 → ‖m‖ = 1) :
    (if 0 < η then IsUpperSolution (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m)
      else IsPositiveBranch (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 E (fun _ => m)) ∧
    shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) =
      m • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ∧
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop 0 η z m (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (fun _ => m) := by
  have hm0 : m ≠ 0 := fun h => by
    rw [h, Complex.zero_im] at hmim
    linarith
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hSm : cplx S *ᵥ (fun _ => m) = fun _ => m := by
    funext x
    simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, ← sum_mul]
    rw [← Complex.ofReal_sum, hS.row, Complex.ofReal_one, one_mul]
  have harg : shiftedArg (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) = m⁻¹ • 1 := by
    have e : m⁻¹ = -z - m := by
      refine inv_eq_of_mul_eq_one_right ?_
      linear_combination -hroot
    unfold shiftedArg
    rw [hSm, e]
    ext p r
    simp only [orbDiag, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply, Matrix.one_apply,
      Matrix.diagonal_apply, sub_zero, Complex.ofReal_one, one_smul, smul_eq_mul]
    split_ifs <;> ring
  have hmul : (m⁻¹ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) * (m • 1) = 1 := by
    rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, inv_mul_cancel₀ hm0, one_smul]
  have hG : shiftedResolvent (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) = m • 1 := by
    unfold shiftedResolvent
    rw [harg]
    exact Matrix.inv_eq_right_inv hmul
  have hsol : SolvesShifted (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) S 0 z (fun _ => m) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [harg, Matrix.isUnit_iff_isUnit_det]
      exact Matrix.isUnit_det_of_right_inverse hmul
    · rw [hG]
      simp [siteTrace]
      field_simp
  have hmm : twoRes (σ := Λ) (M := M) (m • 1) (m • 1) = (m * m) • (1 : Matrix Λ Λ ℂ) :=
    twoRes_smul_one hM m m
  have hmc : twoRes (σ := Λ) (M := M) (m • 1) (m • 1)ᴴ = (m * conj m) • (1 : Matrix Λ Λ ℂ) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
    exact twoRes_smul_one hM m (conj m)
  have hker : ∀ m₂ : ℂ, m₂ ≠ 0 → walkKernel S 0 m m₂ = (m * m₂) • 1 := by
    intro m₂ h2
    unfold walkKernel walkLambda
    refine Matrix.inv_eq_right_inv ?_
    rw [Complex.ofReal_zero, zero_smul, sub_zero, Matrix.smul_mul, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero hm0 h2), one_smul]
  have hgap : traceGap (fun _ : Λ => m) (fun _ => conj m) = fun _ => vStarPair m (conj m) := rfl
  refine ⟨?_, hG, ?_⟩
  · split_ifs with h
    · refine ⟨by rw [hz]; exact h, hsol, fun _ => ?_⟩
      exact hκ.le.trans hmim
    · have h0 : η = 0 := le_antisymm (not_lt.1 h) hη
      have e : (E : ℂ) = z := by
        rw [hz, h0]
        rfl
      refine ⟨zero_lt_one, e ▸ hsol, fun x => ?_, ?_⟩
      · have h1 := (mulVec_bounds hS (v := fun _ : Λ => m.im) (fun _ => le_rfl) (fun _ => le_rfl) x).1
        exact hκ.trans_le (hmim.trans h1)
      · rw [e, hG, hmm]
        have han : ‖m * m‖ ≤ 1 := by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hm
        have hare : (m * m).re ≤ 1 - 2 * κ ^ 2 := by
          have h1 : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
          rw [Complex.sq_norm, Complex.normSq_apply] at h1
          have h2 : κ ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hκ.le hmim 2
          rw [Complex.mul_re]
          nlinarith only [h1, h2]
        have := (ref_inverse hS.repr hS.Bnorm hS.Brange han hare hκ hκ1).1
        simpa only [sub_zero, Complex.ofReal_one, one_smul, Matrix.smul_mul, Matrix.one_mul]
          using this
  · unfold M6.StoppingBounds
    rw [hG, hmm, hmc]
    have hcm : conj m ≠ 0 := by simpa using hm0
    refine ⟨?_, ?_, fun h0 => ?_, fun _ => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_,
      fun x y lam hl => ?_⟩
    · simpa [matOpNorm] using hCH.le
    · unfold distFromWalk distOpp
      rw [hgap, hker _ hcm]
      simp [relNorm_zero, matOpNorm]
    · have hX : (m * conj m) = 1 := by
        rw [Complex.mul_conj', hm1 h0]
        norm_num
      obtain ⟨h2u, -⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (A := cplx S) (a := 2) hS.norm
        (by rw [Complex.norm_ofNat]; norm_num)
      have hdet := (Matrix.isUnit_iff_isUnit_det _).1 h2u
      have e1 : (1 : Matrix Λ Λ ℂ) + (((1 - 0 : ℝ)) : ℂ) • ((m * conj m) • 1 * (1 - cplx S))
          = (2 : ℂ) • 1 - cplx S := by
        rw [hX, sub_zero, Complex.ofReal_one, one_smul, one_smul, Matrix.one_mul, two_smul]
        abel
      refine ⟨e1 ▸ h2u, ?_⟩
      have hT : pairT (cellAverage (M6.singletonGrid Λ)) 0 z (conj z) m (conj m) (fun _ => m)
          (fun _ => conj m) = 1 := by
        unfold pairT transformT
        rw [hgap]
        simp
      have hF : transfer S (1 - 0) ((m * conj m) • 1) = 1 - ((2 : ℂ) • 1 - cplx S)⁻¹ := by
        unfold transfer
        rw [e1, hX, sub_zero, Complex.ofReal_one, one_smul, one_smul, Matrix.mul_one]
      have hU : refU S (1 - 0) 1 = 1 - ((2 : ℂ) • 1 - cplx S)⁻¹ := by
        unfold refU refF refK
        rw [inv_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_one]
        have e2 : (1 : Matrix Λ Λ ℂ) - cplx S + (((1 - 0 : ℝ)) : ℂ) • 1 = (2 : ℂ) • 1 - cplx S := by
          rw [sub_zero, Complex.ofReal_one, one_smul, two_smul]
          abel
        have e3 : (1 : Matrix Λ Λ ℂ) - cplx S = ((2 : ℂ) • 1 - cplx S) - 1 := by
          rw [two_smul]
          abel
        rw [e2]
        conv_lhs => arg 1; rw [e3]
        rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_nonsing_inv _ hdet]
      unfold relError
      rw [hT, hF, hU]
      simp [comparisonC, relNorm_zero]
    · simp [Real.rpow_nonneg]
    · rw [hker m hm0, sub_self, Matrix.zero_apply, norm_zero]
      refine mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ?_
      refine (prof_pos (Λ := Λ) ?_ x y).le
      have : 0 < heightLength (1 - 0) η := Real.rpow_pos_of_pos (by linarith) _
      exact mul_pos (mul_pos (by linarith) (by linarith)) this
    · have hL : 0 < Cpr * q * heightLength (1 - 0) η :=
        mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
      rw [Matrix.smul_apply, Complex.mul_conj', Matrix.one_apply]
      split_ifs with h
      · subst h
        have h1 : M6.sqProfile Cpr q (heightLength (1 - 0) η) x.1 x.1 = 1 := prof_self x
        have h2 : ‖m‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hm
        rw [h1, smul_eq_mul, mul_one, ← Complex.ofReal_pow, Complex.ofReal_re]
        linarith
      · rw [smul_zero, Complex.zero_re]
        exact mul_nonneg (by linarith) (prof_pos (Λ := Λ) hL x y).le
    · have hL : 0 < Cpr * q * heightLength (1 - 0) η :=
        mul_pos (mul_pos (by linarith) (by linarith)) (Real.rpow_pos_of_pos (by linarith) _)
      refine (blockMoment_start hM hm x y).trans ?_
      split_ifs with h
      · subst h
        have h1 : M6.sqProfile Cpr q (heightLength (1 - 0) η) x.1 x.1 = 1 := prof_self x
        rw [h1]
        linarith
      · exact mul_nonneg (by linarith) (prof_pos (Λ := Λ) hL x y).le
    · refine level_start hM hop ?_ hl
      unfold M6.scaledDilation
      rw [block_smul_one]
      split_ifs with h
      · subst h
        have hp : profile Cpr q (heightLength (1 - 0) η) x.1 x.1 = 1 := by
          simp [profile, QD.Lib.Walk.supDist_self]
        rw [hp, inv_one, Complex.ofReal_one, one_smul]
        set D := dilation (m • (1 : Matrix (Fin M) (Fin M) ℂ)) with hD
        have hDD : Dᴴ * D = (m * conj m) • 1 := by
          have e : Dᴴ = D := by
            rw [hD]
            simp [dilation, Matrix.fromBlocks_conjTranspose]
          rw [e, hD]
          unfold dilation
          rw [Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul]
          simp [Matrix.conjTranspose_smul, smul_smul, mul_comm]
        have h1 : ‖(1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℂ)‖ ≤ 1 := by
          rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun _ => norm_one.le
        have h2 : ‖D‖ * ‖D‖ ≤ 1 := by
          rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hDD, norm_smul, norm_mul, RCLike.norm_conj]
          refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans h1
          exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans hm
        nlinarith only [h2, norm_nonneg D]
      · have e : dilation (0 : Matrix (Fin M) (Fin M) ℂ) = 0 := by
          simp [dilation]
        rw [e, smul_zero, norm_zero]
        exact zero_le_one

end QD.M6ToStopClaim
