module

public import QD.Statements.M2.M2GapClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Lib.Walk

/-!
# (6.17) from the semicircle equation

`QD.M2GapClaim.stmt_of_msc` gives the claim `M2GapClaim` from the `MscEquationClaim`: the equation `m + m⁻¹ = -z`,
`Im m > 0` of the Stieltjes transform at `Im z > 0`, and the boundary values at `Im z = 0`.

For `‖m‖ ≤ 1`, `Im m ≥ c` and `0 ⪯ S ⪯ 1` the numerical range gives `‖(1 - m² S)⁻¹‖ ≤ (2 c²)⁻¹`, and
`1 - τ K⁺⁺ S = (1 - s m² S)⁻¹ (1 - m² S)`. A Neumann series then passes from `K⁺⁺` to `X⁺⁺`.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.M2GapClaim

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For `0 ⪯ S ⪯ 1` and `Re w ≤ 1 - δ` the matrix `1 - w S` is invertible with inverse of norm at most `δ⁻¹`. -/
lemma isUnit_and_norm_inv_one_sub_smul_le {S : Matrix n n ℂ} (hS : S.PosSemidef) (hS' : (1 - S).PosSemidef) {w : ℂ}
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hw : w.re ≤ 1 - δ) :
    IsUnit (1 - w • S) ∧ ‖(1 - w • S)⁻¹‖ ≤ δ⁻¹ := by
  have key : ∀ v : EuclideanSpace ℂ n,
      δ * ‖v‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - w • S) v‖ := by
    intro v
    set q : ℂ := star v.ofLp ⬝ᵥ (S *ᵥ v.ofLp) with hq
    set N : ℂ := star v.ofLp ⬝ᵥ v.ofLp with hN
    have h0 : 0 ≤ q := hS.dotProduct_mulVec_nonneg v.ofLp
    have h1 : 0 ≤ N - q := by
      have h := hS'.dotProduct_mulVec_nonneg v.ofLp
      rwa [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub] at h
    have hNre : N.re = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    have hinner : inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - w • S) v) = N - w * q := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm, Matrix.sub_mulVec,
        Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    obtain ⟨hqre, hqim⟩ := Complex.nonneg_iff.1 h0
    have hle : q.re ≤ N.re := by
      have := (Complex.nonneg_iff.1 h1).1
      rw [Complex.sub_re] at this
      linarith
    have hlow : δ * ‖v‖ ^ 2 ≤ (N - w * q).re := by
      rw [Complex.sub_re, Complex.mul_re, ← hqim, mul_zero, sub_zero, ← hNre]
      have h2 : w.re * q.re ≤ (1 - δ) * N.re :=
        (mul_le_mul_of_nonneg_right hw hqre).trans (mul_le_mul_of_nonneg_left hle (sub_nonneg.2 hδ1))
      linarith
    have hup : (N - w * q).re ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - w • S) v‖ := by
      rw [← hinner]
      exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    rcases eq_or_lt_of_le (norm_nonneg v) with hv | hv
    · rw [← hv, mul_zero]
      exact norm_nonneg _
    · refine le_of_mul_le_mul_left ?_ hv
      calc ‖v‖ * (δ * ‖v‖) = δ * ‖v‖ ^ 2 := by ring
        _ ≤ _ := hlow.trans hup
  have hunit : IsUnit (1 - w • S) := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro x y hxy
    have h := key (WithLp.toLp 2 (x - y))
    rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_sub, hxy, sub_self, WithLp.toLp_zero, norm_zero] at h
    have h' : ‖WithLp.toLp 2 (x - y)‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hδ) (norm_nonneg _)
    rw [norm_eq_zero, WithLp.toLp_eq_zero] at h'
    exact sub_eq_zero.1 h'
  refine ⟨hunit, ?_⟩
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hδ.le) fun u => ?_
  have h := key (Matrix.toEuclideanCLM (𝕜 := ℂ) (1 - w • S)⁻¹ u)
  rw [← mul_apply_eq_comp, ← map_mul,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit), map_one, one_apply_eq_self] at h
  rw [inv_mul_eq_div, le_div_iff₀' hδ]
  exact h

/-- Bounds on a root of `m + m⁻¹ = -z` with `Im m > 0` for `z` in the strip over the bulk. -/
lemma root_bounds {z m : ℂ} {k : ℝ} (hk : |z.re| ≤ k) (hk2 : k < 2) (hz : 0 < z.im) (hz1 : z.im ≤ 1)
    (heq : m + m⁻¹ = -z) (him : 0 < m.im) : ‖m‖ ≤ 1 ∧ √((1 - k ^ 2 / 4) / 16) ≤ m.im := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at him
  set N := Complex.normSq m with hN
  have hN0 : 0 < N := Complex.normSq_pos.2 hm0
  have hIm : m.im * (N - 1) = -(z.im * N) := by
    have h := congrArg Complex.im heq
    rw [Complex.add_im, Complex.inv_im, Complex.neg_im, ← hN] at h
    field_simp at h
    linear_combination h
  have hRe : m.re * (N + 1) = -(z.re * N) := by
    have h := congrArg Complex.re heq
    rw [Complex.add_re, Complex.inv_re, Complex.neg_re, ← hN] at h
    field_simp at h
    linear_combination h
  have hN1 : N < 1 := by
    by_contra h
    push Not at h
    have h1 : 0 ≤ m.im * (N - 1) := mul_nonneg him.le (sub_nonneg.2 h)
    have h2 : 0 < z.im * N := mul_pos hz hN0
    linarith
  have hnorm : ‖m‖ ≤ 1 := by
    rw [Complex.norm_def, ← hN, Real.sqrt_le_one]
    exact hN1.le
  refine ⟨hnorm, ?_⟩
  have h2k : |z.re| < 2 := hk.trans_lt hk2
  have hlow : 1 / 4 ≤ ‖m‖ := by
    have hz3 : ‖z‖ ≤ 3 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      rw [abs_of_pos hz]
      linarith
    have h : ‖m⁻¹‖ ≤ 4 := by
      rw [show m⁻¹ = -z - m by rw [← heq]; ring]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_neg]
      linarith
    rw [norm_inv] at h
    have h' := inv_anti₀ (inv_pos.2 (norm_pos_iff.2 hm0)) h
    rw [inv_inv] at h'
    linarith
  have hN16 : 1 / 16 ≤ N := by
    rw [hN, Complex.normSq_eq_norm_sq]
    nlinarith
  have hsum : N = m.re ^ 2 + m.im ^ 2 := by
    rw [hN, Complex.normSq_apply]
    ring
  have hre : m.re ^ 2 ≤ N * (z.re ^ 2 / 4) := by
    have h1 : (m.re * (N + 1)) ^ 2 = (z.re * N) ^ 2 := by
      rw [hRe, neg_sq]
    have h2 : m.re ^ 2 * (N + 1) ^ 2 ≤ N * (z.re ^ 2 / 4) * (N + 1) ^ 2 := by
      have h3 : 4 * N ≤ (N + 1) ^ 2 := by nlinarith [sq_nonneg (N - 1)]
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hN0.le (sq_nonneg z.re))
      linear_combination h4 / 4 + h1
    exact le_of_mul_le_mul_right h2 (by positivity)
  have hk' : z.re ^ 2 ≤ k ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  have hkk : 0 ≤ 1 - k ^ 2 / 4 := by
    have h0 : 0 ≤ k := (abs_nonneg _).trans hk
    nlinarith
  rw [Real.sqrt_le_left him.le]
  have h5 : N * (1 - k ^ 2 / 4) ≤ m.im ^ 2 := by
    have := mul_le_mul_of_nonneg_left hk' hN0.le
    linear_combination hre + this / 4 + hsum
  have h6 := mul_le_mul_of_nonneg_right hN16 hkk
  linarith

/-- A boundary value of modulus one with imaginary part `√(4 - E²) / 2` satisfies the same bounds. -/
lemma boundary_bounds {E k : ℝ} {m : ℂ} (hk : |E| ≤ k) (hk2 : k < 2) (hn : ‖m‖ = 1) (him : m.im = √(4 - E ^ 2) / 2) :
    ‖m‖ ≤ 1 ∧ √((1 - k ^ 2 / 4) / 16) ≤ m.im := by
  have hE : E ^ 2 ≤ k ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hk 2
  have h0 : 0 ≤ k := (abs_nonneg _).trans hk
  have h4 : 0 ≤ 4 - E ^ 2 := by nlinarith
  have hkk : 0 ≤ 1 - k ^ 2 / 4 := by nlinarith
  refine ⟨hn.le, ?_⟩
  rw [him, Real.sqrt_le_left (by positivity), div_pow, Real.sq_sqrt h4]
  linarith

/-- `τ h² ≤ 1` for the length `h = (τ + η)^{-1/2}`. -/
lemma mul_heightLength_sq_le_one {τ η : ℝ} (hη : 0 ≤ η) (h : 0 < τ + η) : τ * heightLength τ η ^ 2 ≤ 1 := by
  have hh : heightLength τ η ^ 2 = (τ + η)⁻¹ := by
    rw [heightLength, Real.rpow_neg h.le, ← Real.sqrt_eq_rpow, inv_pow, Real.sq_sqrt h.le]
  rw [hh, ← div_eq_mul_inv, div_le_one h]
  linarith

/-- The inverse `(1 - τ K⁺⁺ S)⁻¹` is bounded by `c⁻²` when `‖m‖ ≤ 1`, `Im m ≥ c` and `2 c² ≤ 1`. -/
lemma isUnit_and_norm_inv_kernel_le (S : Matrix n n ℝ) (hS : (cplx S).PosSemidef) (hS' : (1 - cplx S).PosSemidef)
    (hS1 : ‖cplx S‖ ≤ 1) {s c : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) {m : ℂ} (hm : ‖m‖ ≤ 1) (hc : 0 < c) (hcm : c ≤ m.im)
    (hδ1 : 2 * c ^ 2 ≤ 1) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m m * cplx S)) ∧
      ‖(1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m m * cplx S))⁻¹‖ ≤ (c ^ 2)⁻¹ := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp at hcm
    linarith
  have hsq : m.re ^ 2 + m.im ^ 2 ≤ 1 := by
    have h := pow_le_pow_left₀ (norm_nonneg m) hm 2
    rw [Complex.sq_norm, Complex.normSq_apply, one_pow] at h
    linear_combination h
  have hc2 : c ^ 2 ≤ m.im ^ 2 := pow_le_pow_left₀ hc.le hcm 2
  have hre : (m * m).re ≤ 1 - 2 * c ^ 2 := by
    rw [Complex.mul_re]
    linear_combination hsq + 2 * hc2
  have hδ : 0 < 2 * c ^ 2 := by positivity
  have hres : ((s : ℂ) * (m * m)).re ≤ 1 - 2 * c ^ 2 := by
    rw [Complex.re_ofReal_mul]
    exact (mul_le_mul_of_nonneg_left hre hs).trans (mul_le_of_le_one_left (sub_nonneg.2 hδ1) hs1)
  have h1 := isUnit_and_norm_inv_one_sub_smul_le hS hS' hδ hδ1 hre
  have h2 := (isUnit_and_norm_inv_one_sub_smul_le hS hS' hδ hδ1 hres).1
  set B1 : Matrix n n ℂ := 1 - (m * m) • cplx S with hB1
  set B2 : Matrix n n ℂ := 1 - ((s : ℂ) * (m * m)) • cplx S with hB2
  have hd1 := (Matrix.isUnit_iff_isUnit_det _).1 h1.1
  have hd2 := (Matrix.isUnit_iff_isUnit_det _).1 h2
  have hK : walkKernel S s m m = (m * m) • B2⁻¹ := by
    unfold walkKernel walkLambda
    refine Matrix.inv_eq_right_inv ?_
    have : (m * m)⁻¹ • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S = (m * m)⁻¹ • B2 := by
      rw [hB2, smul_sub, smul_smul, mul_left_comm, inv_mul_cancel₀ (mul_ne_zero hm0 hm0), mul_one]
    rw [this, smul_mul_smul_comm, inv_mul_cancel₀ (mul_ne_zero hm0 hm0), one_smul, Matrix.mul_nonsing_inv _ hd2]
  have hA : 1 - ((1 - s : ℝ) : ℂ) • (walkKernel S s m m * cplx S) = B2⁻¹ * B1 := by
    have e : B1 = B2 - (((1 - s : ℝ) : ℂ) * (m * m)) • cplx S := by
      rw [hB1, hB2, sub_sub, ← add_smul]
      congr 2
      push_cast
      ring
    rw [e, mul_sub, Matrix.nonsing_inv_mul _ hd2, hK, smul_mul_assoc, smul_smul, mul_smul_comm]
  have hAinv : (B1⁻¹ * B2) * (B2⁻¹ * B1) = 1 := by
    rw [mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hd2, Matrix.nonsing_inv_mul _ hd1]
  rw [hA]
  refine ⟨((Matrix.isUnit_nonsing_inv_iff).2 h2).mul h1.1, ?_⟩
  rw [Matrix.inv_eq_left_inv hAinv]
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have hB2n : ‖B2‖ ≤ 2 := by
    have hsm : ‖(s : ℂ) * (m * m)‖ ≤ 1 := by
      rw [norm_mul, norm_mul, Complex.norm_of_nonneg hs]
      have h := mul_le_mul hm hm (norm_nonneg _) zero_le_one
      rw [mul_one] at h
      exact (mul_le_of_le_one_left (by positivity) hs1).trans h
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, ← one_add_one_eq_two]
    exact add_le_add hone ((mul_le_of_le_one_right (norm_nonneg _) hS1).trans hsm)
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul h1.2 hB2n (norm_nonneg _) (inv_nonneg.2 hδ.le)).trans_eq ?_
  field_simp

/-- The claim `M2GapClaim` from the claim `MscEquationClaim`. -/
theorem stmt_of_msc (hmsc : QD.MscEquationClaim.Stmt) : QD.M2GapClaim.Stmt := by
  intro a b ha hab hb
  set k : ℝ := max (-a) b with hk
  have hk2 : k < 2 := max_lt (by linarith) hb
  have hk0 : 0 ≤ k := by
    rcases le_total 0 b with h | h
    · exact h.trans (le_max_right _ _)
    · exact (show (0 : ℝ) ≤ -a by linarith).trans (le_max_left _ _)
  set c : ℝ := √((1 - k ^ 2 / 4) / 16) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by nlinarith)
  refine ⟨2 * (c ^ 2)⁻¹ + 4, c ^ 2 / 2, by positivity, by positivity, ?_⟩
  intro cstar hcstar _ N Λ _ cf hcf hdeg M _ s z G hs hs1 hzre hz0 hz1 hτη S m h hX hXX
  have hcf0 : ∀ x j, 0 ≤ cf x j := fun x j => hcstar.le.trans (hcf x j)
  obtain ⟨_, -, -, hS1, hS, hS', -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hcf0 hdeg
  have hEk : |z.re| ≤ k := by
    rw [abs_le]
    exact ⟨by linarith [hzre.1, le_max_left (-a) b], hzre.2.trans (le_max_right _ _)⟩
  have hmb : ‖m‖ ≤ 1 ∧ c ≤ m.im := by
    by_cases hz : 0 < z.im
    · have hm : m = scStieltjes z := ite_eq_left hz
      rw [hm]
      exact root_bounds hEk hk2 hz hz1 (hmsc.1 z hz).1 (hmsc.1 z hz).2
    · have hm : m = mscBoundary z.re := ite_eq_right hz
      rw [hm]
      have h2 := abs_le.1 hEk
      obtain ⟨-, hn, hv, -⟩ := hmsc.2 z.re (by linarith [h2.1]) (h2.2.trans_lt hk2)
      exact boundary_bounds hEk hk2 hn hv
  have hc1 : 2 * c ^ 2 ≤ 1 := by
    rw [hc, Real.sq_sqrt (by nlinarith)]
    nlinarith
  have hA := isUnit_and_norm_inv_kernel_le S hS hS' hS1 hs hs1 hmb.1 hc0 hmb.2 hc1
  set τ : ℝ := 1 - s with hτ
  have hτ0 : 0 ≤ τ := sub_nonneg.2 hs1
  have hτh : τ * h ^ 2 ≤ 1 := mul_heightLength_sq_le_one hz0 hτη
  set K := walkKernel S s m m with hKdef
  set X := twoRes G G with hXdef
  set A := 1 - (τ : ℂ) • (K * cplx S) with hAdef
  set F := A⁻¹ * ((τ : ℂ) • ((X - K) * cplx S)) with hF
  have hdA := (Matrix.isUnit_iff_isUnit_det _).1 hA.1
  have hE : ‖(τ : ℂ) • ((X - K) * cplx S)‖ ≤ c ^ 2 / 2 := by
    rw [norm_smul, Complex.norm_of_nonneg hτ0]
    have h1 : ‖(X - K) * cplx S‖ ≤ c ^ 2 / 2 * h ^ 2 := by
      refine (norm_mul_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) hS1).trans hXX
    refine (mul_le_mul_of_nonneg_left h1 hτ0).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) hτh
  have hFn : ‖F‖ ≤ 1 / 2 := by
    refine (norm_mul_le _ _).trans ?_
    refine (mul_le_mul hA.2 hE (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hN := QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hFn (by rw [norm_one]; norm_num)
  rw [one_smul, norm_one] at hN
  have hfac : 1 - (τ : ℂ) • (X * cplx S) = A * (1 - F) := by
    rw [mul_sub, mul_one, hF, Matrix.mul_nonsing_inv_cancel_left _ _ hdA, hAdef, sub_mul, smul_sub]
    abel
  refine ⟨hfac ▸ hA.1.mul hN.1, ?_⟩
  have hI : ‖(1 - (τ : ℂ) • (X * cplx S))⁻¹‖ ≤ 2 * (c ^ 2)⁻¹ := by
    rw [hfac, Matrix.mul_inv_rev]
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul (hN.2.trans_eq (by norm_num)) hA.2 (norm_nonneg _) zero_le_two
  have hP : τ * ‖twoRes G Gᴴ‖ ≤ 4 := by
    refine (mul_le_mul_of_nonneg_left hX hτ0).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (by norm_num) hτh
  exact add_le_add hI hP

end QD.M2GapClaim
