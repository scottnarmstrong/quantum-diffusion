module

public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Ito
public import QD.Lib.Walk
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The inverse `𝓘 = (1 - τX⁺⁺S)⁻¹` at any length (§7.3)

For `‖m‖ ≤ 1` and `Im m ≥ c₀ > 0` the matrices `1 - μS` with `μ = s m²` (`0 ≤ s ≤ 1`) have inverses bounded by `2/c₀²`
((5.9): write `S = (1 + B)/2` with `‖B‖ ≤ 1`). With `N = 1 - s m² S`, `D = 1 - m² S` and `K = K_s^{++}` one has
`N K = m²` and `N (1 - τ X S) = D - τ N (X - K) S`, so `1 - τ K S = N⁻¹ D` is inverted with norm at most `4/c₀²`, and a
perturbation `‖X - K‖ ≤ ε₂ h²` with `τ h² ≤ 1` and `ε₂ ≤ c₀²/8` keeps the inverse bounded by `8/c₀²`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M3BoxaltClaim

variable {n : Type*} [Fintype n] [DecidableEq n]

lemma norm_one_matrix_le : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def, map_one]
  exact ContinuousLinearMap.norm_id_le

/-- `‖1 - μ/2‖ - ‖μ‖/2 ≥ c/2` for `‖μ‖ ≤ 1` and `Re μ ≤ 1 - c`. -/
lemma half_gap {μ : ℂ} {c : ℝ} (hc : 0 < c) (hμ : ‖μ‖ ≤ 1) (hre : μ.re ≤ 1 - c) :
    c / 2 ≤ ‖1 - μ / 2‖ - ‖μ‖ / 2 := by
  set p := ‖1 - μ / 2‖ with hp
  set q := ‖μ‖ / 2 with hq
  have hp2 : p ^ 2 = (1 - μ.re / 2) ^ 2 + (μ.im / 2) ^ 2 := by
    rw [hp, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.div_ofNat_re, Complex.sub_im, Complex.one_im,
      Complex.div_ofNat_im]
    ring
  have hq2 : q ^ 2 = (μ.re ^ 2 + μ.im ^ 2) / 4 := by
    rw [hq, div_pow, Complex.sq_norm, Complex.normSq_apply]
    ring
  have hdiff : c ≤ (p - q) * (p + q) := by nlinarith only [hp2, hq2, hre]
  have hp0 : 0 ≤ p := norm_nonneg _
  have hq0 : 0 ≤ q := by positivity
  have hp1 : p ≤ 3 / 2 := by
    rw [hp]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_div, Complex.norm_ofNat]
    linarith
  have hq1 : q ≤ 1 / 2 := by linarith
  by_contra hne
  push Not at hne
  have hpq : 0 < p + q := by
    by_contra h0
    push Not at h0
    have : p + q = 0 := le_antisymm h0 (by linarith)
    rw [this, mul_zero] at hdiff
    linarith
  have h1 : (p - q) * (p + q) < c / 2 * (p + q) := mul_lt_mul_of_pos_right hne hpq
  nlinarith only [hdiff, h1, hp1, hq1, hc]

/-- (5.9) in operator norm: `‖(1 - μS)⁻¹‖ ≤ 2/c` for `S = (1 + B)/2`, `‖B‖ ≤ 1`, `‖μ‖ ≤ 1`, `Re μ ≤ 1 - c`. -/
lemma inv_bound {B : Matrix n n ℂ} (hB : ‖B‖ ≤ 1) {μ : ℂ} {c : ℝ} (hc : 0 < c) (hμ : ‖μ‖ ≤ 1)
    (hre : μ.re ≤ 1 - c) :
    IsUnit (1 - μ • ((2⁻¹ : ℂ) • (1 + B))) ∧ ‖(1 - μ • ((2⁻¹ : ℂ) • (1 + B)))⁻¹‖ ≤ 2 / c := by
  have e : 1 - μ • ((2⁻¹ : ℂ) • (1 + B)) = (1 - μ / 2) • (1 : Matrix n n ℂ) - (μ / 2) • B := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  have hA : ‖(μ / 2) • B‖ ≤ ‖μ‖ / 2 := by
    rw [norm_smul, norm_div, Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by positivity) hB
  have hgap := half_gap hc hμ hre
  have hlt : ‖μ‖ / 2 < ‖1 - μ / 2‖ := by linarith
  obtain ⟨hu, hn⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le hA hlt
  rw [e]
  refine ⟨hu, hn.trans ?_⟩
  rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
  exact hgap

/-- `Re (s m²) ≤ 1 - c₀²` and `‖s m²‖ ≤ 1` for `‖m‖ ≤ 1`, `Im m ≥ c₀ > 0`, `0 ≤ s ≤ 1`. -/
lemma sq_bounds {m : ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀) (him : c₀ ≤ m.im) (hm : ‖m‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : ((s : ℂ) * (m * m)).re ≤ 1 - c₀ ^ 2 ∧ ‖(s : ℂ) * (m * m)‖ ≤ 1 ∧ c₀ ^ 2 ≤ 1 := by
  have hn : m.re ^ 2 + m.im ^ 2 ≤ 1 := by
    have h := pow_le_one₀ (norm_nonneg m) hm (n := 2)
    rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at h
  have hre : (m * m).re ≤ 1 - 2 * c₀ ^ 2 := by
    rw [Complex.mul_re]
    nlinarith only [hn, him, hc₀]
  have hc1 : c₀ ^ 2 ≤ 1 := by nlinarith only [hn, him, hc₀]
  refine ⟨?_, ?_, hc1⟩
  · rw [Complex.re_ofReal_mul]
    have h1 : s * (m * m).re ≤ s * (1 - 2 * c₀ ^ 2) := mul_le_mul_of_nonneg_left hre hs0
    nlinarith only [h1, hs0, hs1, hc1, sq_nonneg c₀, mul_nonneg hs0 (sq_nonneg c₀)]
  · rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
    have h2 : ‖m‖ * ‖m‖ ≤ 1 := by nlinarith only [hm, norm_nonneg m]
    nlinarith only [h2, hs0, hs1, norm_nonneg m]

/-- The inverse `𝓘` at any length: `X` within `ε h²` of `K_s^{++}`, `τ h² ≤ 1`, `ε ≤ c₀²/8`. -/
lemma solve_bound {S : Matrix n n ℝ} {B : Matrix n n ℂ} (hSB : cplx S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    {m : ℂ} {c₀ : ℝ} (hc₀ : 0 < c₀) (him : c₀ ≤ m.im) (hm : ‖m‖ ≤ 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {X : Matrix n n ℂ} {ε h : ℝ} (hX : ‖X - walkKernel S s m m‖ ≤ ε * h ^ 2) (hτh : (1 - s) * h ^ 2 ≤ 1)
    (hε0 : 0 ≤ ε) (hε : ε ≤ c₀ ^ 2 / 8) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) ∧
      ‖(1 - ((1 - s : ℝ) : ℂ) • (X * cplx S))⁻¹‖ ≤ 8 / c₀ ^ 2 := by
  set c := c₀ ^ 2 with hcdef
  have hc : 0 < c := by positivity
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Complex.zero_im] at him
    linarith
  have hmm : m * m ≠ 0 := mul_ne_zero hm0 hm0
  obtain ⟨hreN, hnN, hc1⟩ := sq_bounds hc₀ him hm hs0 hs1
  obtain ⟨hreD, hnD, -⟩ := sq_bounds hc₀ him hm zero_le_one le_rfl
  rw [Complex.ofReal_one, one_mul] at hreD hnD
  set N : Matrix n n ℂ := 1 - ((s : ℂ) * (m * m)) • cplx S with hN
  set D : Matrix n n ℂ := 1 - (m * m) • cplx S with hD
  obtain ⟨huN, hNi⟩ : IsUnit N ∧ ‖N⁻¹‖ ≤ 2 / c := by
    rw [hN, hSB]
    exact inv_bound hB hc hnN hreN
  obtain ⟨huD, hDi⟩ : IsUnit D ∧ ‖D⁻¹‖ ≤ 2 / c := by
    rw [hD, hSB]
    exact inv_bound hB hc hnD hreD
  have hdN : IsUnit N.det := (Matrix.isUnit_iff_isUnit_det N).1 huN
  have hdD : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).1 huD
  have hSn : ‖cplx S‖ ≤ 1 := by
    rw [hSB, norm_smul, norm_inv, Complex.norm_ofNat]
    have := (norm_add_le (1 : Matrix n n ℂ) B).trans (add_le_add norm_one_matrix_le hB)
    linarith
  have hNn : ‖N‖ ≤ 2 := by
    rw [hN]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    have := mul_le_mul hnN hSn (norm_nonneg _) zero_le_one
    linarith [norm_one_matrix_le (n := n)]
  -- `N K = m²`
  set K := walkKernel S s m m with hK
  have hL : (walkLambda m m • (1 : Matrix n n ℂ) - (s : ℂ) • cplx S) = walkLambda m m • N := by
    rw [hN, smul_sub, smul_smul, walkLambda]
    congr 2
    field_simp
  have hdL : IsUnit (walkLambda m m • N).det := by
    rw [Matrix.det_smul]
    exact (IsUnit.pow _ (isUnit_iff_ne_zero.2 (inv_ne_zero hmm))).mul hdN
  have hNK : N * K = (m * m) • (1 : Matrix n n ℂ) := by
    have h1 := Matrix.mul_nonsing_inv _ hdL
    rw [← hL, ← walkKernel, ← hK, hL, Matrix.smul_mul] at h1
    have h2 := congrArg (fun A => (m * m) • A) h1
    simp only [smul_smul, walkLambda, mul_inv_cancel₀ hmm, one_smul] at h2
    exact h2
  -- the factorization `N P = D (1 - Q)`
  set τ : ℂ := ((1 - s : ℝ) : ℂ) with hτ
  set Er := X - K with hEr
  set Q := D⁻¹ * (τ • (N * Er * cplx S)) with hQ
  have hNP : N * (1 - τ • (X * cplx S)) = D * (1 - Q) := by
    have hX' : X = K + Er := by rw [hEr]; abel
    have e1 : D * (1 - Q) = D - τ • (N * Er * cplx S) := by
      rw [hQ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdD, Matrix.one_mul]
    have e2 : N * (1 - τ • (X * cplx S)) = N - τ • (N * K * cplx S) - τ • (N * Er * cplx S) := by
      rw [hX', Matrix.mul_sub, Matrix.mul_one, Matrix.add_mul, smul_add, Matrix.mul_add, Matrix.mul_smul,
        Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, sub_add_eq_sub_sub]
    rw [e1, e2, hNK]
    congr 1
    rw [hN, hD, hτ]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_mul, Matrix.one_mul, smul_eq_mul]
    push_cast
    ring
  have hτ0 : 0 ≤ 1 - s := by linarith
  have hQn : ‖Q‖ ≤ 1 / 2 := by
    have h1 : ‖τ • (N * Er * cplx S)‖ ≤ (1 - s) * (2 * (ε * h ^ 2)) := by
      rw [norm_smul, hτ, Complex.norm_real, Real.norm_of_nonneg hτ0]
      refine mul_le_mul_of_nonneg_left ?_ hτ0
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_of_le_one_right (norm_nonneg _) hSn).trans ?_
      exact (norm_mul_le _ _).trans (mul_le_mul hNn hX (norm_nonneg _) zero_le_two)
    have h2 : (1 - s) * (2 * (ε * h ^ 2)) ≤ 2 * ε := by nlinarith only [hτh, hε0]
    have h3 := (norm_mul_le D⁻¹ (τ • (N * Er * cplx S))).trans
      (mul_le_mul hDi (h1.trans h2) (norm_nonneg _) (by positivity))
    refine h3.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ hc]
    nlinarith only [hε]
  obtain ⟨huQ, hQi⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hQn (by norm_num)
  rw [one_smul, norm_one] at hQi
  rw [one_smul] at huQ
  have hdQ : IsUnit (1 - Q).det := (Matrix.isUnit_iff_isUnit_det _).1 huQ
  have hP : 1 - τ • (X * cplx S) = N⁻¹ * (D * (1 - Q)) := by
    rw [← hNP, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdN, Matrix.one_mul]
  rw [hP]
  refine ⟨(Matrix.isUnit_nonsing_inv_iff.2 huN).mul (huD.mul huQ), ?_⟩
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hdN]
  have hQi' : ‖(1 - Q)⁻¹‖ ≤ 2 := by norm_num at hQi; exact hQi
  calc ‖(1 - Q)⁻¹ * D⁻¹ * N‖ ≤ ‖(1 - Q)⁻¹‖ * ‖D⁻¹‖ * ‖N‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ 2 * (2 / c) * 2 := by gcongr
    _ = 8 / c := by ring

end QD.M3BoxaltClaim
