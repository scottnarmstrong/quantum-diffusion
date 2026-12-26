module

public import QD.Lib.Walk
public import QD.Defs.Model.Semicircle
public import QD.Defs.M1.Shifted

/-!
# Persistence: the Jacobian at a real energy stays invertible under the conditions of the evolution

Proposition 8.11, Definition 8.10 ("Between corrections the branch continues up to the stopping
time", by Lemma 5.3, whose second bound is `‖(1 - τX⁺⁺_s S)⁻¹‖ ≤ C'`). At `η = 0` the condition
`‖X⁺⁺_s - K⁺⁺_s‖ ≤ ε₂h²` of (8.9) (with `τh² = 1`) keeps `1 - τX⁺⁺_s S` invertible, for `ε₂` small depending on `I`:
`(λ - sS)(1 - τXS) = (λ - S)(1 - (λ - S)⁻¹ τ (λ - sS)(X - K)S)` with `K = (λ - sS)⁻¹`, `λ = m⁻²`, `|λ| = 1`, and
`S = (1 + B)/2` with `‖B‖ ≤ 1` gives `‖(λ - S)⁻¹‖ ≤ δ⁻¹`, `δ = |λ - 1/2| - 1/2 = √(9/4 - E²/2) - 1/2 > 0`.
(Moved from the proof of Proposition 8.11.)
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

namespace QD.Lib.BranchRegularity

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The perturbed Jacobian is invertible.** -/
lemma isUnit_one_sub_of_near {S B X : Matrix n n ℂ} {lam : ℂ} {s δ ε : ℝ} (hSB : S = (2⁻¹ : ℂ) • (1 + B)) (hB : ‖B‖ ≤ 1)
    (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖lam - 1 / 2‖) (hlam1 : ‖lam‖ ≤ 1) (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hX : (1 - s) * ‖X - (lam • (1 : Matrix n n ℂ) - (s : ℂ) • S)⁻¹‖ ≤ ε) (hε : 2 * ε < δ) :
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (X * S)) := by
  have hone : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]; exact ContinuousLinearMap.norm_id_le
  have hS1 : ‖S‖ ≤ 1 := by
    rw [hSB, norm_smul]
    have h1 : ‖(1 : Matrix n n ℂ) + B‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
    calc ‖(2⁻¹ : ℂ)‖ * ‖1 + B‖ ≤ 2⁻¹ * 2 := by
          rw [norm_inv, Complex.norm_ofNat]; exact mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 := by norm_num
  -- `lam - S` and `lam - sS` as resolvents of `B/2` and `sB/2`
  have hhalf : ‖(2⁻¹ : ℂ) • B‖ ≤ 1 / 2 := by
    rw [norm_smul, norm_inv, Complex.norm_ofNat]; linarith
  have eS : lam • (1 : Matrix n n ℂ) - S = (lam - 2⁻¹) • (1 : Matrix n n ℂ) - (2⁻¹ : ℂ) • B := by
    rw [hSB]; module
  have eS' : lam • (1 : Matrix n n ℂ) - (s : ℂ) • S = (lam - (s : ℂ) * 2⁻¹) • (1 : Matrix n n ℂ) -
      ((s : ℂ) * 2⁻¹) • B := by
    rw [hSB]; module
  obtain ⟨hU, hUinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le hhalf (show 1 / 2 < ‖lam - 2⁻¹‖ by
    have : (2⁻¹ : ℂ) = 1 / 2 := by norm_num
    rw [this]; linarith)
  rw [← eS] at hU hUinv
  have hsB : ‖((s : ℂ) * 2⁻¹) • B‖ ≤ s / 2 := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0, norm_inv, Complex.norm_ofNat]
    nlinarith
  have hfar : s / 2 < ‖lam - (s : ℂ) * 2⁻¹‖ := by
    have e : lam - (s : ℂ) * 2⁻¹ = (lam - 1 / 2) + (((1 - s) / 2 : ℝ) : ℂ) := by push_cast; ring
    have := norm_sub_norm_le (lam - 1 / 2) (-(((1 - s) / 2 : ℝ) : ℂ))
    rw [sub_neg_eq_add, ← e, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)] at this
    linarith
  obtain ⟨hV, -⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le hsB hfar
  rw [← eS'] at hV
  set A := lam • (1 : Matrix n n ℂ) - S with hA
  set V := lam • (1 : Matrix n n ℂ) - (s : ℂ) • S with hVdef
  set K := V⁻¹ with hK
  have hVK : V * K = 1 := Matrix.mul_nonsing_inv V ((Matrix.isUnit_iff_isUnit_det V).1 hV)
  have hAinv : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).1 hU)
  -- the factorization
  set P := A⁻¹ * (((1 - s : ℝ) : ℂ) • (V * ((X - K) * S))) with hP
  have hfac : V * (1 - ((1 - s : ℝ) : ℂ) • (X * S)) = A * (1 - P) := by
    have hVS : V * (K * S) = S := by rw [← mul_assoc, hVK, one_mul]
    have e1 : V * (1 - ((1 - s : ℝ) : ℂ) • (X * S)) =
        V - ((1 - s : ℝ) : ℂ) • (V * ((X - K) * S)) - ((1 - s : ℝ) : ℂ) • S := by
      simp only [mul_sub, mul_one, Matrix.mul_smul, sub_mul, hVS, smul_sub]; abel
    rw [e1, mul_sub, mul_one, hP, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc A A⁻¹, hAinv, Matrix.one_mul, hVdef, hA]
    simp only [Complex.ofReal_sub, Complex.ofReal_one]
    module
  -- the perturbation is small
  have hVn : ‖V‖ ≤ 2 := by
    rw [hVdef]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs0]
    nlinarith [norm_nonneg lam, norm_nonneg (1 : Matrix n n ℂ)]
  have hPn : ‖P‖ < 1 := by
    have hAi : ‖A⁻¹‖ ≤ δ⁻¹ := by
      refine hUinv.trans (inv_anti₀ hδ ?_)
      have : (2⁻¹ : ℂ) = 1 / 2 := by norm_num
      rw [this]; linarith
    have hτ : 0 ≤ 1 - s := by linarith
    calc ‖P‖ ≤ ‖A⁻¹‖ * ((1 - s) * (‖V‖ * (‖X - K‖ * ‖S‖))) := by
          rw [hP]
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hτ]
          refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hτ
          exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ δ⁻¹ * (2 * ε) := by
          refine mul_le_mul hAi ?_ (by positivity) (inv_nonneg.2 hδ.le)
          have h1 : ‖X - K‖ * ‖S‖ ≤ ‖X - K‖ := mul_le_of_le_one_right (norm_nonneg _) hS1
          calc (1 - s) * (‖V‖ * (‖X - K‖ * ‖S‖)) ≤ (1 - s) * (2 * ‖X - K‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul hVn h1 (by positivity) (by norm_num)) hτ
            _ = 2 * ((1 - s) * ‖X - K‖) := by ring
            _ ≤ 2 * ε := by linarith
      _ < 1 := by
          rw [inv_mul_lt_iff₀ hδ]; linarith
  obtain ⟨hW, -⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (A := P) (a := (1 : ℂ)) (q := ‖P‖) le_rfl (by rw [norm_one]; exact hPn)
  rw [one_smul] at hW
  have hprod : IsUnit (V * (1 - ((1 - s : ℝ) : ℂ) • (X * S))) := by rw [hfac]; exact hU.mul hW
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_mul] at hprod
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_of_mul_isUnit_right hprod

lemma mscBoundary_re (E : ℝ) : (mscBoundary E).re = -(E / 2) := by simp [mscBoundary]

lemma mscBoundary_im (E : ℝ) : (mscBoundary E).im = Real.sqrt (4 - E ^ 2) / 2 := by
  simp [mscBoundary]; ring

/-- `|m_sc(E + i0)| = 1` for `|E| ≤ 2`. -/
lemma norm_mscBoundary {E : ℝ} (hE : E ^ 2 ≤ 4) : ‖mscBoundary E‖ = 1 := by
  have hs : Real.sqrt (4 - E ^ 2) ^ 2 = 4 - E ^ 2 := Real.sq_sqrt (by linarith)
  have h : ‖mscBoundary E‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mscBoundary_re, mscBoundary_im]
    nlinarith [hs]
  have := norm_nonneg (mscBoundary E)
  nlinarith

/-- `|λ - 1/2|² = 9/4 - E²/2` for `λ = m_sc(E + i0)⁻²`. -/
lemma norm_lam_sub_half_sq {E : ℝ} (hE : E ^ 2 ≤ 4) :
    ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ ^ 2 = 9 / 4 - E ^ 2 / 2 := by
  have hm := norm_mscBoundary hE
  have hm0 : mscBoundary E ≠ 0 := by
    intro h; rw [h, norm_zero] at hm; exact zero_ne_one hm
  have hmm : mscBoundary E * mscBoundary E ≠ 0 := mul_ne_zero hm0 hm0
  have e : (mscBoundary E * mscBoundary E)⁻¹ - 1 / 2 = (2⁻¹ : ℂ) * (2 - mscBoundary E * mscBoundary E) *
      (mscBoundary E * mscBoundary E)⁻¹ := by field_simp
  rw [e, norm_mul, norm_mul, norm_inv, norm_inv, norm_mul, hm, mul_one, inv_one, mul_one, Complex.norm_ofNat, mul_pow,
    Complex.sq_norm, Complex.normSq_apply]
  have hs : Real.sqrt (4 - E ^ 2) ^ 2 = 4 - E ^ 2 := Real.sq_sqrt (by linarith)
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, mscBoundary_re, mscBoundary_im,
    Complex.re_ofNat, Complex.im_ofNat]
  nlinarith [hs]

end QD.Lib.BranchRegularity
