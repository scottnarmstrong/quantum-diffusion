module

public import QD.Statements.M1.M1Recover
public import QD.Defs.M9.Event
public import QD.Defs.M9.Smoothing
public import QD.Lib.Walk
public import QD.Lib.PairBounds
public import QD.Lib.GridTerm
public import QD.Lib.InputchangeShared
public import QD.Lib.RealTEq
public import QD.Lib.RefForm
public import QD.Lib.SmoothCompare
public import QD.Lib.BranchRegularity.Branch
public import QD.Lib.BranchRegularity.Margin
public import QD.Lib.WalkKernelReal
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the real transform, Lemma 5.13 at a branch, and the factor bounds at a real energy

The kernel and factor bounds are moved from `QD.Proofs.M9Base.Det`, with the hypotheses on the pointwise traces
replaced by a bound on `‖T - 1‖` (proof of Lemma 14.16), for Lemma 14.16.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.RealFactors

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The bulk lower bound `v_* = Im msc(E+i0) ≥ √(4 - A²)/2`. -/
lemma msc_im_lower {E A : ℝ} (hE : |E| ≤ A) (hA : A < 2) :
    0 < √(4 - A ^ 2) / 2 ∧ √(4 - A ^ 2) / 2 ≤ (mscBoundary E).im ∧ E ^ 2 ≤ 4 := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have hE2 : E ^ 2 ≤ A ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hA2 : A ^ 2 < 4 := by nlinarith
  refine ⟨?_, ?_, hE2.trans hA2.le⟩
  · exact div_pos (Real.sqrt_pos.2 (by linarith)) two_pos
  · rw [QD.Lib.BranchRegularity.mscBoundary_im]
    exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) zero_le_two

/-- The real transform has real entries, at any trace vector. -/
lemma realT_im_eq_zero (𝒢 : Finpartition Λ) (s E : ℝ) (g : Λ → ℂ) (x y : Λ) :
    (realT (cellAverage 𝒢) s E g x y).im = 0 := by
  have hc : (((1 - s : ℝ) : ℂ) / (0 + ((1 - s : ℝ) : ℂ) * ((vStarReal E : ℝ) : ℂ))).im = 0 := by
    rw [zero_add, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_im]
  have h1 : (cellAverage 𝒢 x y).im = 0 := by
    rw [QD.Lib.cellAverage_eq_cplx, cplx, Matrix.map_apply, Complex.ofReal_im]
  have h2 : ((1 : Matrix Λ Λ ℂ) x y).im = 0 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h3 : ((((g x).im : ℝ) : ℂ) - ((vStarReal E : ℝ) : ℂ)).im = 0 := by
    rw [← Complex.ofReal_sub, Complex.ofReal_im]
  rw [QD.Lib.RealTEq.realT_eq, transformT, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_mul,
    Complex.add_im, smul_eq_mul, Complex.mul_im, Complex.mul_im, hc, h1, h2, h3]
  ring

/-- The real transform is close to the identity when the trace errors are small in root mean square on every cell. -/
lemma norm_realT_sub_one_le (𝒢 : Finpartition Λ) {s E A r : ℝ} {g : Λ → ℂ} (hs : s < 1) (hE : |E| ≤ A) (hA : A < 2)
    (hr : 0 ≤ r) (h : ∀ Q ∈ 𝒢.parts, rmsDeviation Q g (mscBoundary E) ≤ r) :
    ‖realT (cellAverage 𝒢) s E g - 1‖ ≤ r / (√(4 - A ^ 2) / 2) := by
  obtain ⟨hv0, hv, -⟩ := msc_im_lower hE hA
  have hvpos : 0 < vStarReal E := hv0.trans_le hv
  have hτ : (1 - s) ≠ 0 := by
    have : 0 < 1 - s := by linarith
    exact this.ne'
  set w : Λ → ℂ := fun x => (((g x).im : ℝ) : ℂ) - ((vStarReal E : ℝ) : ℂ) with hw
  have hT : realT (cellAverage 𝒢) s E g - 1 = ((vStarReal E : ℝ) : ℂ)⁻¹ • (Matrix.diagonal w * cellAverage 𝒢) := by
    have hc : ((1 - s : ℝ) : ℂ) / (0 + ((1 - s : ℝ) : ℂ) * ((vStarReal E : ℝ) : ℂ)) = ((vStarReal E : ℝ) : ℂ)⁻¹ := by
      rw [zero_add, div_mul_eq_div_div, div_self (by exact_mod_cast hτ), one_div]
    rw [QD.Lib.RealTEq.realT_eq, transformT, hc, add_sub_cancel_left]
  have h1 : ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ r :=
    QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 w hr fun Q hQ =>
      QD.Lib.InputchangeShared.boxMean_sub_im_le (h Q hQ)
  rw [hT, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le, inv_mul_eq_div]
  exact div_le_div₀ hr h1 hv0 hv

/-- `𝒰` of §3 is the reference form of §5 for a real transform close to the identity. -/
lemma realU_eq_refU {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ) {s E : ℝ}
    (hs : s < 1) {g : Λ → ℂ} (hT1 : ‖realT (cellAverage 𝒢) s E g - 1‖ < 1) :
    realU (walkMatrix c Λ) (cellAverage 𝒢) s E g = refU (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s E g) := by
  have hre := realT_im_eq_zero 𝒢 s E g
  set T := realT (cellAverage 𝒢) s E g with hTdef
  have hτ : 0 < 1 - s := by linarith
  have hTu : IsUnit T := by
    have h1 := isUnit_one_sub_of_norm_lt_one (x := 1 - T) (by rwa [norm_sub_rev])
    rwa [sub_sub_cancel] at h1
  have hTt : Tᵀ = Tᴴ := by
    ext x y
    rw [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    exact (Complex.conj_eq_iff_im.2 (hre y x)).symm
  obtain ⟨-, -, -, -, -, hpsd, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  have hAu : IsUnit (1 - cplx (walkMatrix c Λ) + ((1 - s : ℝ) : ℂ) • (Tᵀ * T)) := by
    have hP : (Tᵀ * T).PosDef := by
      rw [hTt]
      exact Matrix.PosDef.conjTranspose_mul_self T (Matrix.mulVec_injective_of_isUnit hTu)
    have hτc : (0 : ℂ) < ((1 - s : ℝ) : ℂ) := by exact_mod_cast hτ
    exact (Matrix.PosDef.posSemidef_add hpsd (hP.smul hτc)).isUnit
  rw [QD.Lib.RefForm.refU_eq_generalMinForm _ _ _ hTu hAu, realU, ← hTdef, formU, formP]

/-- The real relative error of §3 is the relative error of §5. -/
lemma relNorm_real_eq_relError {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {s E : ℝ} (hs : s < 1) {g : Λ → ℂ} (hT1 : ‖realT (cellAverage 𝒢) s E g - 1‖ < 1)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    relNorm (realU (walkMatrix c Λ) (cellAverage 𝒢) s E g)
        (realC (walkMatrix c Λ) (cellAverage 𝒢) s E g G - realU (walkMatrix c Λ) (cellAverage 𝒢) s E g) =
      relError (walkMatrix c Λ) (1 - s) (realT (cellAverage 𝒢) s E g) (twoRes G Gᴴ) := by
  rw [realU_eq_refU hc hdeg 𝒢 hs hT1, realC, relError]

/-- `‖τ K⁺‖ ≤ 1` at a real energy. -/
lemma norm_kernel_opp {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E s : ℝ} (hE : E ^ 2 ≤ 4)
    (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ‖walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ (1 - s)⁻¹ := by
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  have hl : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, QD.Lib.BranchRegularity.norm_mscBoundary hE]
    simp
  have hsS : ‖(s : ℂ) • cplx (walkMatrix c Λ)‖ ≤ s := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
    exact (mul_le_mul_of_nonneg_left hS hs0).trans (mul_one _).le
  have h := (QD.Lib.Walk.isUnit_and_norm_inv_le (a := 1) hsS (by rwa [norm_one])).2
  rw [norm_one] at h
  rwa [walkKernel, hl]

/-- `‖ℰ_τ‖ ≤ 2`. -/
lemma norm_energyForm_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {τ : ℝ} (hτ : 0 < τ) :
    ‖energyForm (walkMatrix c Λ) τ 0‖ ≤ 2 := by
  obtain ⟨-, -, -, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  set S := cplx (walkMatrix c Λ) with hSdef
  have hn : ‖((1 + τ : ℝ) : ℂ)‖ = 1 + τ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  obtain ⟨hu, hinv⟩ := QD.Lib.Walk.isUnit_and_norm_inv_le (a := ((1 + τ : ℝ) : ℂ)) hS (by rw [hn]; linarith)
  set B := ((1 + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) - S with hB
  have hinv' : ‖B⁻¹‖ ≤ τ⁻¹ := by
    refine hinv.trans (le_of_eq ?_)
    rw [hn, add_sub_cancel_left]
  have e : energyForm (walkMatrix c Λ) τ 0 = 1 - (τ : ℂ) • B⁻¹ := by
    have e1 : 1 - S + (((0 : ℝ) + τ : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) = B := by
      rw [hB, zero_add]
      push_cast
      module
    have e2 : 1 - S + ((0 : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ) = B - (τ : ℂ) • 1 := by
      rw [hB, Complex.ofReal_zero]
      push_cast
      module
    rw [energyForm, ← hSdef, e1, e2, Matrix.sub_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hu), Matrix.smul_mul, Matrix.one_mul]
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h2 : ‖(τ : ℂ) • B⁻¹‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
    exact (mul_le_mul_of_nonneg_left hinv' hτ.le).trans (mul_inv_cancel₀ hτ.ne').le
  linarith

/-- `(1 + τX(1 - S))⁻¹ = S + 𝓕(1 - S)`. -/
lemma inv_eq_add_transfer {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (τ : ℝ) (X : Matrix n n ℂ)
    (h : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    (1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹ = cplx S + transfer S τ X * (1 - cplx S) := by
  set A := 1 + (τ : ℂ) • (X * (1 - cplx S)) with hA
  have hAA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 h)
  have h1 : A⁻¹ * ((τ : ℂ) • X) * (1 - cplx S) = 1 - A⁻¹ := by
    have e : (τ : ℂ) • X * (1 - cplx S) = A - 1 := by rw [hA, add_sub_cancel_left, Matrix.smul_mul]
    rw [Matrix.mul_assoc, e, Matrix.mul_sub, hAA, Matrix.mul_one]
  rw [transfer, ← hA, Matrix.sub_mul, Matrix.one_mul, h1]
  abel

/-- The norm of an inverse under a small perturbation. -/
lemma norm_inv_le_of_near {n : Type*} [Fintype n] [DecidableEq n] {A B Bi : Matrix n n ℂ} {b e : ℝ} (hA : IsUnit A)
    (hB : Bi * B = 1) (hBi : ‖Bi‖ ≤ b) (he : ‖B - A‖ ≤ e) (hbe : b * e ≤ 1 / 2) : ‖A⁻¹‖ ≤ 2 * b := by
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hA)
  have h1 : A⁻¹ = Bi + Bi * (B - A) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, hB, Matrix.one_mul, Matrix.mul_assoc, hAA, Matrix.mul_one]
    abel
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hBi
  have h2 : ‖Bi * (B - A) * A⁻¹‖ ≤ b * e * ‖A⁻¹‖ := by
    refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul hBi he (norm_nonneg _) hb0)
  have h3 : ‖A⁻¹‖ ≤ b + b * e * ‖A⁻¹‖ := by
    conv_lhs => rw [h1]
    exact (norm_add_le _ _).trans (add_le_add hBi h2)
  have h4 := mul_le_mul_of_nonneg_right hbe (norm_nonneg A⁻¹)
  linarith

/-- The bound `‖(1 - τX⁺⁺S)⁻¹‖ ≤ 32/(4 - A²)` from the same-sign comparison (proof of Lemma 14.16).
-/
lemma repeated_bounds {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E A s μ : ℝ} (hE : |E| ≤ A)
    (hA : A < 2) (hs0 : 0 ≤ s) (hs1 : s < 1) {X : Matrix Λ Λ ℂ}
    (hX : (1 - s) * ‖X - walkKernel (walkMatrix c Λ) s (mscBoundary E) (mscBoundary E)‖ ≤ μ)
    (hu : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ)))) (hμ : μ * (16 / (4 - A ^ 2)) ≤ 1 / 2) :
    ‖((1 - s : ℝ) : ℂ) • X‖ ≤ 8 / (4 - A ^ 2) + μ ∧
      ‖(1 - ((1 - s : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ)))⁻¹‖ ≤ 32 / (4 - A ^ 2) := by
  obtain ⟨-, -, hE4⟩ := msc_im_lower hE hA
  obtain ⟨B, hSB, hB, hS, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  set S := walkMatrix c Λ with hSdef
  set m := mscBoundary E with hm
  have hm1 : ‖m‖ = 1 := QD.Lib.BranchRegularity.norm_mscBoundary hE4
  set l := walkLambda m m with hl
  have hln : ‖l‖ = 1 := by rw [hl, walkLambda, norm_inv, norm_mul, hm1, mul_one, inv_one]
  have hlam : 1 / 2 < ‖l - 1 / 2‖ := by
    have h := QD.Lib.BranchRegularity.norm_lam_sub_half_sq hE4
    rw [← hm, ← walkLambda, ← hl] at h
    have hE2 : E ^ 2 < 4 := by
      have : E ^ 2 ≤ A ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hE 2
      nlinarith [abs_nonneg E]
    nlinarith [norm_nonneg (l - 1 / 2)]
  have hunit : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → IsUnit (l • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S) := fun t h0 h1 =>
    QD.Lib.BranchRegularity.isUnit_lam_sub hSB hB h0 h1 hlam
  set K := walkKernel S s m m with hK
  set K1 := walkKernel S 1 m m with hK1
  have hKn : ‖K‖ ≤ 8 / (4 - A ^ 2) :=
    QD.Lib.WalkKernelReal.norm_walkKernel_real_le hE hA hc hdeg hs0 hs1.le
  have hK1n : ‖K1‖ ≤ 8 / (4 - A ^ 2) :=
    QD.Lib.WalkKernelReal.norm_walkKernel_real_le hE hA hc hdeg zero_le_one le_rfl
  have hτ : 0 ≤ 1 - s := by linarith
  have hτn : ‖((1 - s : ℝ) : ℂ)‖ = 1 - s := by rw [Complex.norm_real, Real.norm_of_nonneg hτ]
  have hXK : ‖((1 - s : ℝ) : ℂ) • (X - K)‖ ≤ μ := by rw [norm_smul, hτn]; exact hX
  constructor
  · have e : ((1 - s : ℝ) : ℂ) • X = ((1 - s : ℝ) : ℂ) • K + ((1 - s : ℝ) : ℂ) • (X - K) := by
      rw [smul_sub]; abel
    rw [e]
    refine (norm_add_le _ _).trans (add_le_add ?_ hXK)
    rw [norm_smul, hτn]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans hKn
  set P := l • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S with hP
  set Q := l • (1 : Matrix Λ Λ ℂ) - cplx S with hQ
  have hQu : IsUnit Q := by
    have h := hunit 1 zero_le_one le_rfl
    rwa [Complex.ofReal_one, one_smul] at h
  have hPK : P * K = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit s hs0 hs1.le))
  have hKP : K * P = 1 := Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 (hunit s hs0 hs1.le))
  have hK1Q : K1 * Q = 1 := by
    have e : K1 = Q⁻¹ := by rw [hK1, walkKernel, ← hl, Complex.ofReal_one, one_smul]
    rw [e]
    exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hQu)
  -- `1 - τKS = K (λ - S)`
  have hfac : 1 - ((1 - s : ℝ) : ℂ) • (K * cplx S) = K * Q := by
    have e : Q = P - ((1 - s : ℝ) : ℂ) • cplx S := by
      rw [hP, hQ]
      push_cast
      module
    rw [e, Matrix.mul_sub, hKP, Matrix.mul_smul]
  have hleft : K1 * P * (1 - ((1 - s : ℝ) : ℂ) • (K * cplx S)) = 1 := by
    rw [hfac, Matrix.mul_assoc, ← Matrix.mul_assoc P, hPK, Matrix.one_mul, hK1Q]
  have hPn : ‖P‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖l • (1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [norm_smul, hln, one_mul, Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have h2 : ‖(s : ℂ) • cplx S‖ ≤ 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs0]
      exact (mul_le_mul hs1.le hS (norm_nonneg _) zero_le_one).trans (mul_one 1).le
    linarith
  have hBi : ‖K1 * P‖ ≤ 16 / (4 - A ^ 2) := by
    refine (norm_mul_le _ _).trans ?_
    have h := mul_le_mul hK1n hPn (norm_nonneg _) ((norm_nonneg _).trans hK1n)
    exact h.trans (le_of_eq (by ring))
  have hdiff : ‖(1 - ((1 - s : ℝ) : ℂ) • (K * cplx S)) - (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S))‖ ≤ μ := by
    have e : (1 - ((1 - s : ℝ) : ℂ) • (K * cplx S)) - (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) =
        (((1 - s : ℝ) : ℂ) • (X - K)) * cplx S := by
      rw [Matrix.smul_mul, Matrix.sub_mul, smul_sub]
      abel
    rw [e]
    refine (norm_mul_le _ _).trans ?_
    exact (mul_le_mul hXK hS (norm_nonneg _) ((norm_nonneg _).trans hXK)).trans (mul_one _).le
  have h := norm_inv_le_of_near hu hleft hBi hdiff (by rwa [mul_comm])
  exact h.trans (le_of_eq (by ring))

/-- Lemma 5.13 at a positive branch of a Hermitian input. -/
lemma recover_branch (hMR : QD.M1Recover.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {A : ℝ}
    (hA : A < 2) : ∃ c₀ Cr : ℝ, 0 < c₀ ∧ 0 < Cr ∧
    ∀ (Λ : Finset (Fin 3 → ℤ)), IsBox Λ → ∀ (c : Cond), (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ) (𝒢 : Finpartition Λ) (E s μ t : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ),
      let S := walkMatrix c Λ
      let G := shiftedResolvent H S s (E : ℂ) g
      let T := realT (cellAverage 𝒢) s E g
      |E| ≤ A → 0 ≤ s → s < 1 → H.IsHermitian → IsPositiveBranch H S s E g → (∀ x, 0 < (g x).im) →
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) →
      relError S (1 - s) T (twoRes G Gᴴ) ≤ ENNReal.ofReal μ → ‖T - 1‖ ≤ t → 0 ≤ μ → 0 ≤ t → μ + t ≤ c₀ →
      (1 - s) * ‖twoRes G Gᴴ - walkKernel S s (mscBoundary E) (conj (mscBoundary E))‖ ≤ Cr * (μ + t) ∧
        ‖transfer S (1 - s) (twoRes G Gᴴ) - energyForm S (1 - s) 0‖ ≤ Cr * (μ + t) := by
  obtain ⟨c₀, Cr, hc₀, hCr, hrec⟩ := hMR cstar hc0 hc12
  refine ⟨c₀, Cr, hc₀, hCr, fun Λ hbox c hc hdeg M 𝒢 E s μ t H g => ?_⟩
  intro S G T hE hs0 hs1 hHerm hbr hpos hfac hrel hTn hμ0 ht0 hθc
  obtain ⟨-, -, -⟩ := msc_im_lower hE hA
  have hτ : 0 < 1 - s := by linarith
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  set X : Matrix Λ Λ ℝ := fun x y => (twoRes G Gᴴ x y).re with hXdef
  have hXv : ∀ x y, twoRes G Gᴴ x y = (((M : ℝ)⁻¹ * ∑ a, ∑ b, ‖G (x, a) (y, b)‖ ^ 2 : ℝ) : ℂ) :=
    QD.Lib.Resolvent.twoRes_conjTranspose G
  have hXc : cplx X = twoRes G Gᴴ := by
    ext x y
    rw [cplx, Matrix.map_apply, hXdef]
    simp only
    rw [hXv, Complex.ofReal_re]
  have hX0 : ∀ x y, 0 ≤ X x y := by
    intro x y
    rw [hXdef]
    simp only
    rw [hXv, Complex.ofReal_re]
    exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hEb : -2 < E ∧ E < 2 := by
    have := abs_le.1 hE
    constructor <;> linarith
  have hward := QD.Lib.Smooth.ward_pair hHerm hbr
  change WardPair S (1 - s) 0 (fun x => (((g x).im : ℝ) : ℂ)) (twoRes G Gᴴ) at hward
  rw [← hXc] at hward
  have hfacX : IsUnit (1 + ((1 - s : ℝ) : ℂ) • (cplx X * (1 - cplx S))) := by
    rw [hXc]
    exact hfac
  have hrelX : relError S (1 - s) T (cplx X) ≤ ENNReal.ofReal μ := by
    rw [hXc]
    exact hrel
  have hTeq : transformT (cellAverage 𝒢) (1 - s) 0 (vStarReal E : ℂ) (fun x => (((g x).im : ℝ) : ℂ)) = T :=
    (QD.Lib.RealTEq.realT_eq _ s E g).symm
  have hR := hrec Λ hbox c hc hdeg 𝒢 E hEb.1 hEb.2 s hs0 hs1 (fun x => (g x).im) X hpos hX0
  simp only at hR
  change WardPair S (1 - s) 0 (fun x => (((g x).im : ℝ) : ℂ)) (cplx X) → _ at hR
  rw [hTeq] at hR
  have hsum : relError S (1 - s) T (cplx X) + ENNReal.ofReal (matOpNorm (T - 1)) ≤ ENNReal.ofReal (μ + t) := by
    rw [ENNReal.ofReal_add hμ0 ht0, matOpNorm_eq_norm]
    exact add_le_add hrelX (ENNReal.ofReal_le_ofReal hTn)
  obtain ⟨-, -, hR1, hR2⟩ := hR hward hfacX (hsum.trans (ENNReal.ofReal_le_ofReal hθc))
  have hCθ : ENNReal.ofReal Cr * (relError S (1 - s) T (cplx X) + ENNReal.ofReal (matOpNorm (T - 1))) ≤
      ENNReal.ofReal (Cr * (μ + t)) := by
    rw [ENNReal.ofReal_mul hCr.le]
    exact mul_le_mul_right hsum _
  have h0 : 0 ≤ Cr * (μ + t) := mul_nonneg hCr.le (add_nonneg hμ0 ht0)
  constructor
  · have h := (le_self_add.trans hR1).trans hCθ
    rw [matOpNorm_eq_norm, ENNReal.ofReal_le_ofReal_iff h0, hXc] at h
    exact h
  · have h := hR2.trans hCθ
    rw [matOpNorm_eq_norm, ENNReal.ofReal_le_ofReal_iff h0, hXc] at h
    exact h

/-- **The factor bounds (14.11)** (proof of Lemma 14.16) from the same-sign comparison and Lemma 5.13. -/
lemma factor_bounds {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {E A s μ : ℝ} (hE : |E| ≤ A)
    (hA : A < 2) (hs0 : 0 ≤ s) (hs1 : s < 1) {T Xp Xpp : Matrix Λ Λ ℂ} (hT : ‖T - 1‖ ≤ 1 / 2)
    (hfac : IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xp * (1 - cplx (walkMatrix c Λ)))))
    (hK : (1 - s) * ‖Xp - walkKernel (walkMatrix c Λ) s (mscBoundary E) (conj (mscBoundary E))‖ ≤ 1)
    (hFE : ‖transfer (walkMatrix c Λ) (1 - s) Xp - energyForm (walkMatrix c Λ) (1 - s) 0‖ ≤ 1)
    (hpp : (1 - s) * ‖Xpp - walkKernel (walkMatrix c Λ) s (mscBoundary E) (mscBoundary E)‖ ≤ μ)
    (hbru : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (Xpp * cplx (walkMatrix c Λ)))) (hμb : μ * (16 / (4 - A ^ 2)) ≤ 1 / 2)
    (hμ1 : μ ≤ 1) :
    FactorBounds (walkMatrix c Λ) (1 - s) (7 + 40 / (4 - A ^ 2)) T Xp Xpp := by
  obtain ⟨-, -, hE4⟩ := msc_im_lower hE hA
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hE
  have h4A : 0 < 4 - A ^ 2 := by nlinarith
  have hτ : 0 < 1 - s := by linarith
  have hτ1 : 1 - s ≤ 1 := by linarith
  obtain ⟨-, -, -, hSn, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := c) (Λ := Λ) hc hdeg
  have hrep := repeated_bounds hc hdeg hE hA hs0 hs1 hpp hbru hμb
  set S := walkMatrix c Λ with hSdef
  set τ := 1 - s with hτdef
  have h40 : 40 / (4 - A ^ 2) = 8 / (4 - A ^ 2) + 32 / (4 - A ^ 2) := by ring
  have h8 : 0 ≤ 8 / (4 - A ^ 2) := div_nonneg (by norm_num) h4A.le
  have h32 : 8 ≤ 32 / (4 - A ^ 2) := by
    rw [le_div_iff₀ h4A]
    nlinarith [sq_nonneg A]
  have hTK : ‖T‖ ≤ 7 + 40 / (4 - A ^ 2) := by
    have h1 : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    have h2 := norm_le_norm_add_norm_sub' T 1
    linarith
  have hτn : ‖(τ : ℂ)‖ = τ := by rw [Complex.norm_real, Real.norm_of_nonneg hτ.le]
  have hXK : ‖(τ : ℂ) • Xp‖ ≤ 7 + 40 / (4 - A ^ 2) := by
    set K := walkKernel S s (mscBoundary E) (conj (mscBoundary E)) with hKdef
    have hKn : τ * ‖K‖ ≤ 1 := by
      have h := norm_kernel_opp (Λ := Λ) hc hdeg hE4 hs0 hs1
      rw [← hSdef, ← hKdef, ← hτdef] at h
      exact (mul_le_mul_of_nonneg_left h hτ.le).trans (mul_inv_cancel₀ hτ.ne').le
    have h1 : ‖Xp‖ ≤ ‖K‖ + ‖Xp - K‖ := norm_le_norm_add_norm_sub' _ _
    rw [norm_smul, hτn]
    have h2 := mul_le_mul_of_nonneg_left h1 hτ.le
    rw [mul_add] at h2
    linarith
  have hFn : ‖transfer S τ Xp‖ ≤ 3 := by
    have h1 := norm_le_norm_add_norm_sub' (transfer S τ Xp) (energyForm S τ 0)
    have h2 := norm_energyForm_le (Λ := Λ) hc hdeg hτ
    rw [← hSdef] at h2
    linarith
  have hinv : ‖(1 + (τ : ℂ) • (Xp * (1 - cplx S)))⁻¹‖ ≤ 7 + 40 / (4 - A ^ 2) := by
    rw [inv_eq_add_transfer S τ Xp hfac]
    have h1 : ‖1 - cplx S‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      have : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := by
        rw [Matrix.cstar_norm_def, map_one]
        exact ContinuousLinearMap.norm_id_le
      linarith
    have h2 : ‖transfer S τ Xp * (1 - cplx S)‖ ≤ 6 :=
      (norm_mul_le _ _).trans ((mul_le_mul hFn h1 (norm_nonneg _) (by norm_num)).trans (by norm_num))
    have h3 := norm_add_le (cplx S) (transfer S τ Xp * (1 - cplx S))
    linarith
  have hXpp : ‖(τ : ℂ) • Xpp‖ ≤ 7 + 40 / (4 - A ^ 2) := by
    have := hrep.1
    linarith
  have hipp : ‖(1 - (τ : ℂ) • (Xpp * cplx S))⁻¹‖ ≤ 7 + 40 / (4 - A ^ 2) := by
    have := hrep.2
    linarith
  refine ⟨⟨?_, ?_, hfac, ?_⟩, ?_, hbru, ?_⟩ <;> rw [matOpNorm_eq_norm]
  · exact hTK
  · exact hXK
  · exact hinv
  · exact hXpp
  · exact hipp

end QD.Lib.RealFactors
