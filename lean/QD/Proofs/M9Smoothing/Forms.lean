module

public import QD.Proofs.M9Smoothing.Replace
public import QD.Lib.Resolvent
public import QD.Lib.SiteTrace

/-!
# `𝒲`, `Ψ`, the continued transfer and conjugation

proof of Lemma 14.12: `Ψ` is bounded by coercivity; "Substituting the continued two-resolvent matrix in
(3.1) and using (14.13) gives `𝓕_{J₊^{-2}} = (Id - T Ψ Tᵗ)/(1 - b₊)`"; "`Y = i(Ψ - Ψᵗ)` ... is a bounded Hermitian
matrix by coercivity. Conjugating the Hermitian input transposes the shifted resolvent at fixed upper parameter ... It therefore
transposes `X`, `𝓕` and `𝒞` and preserves `T`."
-/

@[expose] public section

open Matrix QD.Lib.Smooth QD.Lib.RelNormForms
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate
open QD.Lib.Smooth hiding sq

namespace QD.M9Smoothing

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ}

/-! ### The inverse of `𝒲` -/

lemma norm_le_of_sq_mulVec {A : Matrix Λ Λ ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x : Λ → ℂ, √(QD.Lib.Smooth.sq (A *ᵥ x)) ≤ c * √(QD.Lib.Smooth.sq x)) : ‖A‖ ≤ c := by
  change ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ ≤ c
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun v => ?_
  have hn : ∀ u : Λ → ℂ, ‖(WithLp.toLp 2 u : EuclideanSpace ℂ Λ)‖ = √(QD.Lib.Smooth.sq u) := fun u => by
    rw [EuclideanSpace.norm_eq]
    rfl
  have e : Matrix.toEuclideanCLM (𝕜 := ℂ) A v = WithLp.toLp 2 (A *ᵥ v.ofLp) := by
    rw [← Matrix.toEuclideanCLM_toLp]
  have e2 : v = WithLp.toLp 2 v.ofLp := rfl
  rw [e]
  conv_rhs => rw [e2]
  rw [hn, hn]
  exact h _

/-- `𝒲` is invertible and `‖Ψ‖ ≤ 4`. -/
lemma isUnit_W_and_norm_psi (hS : IsWalk S) (J : ℝ) {b η : ℝ} (hb0 : 0 < b) (hbh : b ≤ 1 / 2) (hη : η ≤ 1 / 2)
    {T C : Matrix Λ Λ ℂ} (hd : IsData S J η T C) :
    IsUnit (smoothingW b (formP T) C) ∧ ‖smoothingPsi b (smoothingW b (formP T) C)‖ ≤ 4 := by
  set W := smoothingW b (formP T) C with hW
  have key : ∀ w : Λ → ℂ, b * √(QD.Lib.Smooth.sq w) ≤ 4 * √(QD.Lib.Smooth.sq (W *ᵥ w)) := by
    intro w
    have hC : phi J S + (C - phi J S) = C := add_sub_cancel _ _
    have h := quarter_coercive hS J (b := b) (η := η) (T := T) (Y := C - phi J S) hb0.le hbh hd.1 hd.2.1 w hη
      (hd.2.2.1 w w)
    rw [hC, ← hW] at h
    have h1 : (star w ⬝ᵥ (W *ᵥ w)).re ≤ √(QD.Lib.Smooth.sq w) * √(QD.Lib.Smooth.sq (W *ᵥ w)) := by
      refine (Complex.re_le_norm _).trans ?_
      have h := norm_dot_le (1 : Matrix Λ Λ ℂ) w (W *ᵥ w)
      rw [one_mulVec] at h
      refine h.trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
      refine mul_le_of_le_one_left (Real.sqrt_nonneg _) ?_
      refine norm_le_of_sq_mulVec zero_le_one fun x => ?_
      rw [one_mulVec, one_mul]
    have h2 : b * QD.Lib.Smooth.sq w ≤ 4 * (√(QD.Lib.Smooth.sq w) * √(QD.Lib.Smooth.sq (W *ᵥ w))) := by
      have := sq_nonneg (formLen (phi J S) w)
      linarith
    have s0 : 0 ≤ QD.Lib.Smooth.sq w := sq_nonneg' w
    rcases (Real.sqrt_nonneg (QD.Lib.Smooth.sq w)).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]
      exact mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    · refine le_of_mul_le_mul_right ?_ h0
      rw [mul_assoc, Real.mul_self_sqrt s0]
      linarith only [h2]
  have hu : IsUnit W := by
    rw [← mulVec_injective_iff_isUnit]
    intro x y hxy
    have h := key (x - y)
    rw [mulVec_sub, hxy, sub_self] at h
    have h0 : QD.Lib.Smooth.sq (0 : Λ → ℂ) = 0 := by simp [QD.Lib.Smooth.sq]
    rw [h0, Real.sqrt_zero, mul_zero] at h
    have h1 : √(QD.Lib.Smooth.sq (x - y)) = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h hb0) (Real.sqrt_nonneg _)
    rw [Real.sqrt_eq_zero (sq_nonneg' _)] at h1
    funext i
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg ‖(x - y) i‖).1 h1 i (Finset.mem_univ i)
    rw [sq_eq_zero_iff, norm_eq_zero, Pi.sub_apply, sub_eq_zero] at h2
    exact h2
  refine ⟨hu, norm_le_of_sq_mulVec (by norm_num) fun x => ?_⟩
  have h := key (W⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 hu), one_mulVec] at h
  have e : QD.Lib.Smooth.sq (smoothingPsi b W *ᵥ x) = b ^ 2 * QD.Lib.Smooth.sq (W⁻¹ *ᵥ x) := by
    unfold QD.Lib.Smooth.sq smoothingPsi
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mulVec, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hb0.le]
  rw [e, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hb0.le]
  exact h

/-! ### Real matrices -/

/-- A matrix with real entries. -/
def IsRealM {n : Type*} (A : Matrix n n ℂ) : Prop := A.map (starRingEnd ℂ) = A

section Real

variable {n : Type*} {A B : Matrix n n ℂ}

lemma isRealM_iff : IsRealM A ↔ ∀ i j, (A i j).im = 0 := by
  unfold IsRealM
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    rw [map_apply] at this
    exact Complex.conj_eq_iff_im.1 this
  · intro h
    ext i j
    rw [map_apply]
    exact Complex.conj_eq_iff_im.2 (h i j)

lemma IsRealM.add (hA : IsRealM A) (hB : IsRealM B) : IsRealM (A + B) := by
  rw [isRealM_iff] at *
  exact fun i j => by rw [Matrix.add_apply, Complex.add_im, hA, hB, add_zero]

lemma IsRealM.sub (hA : IsRealM A) (hB : IsRealM B) : IsRealM (A - B) := by
  rw [isRealM_iff] at *
  exact fun i j => by rw [Matrix.sub_apply, Complex.sub_im, hA, hB, sub_zero]

lemma IsRealM.smul (hA : IsRealM A) (r : ℝ) : IsRealM ((r : ℂ) • A) := by
  rw [isRealM_iff] at *
  exact fun i j => by rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, hA, mul_zero]

lemma IsRealM.transpose (hA : IsRealM A) : IsRealM Aᵀ := by
  rw [isRealM_iff] at *
  exact fun i j => hA j i

lemma isRealM_cplx (R : Matrix n n ℝ) : IsRealM (cplx R) :=
  isRealM_iff.2 fun i j => by rw [cplx, map_apply, Complex.ofReal_im]

variable [Fintype n] [DecidableEq n]

omit [Fintype n] in
lemma isRealM_one : IsRealM (1 : Matrix n n ℂ) :=
  isRealM_iff.2 fun i j => by
    rw [one_apply]
    split_ifs <;> simp

omit [DecidableEq n] in
lemma IsRealM.mul (hA : IsRealM A) (hB : IsRealM B) : IsRealM (A * B) := by
  unfold IsRealM at *
  rw [Matrix.map_mul, hA, hB]

lemma IsRealM.inv (hA : IsRealM A) : IsRealM A⁻¹ := by
  have e : ∀ X : Matrix n n ℂ, X.map (starRingEnd ℂ) = (Xᴴ)ᵀ := fun X => by
    ext i j
    rfl
  unfold IsRealM at *
  rw [e, conjTranspose_nonsing_inv, transpose_nonsing_inv, ← e, hA]

end Real

/-- `Ψ` is real when `T` and `𝒞` are. -/
lemma isRealM_psi {b : ℝ} {T C : Matrix Λ Λ ℂ} (hT : IsRealM T) (hC : IsRealM C) :
    IsRealM (smoothingPsi b (smoothingW b (formP T) C)) := by
  unfold smoothingPsi smoothingW formP
  exact ((((hT.transpose.mul hT).smul b).add (hC.smul (1 - b))).inv).smul b

/-- `i(Ψ - Ψᵗ)` is Hermitian for real `Ψ`. -/
lemma isHermitian_anti {n : Type*} {P : Matrix n n ℂ} (hP : IsRealM P) :
    (Complex.I • (P - Pᵀ)).IsHermitian := by
  rw [isRealM_iff] at hP
  refine Matrix.IsHermitian.ext fun i j => ?_
  have h : ∀ i j, conj (P i j) = P i j := fun i j => Complex.conj_eq_iff_im.2 (hP i j)
  simp only [Matrix.smul_apply, Matrix.sub_apply, transpose_apply, smul_eq_mul, star_mul', Complex.star_def, map_sub,
    Complex.conj_I, h]
  ring

/-! ### The continued transfer -/

/-- `𝓕_{J₊^{-2}} = (Id - T (b W⁻¹) Tᵗ)/(1 - b)` (proof of Lemma 14.12), as an algebraic identity. -/
lemma transfer_continuation_eq {n : Type*} [Fintype n] [DecidableEq n] (S : Matrix n n ℝ) (X T : Matrix n n ℂ)
    {τ b : ℝ} (hb : b ≠ 1) (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))))
    (hM : IsUnit (1 - ((τ - b * τ : ℝ) : ℂ) • (X * cplx S))) (hT : IsUnit T)
    (hW : IsUnit (smoothingW b (formP T) (comparisonC T (transfer S τ X)))) :
    transfer S (b * τ) (continuation S (τ - b * τ) X) =
      ((1 - b : ℝ) : ℂ)⁻¹ • (1 - T * smoothingPsi b (smoothingW b (formP T) (comparisonC T (transfer S τ X))) * Tᵀ) := by
  set L : Matrix n n ℂ := 1 - cplx S with hL
  set N := 1 + (τ : ℂ) • (X * L) with hNdef
  set Md := 1 - ((τ - b * τ : ℝ) : ℂ) • (X * cplx S) with hMd
  set F := transfer S τ X with hF
  set D := (b : ℂ) • (1 : Matrix n n ℂ) + ((1 - b : ℝ) : ℂ) • F with hD
  set W := smoothingW b (formP T) (comparisonC T F) with hWdef
  have hNd := (isUnit_iff_isUnit_det _).1 hN
  have hMdd := (isUnit_iff_isUnit_det _).1 hM
  have hTd := (isUnit_iff_isUnit_det _).1 hT
  have hTtd : IsUnit (Tᵀ).det := by rwa [det_transpose]
  have hWd := (isUnit_iff_isUnit_det _).1 hW
  have hWD : W = Tᵀ * D * T := by
    rw [hWdef, hD, smoothingW, formP, comparisonC, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
  have hDd : IsUnit D.det := by
    have h := hWd
    rw [hWD, det_mul, det_mul] at h
    exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left h)
  have hNF : N * (1 - F) = (τ : ℂ) • X := by
    have e : 1 - F = N⁻¹ * ((τ : ℂ) • X) := by
      rw [hF, transfer, sub_sub_cancel]
    rw [e, ← Matrix.mul_assoc, mul_nonsing_inv _ hNd, Matrix.one_mul]
  have hK : Md + ((b * τ : ℝ) : ℂ) • (X * L) = N * D := by
    have e1 : N * D = N - ((1 - b : ℝ) : ℂ) • (N * (1 - F)) := by
      have e : D = 1 - ((1 - b : ℝ) : ℂ) • (1 - F) := by
        rw [hD]
        push_cast
        module
      rw [e, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
    have e2 : X * L = X - X * cplx S := by rw [hL, Matrix.mul_sub, Matrix.mul_one]
    rw [e1, hNF, hMd, hNdef, e2]
    push_cast
    module
  have hY : 1 + ((b * τ : ℝ) : ℂ) • (continuation S (τ - b * τ) X * L) = Md⁻¹ * (N * D) := by
    rw [← hK, continuation, ← hMd, Matrix.mul_add, nonsing_inv_mul _ hMdd, Matrix.mul_smul, Matrix.mul_assoc]
  have hinv : (1 + ((b * τ : ℝ) : ℂ) • (continuation S (τ - b * τ) X * L))⁻¹ *
      (((b * τ : ℝ) : ℂ) • continuation S (τ - b * τ) X) = (b : ℂ) • (D⁻¹ * (1 - F)) := by
    have e : ((b * τ : ℝ) : ℂ) • continuation S (τ - b * τ) X = (b : ℂ) • (Md⁻¹ * ((τ : ℂ) • X)) := by
      rw [continuation, ← hMd, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
    rw [hY, e, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ hMdd, Matrix.mul_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Md, mul_nonsing_inv _ hMdd, Matrix.one_mul, Matrix.mul_assoc, ← hNF,
      ← Matrix.mul_assoc N⁻¹, nonsing_inv_mul _ hNd, Matrix.one_mul]
  have hb1 : ((1 - b : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero, sub_eq_zero]
    exact fun h => hb h.symm
  have h1F : 1 - F = ((1 - b : ℝ) : ℂ)⁻¹ • (1 - D) := by
    rw [eq_inv_smul_iff₀ hb1, hD]
    push_cast
    module
  have hpsi : T * smoothingPsi b W * Tᵀ = (b : ℂ) • D⁻¹ := by
    have e : W⁻¹ = T⁻¹ * (D⁻¹ * (Tᵀ)⁻¹) := by
      rw [hWD, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    rw [smoothingPsi, Matrix.mul_smul, Matrix.smul_mul, e, ← Matrix.mul_assoc T, mul_nonsing_inv _ hTd,
      Matrix.one_mul, Matrix.mul_assoc, nonsing_inv_mul _ hTtd, Matrix.mul_one]
  rw [transfer, ← hL, hinv, hpsi, h1F, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_one, nonsing_inv_mul _ hDd]
  rw [eq_inv_smul_iff₀ hb1, smul_sub, smul_comm ((1 - b : ℝ) : ℂ), smul_inv_smul₀ hb1, Complex.ofReal_sub,
    Complex.ofReal_one, sub_smul, one_smul, smul_sub]
  abel

/-- The norm of the antisymmetric part of the continued transfer. -/
lemma norm_antisymm_le [Nonempty Λ] {b : ℝ} (hbh : b ≤ 1 / 2) {T Ψ F : Matrix Λ Λ ℂ} (hT : ‖T - 1‖ ≤ 1 / 2)
    (hF : F = ((1 - b : ℝ) : ℂ)⁻¹ • (1 - T * Ψ * Tᵀ)) : ‖F - Fᵀ‖ ≤ 5 * ‖Complex.I • (Ψ - Ψᵀ)‖ := by
  have hT1 : ‖T‖ ≤ 3 / 2 := by
    have h := norm_le_norm_add_norm_sub' T 1
    rw [CStarRing.norm_one] at h
    linarith
  have hTt : ‖Tᵀ‖ ≤ 3 / 2 := (QD.Lib.MatrixBasics.norm_transpose_le_self T).trans hT1
  have e : F - Fᵀ = ((1 - b : ℝ) : ℂ)⁻¹ • (T * (Ψᵀ - Ψ) * Tᵀ) := by
    rw [hF, transpose_smul, transpose_sub, transpose_one, transpose_mul, transpose_mul, transpose_transpose,
      ← smul_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc T Ψᵀ]
    congr 1
    abel
  have hc : ‖((1 - b : ℝ) : ℂ)⁻¹‖ ≤ 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hn : ‖Ψᵀ - Ψ‖ = ‖Complex.I • (Ψ - Ψᵀ)‖ := by
    rw [norm_smul, Complex.norm_I, one_mul, norm_sub_rev]
  have h1 : ‖T * (Ψᵀ - Ψ) * Tᵀ‖ ≤ 3 / 2 * ‖Complex.I • (Ψ - Ψᵀ)‖ * (3 / 2) := by
    rw [← hn]
    refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hT1 (norm_nonneg _))) hTt (norm_nonneg _)
      (mul_nonneg (by norm_num) (norm_nonneg _)))
  rw [e, norm_smul]
  refine (mul_le_mul hc h1 (norm_nonneg _) (by norm_num)).trans ?_
  nlinarith only [norm_nonneg (Complex.I • (Ψ - Ψᵀ))]

/-! ### Conjugation of the input -/

lemma twoRes_transpose (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Aᵀ Bᵀ = (twoRes A B)ᵀ := by
  ext x y
  simp only [twoRes, transpose_apply]
  rw [Finset.sum_comm]

lemma shiftedResolvent_transpose (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) : shiftedResolvent Hᵀ S s z g = (shiftedResolvent H S s z g)ᵀ := by
  have e : shiftedArg Hᵀ S s z g = (shiftedArg H S s z g)ᵀ := by
    simp only [shiftedArg, transpose_sub, transpose_smul, transpose_one, orbDiag, diagonal_transpose]
  rw [shiftedResolvent, shiftedResolvent, e, transpose_nonsing_inv]

lemma twoRes_conj_transpose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Gᵀ (Gᵀ)ᴴ = (twoRes G Gᴴ)ᵀ := by
  have e : (Gᵀ)ᴴ = (Gᴴ)ᵀ := by
    ext i j
    rfl
  rw [e, twoRes_transpose]

lemma isPositiveBranch_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {s E : ℝ} {g : Λ → ℂ}
    (h : IsPositiveBranch H S s E g) : IsPositiveBranch Hᵀ S s E g := by
  obtain ⟨h1, ⟨h2, h3⟩, h4, h5⟩ := h
  refine ⟨h1, ⟨?_, fun x => ?_⟩, h4, ?_⟩
  · have e : shiftedArg Hᵀ S s E g = (shiftedArg H S s E g)ᵀ := by
      simp only [shiftedArg, transpose_sub, transpose_smul, transpose_one, orbDiag, diagonal_transpose]
    rw [e]
    exact (isUnit_iff_isUnit_det _).2 (by rw [det_transpose]; exact (isUnit_iff_isUnit_det _).1 h2)
  · rw [shiftedResolvent_transpose]
    exact h3 x
  · rw [shiftedResolvent_transpose, twoRes_transpose, ← QD.Lib.twoRes_swap]
    exact h5

/-- The transfer matrix of the transposed two-resolvent matrix is the transposed transfer matrix. -/
lemma transfer_transpose {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : (cplx S)ᵀ = cplx S)
    (τ : ℝ) (X : Matrix n n ℂ) (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) :
    IsUnit (1 + (τ : ℂ) • (Xᵀ * (1 - cplx S))) ∧ transfer S τ Xᵀ = (transfer S τ X)ᵀ := by
  set L : Matrix n n ℂ := 1 - cplx S with hL
  have hLt : Lᵀ = L := by rw [hL, transpose_sub, transpose_one, hS]
  set A := (τ : ℂ) • Xᵀ with hA
  have e1 : (1 + (τ : ℂ) • (X * L))ᵀ = 1 + L * A := by
    rw [transpose_add, transpose_one, transpose_smul, transpose_mul, hLt, hA, Matrix.mul_smul]
  have e2 : (τ : ℂ) • (Xᵀ * L) = A * L := by rw [hA, Matrix.smul_mul]
  have h1 : IsUnit (1 + L * A).det := by
    rw [← e1, det_transpose]
    exact (isUnit_iff_isUnit_det _).1 hN
  have h2 : IsUnit (1 + A * L).det := by rwa [det_one_add_mul_comm]
  refine ⟨by rw [e2]; exact (isUnit_iff_isUnit_det _).2 h2, ?_⟩
  have hpush : A * (1 + L * A)⁻¹ = (1 + A * L)⁻¹ * A := by
    have h : (1 + A * L) * A = A * (1 + L * A) := by
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    have h' : (1 + A * L)⁻¹ * ((1 + A * L) * A) * (1 + L * A)⁻¹ =
        (1 + A * L)⁻¹ * (A * (1 + L * A)) * (1 + L * A)⁻¹ := by rw [h]
    rw [← Matrix.mul_assoc, nonsing_inv_mul _ h2, Matrix.one_mul, ← Matrix.mul_assoc, Matrix.mul_assoc _ (1 + L * A),
      mul_nonsing_inv _ h1, Matrix.mul_one] at h'
    exact h'
  have e3 : ((τ : ℂ) • X)ᵀ = A := by rw [transpose_smul]
  rw [transfer, transfer, ← hL, e2, ← hA, transpose_sub, transpose_one, transpose_mul, transpose_nonsing_inv, e1, e3,
    hpush]

end QD.M9Smoothing
