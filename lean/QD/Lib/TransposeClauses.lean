module

public import QD.Defs.M9.Event
public import QD.Lib.TransposeResolvent
public import QD.Lib.TransposeBasics
public import QD.Lib.MatrixBasics
public import QD.Lib.SupDist
public import QD.Lib.SmoothCompare

/-!
# Library: the clauses of the regular and of the event conditions under transposition

proof of Lemma 14.12, §14.15 ("Conjugating the Hermitian input transposes the shifted resolvent … preserves `T`";
"intersect it with its image under conjugation"). For a Hermitian input `H̄ = Hᵀ`; the shifted resolvent is transposed with
the same trace field, `X⁺⁺` and `X⁺` are transposed, the walk kernels are symmetric and `𝒰⁰` is symmetric, so the crude
bounds, (G1), (G2), the transfer `𝒞⁰` (transposed), the block tails (rows and columns exchanged) and the relative norms
with respect to a symmetric form are unchanged. No law of the conjugate family is used.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.TransposeClauses

open QD.Lib.TransposeResolvent QD.Lib.TransposeBasics

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- For a Hermitian matrix the entrywise conjugate is the transpose. -/
lemma entrywiseConj_eq_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) :
    entrywiseConj H = Hᵀ := by
  ext i j
  rw [entrywiseConj, Matrix.map_apply, Matrix.transpose_apply]
  conv_lhs => rw [← hH]
  rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_conj]

/-- The relative norm with respect to a symmetric matrix does not see a transposition. -/
lemma relNorm_transpose_le {n : Type*} [Fintype n] {Φ : Matrix n n ℂ} (hΦ : Φᵀ = Φ) (Y : Matrix n n ℂ) :
    relNorm Φ Yᵀ ≤ relNorm Φ Y := by
  have hform : ∀ f : n → ℂ, star (star f) ⬝ᵥ (Φ *ᵥ star f) = star f ⬝ᵥ (Φ *ᵥ f) := by
    intro f
    rw [star_star, dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hΦ]
  refine sInf_le_sInf fun C hC f w => ?_
  have e : star f ⬝ᵥ (Yᵀ *ᵥ w) = star (star w) ⬝ᵥ (Y *ᵥ star f) := by
    rw [star_star, dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [e]
  refine (hC (star w) (star f)).trans_eq ?_
  rw [hform, hform, mul_right_comm]

lemma relNorm_transpose {n : Type*} [Fintype n] {Φ : Matrix n n ℂ} (hΦ : Φᵀ = Φ) (Y : Matrix n n ℂ) :
    relNorm Φ Yᵀ = relNorm Φ Y := by
  refine le_antisymm (relNorm_transpose_le hΦ Y) ?_
  have h := relNorm_transpose_le hΦ Yᵀ
  rwa [transpose_transpose] at h

/-- `𝒰 = 𝒫 - τ𝒫(1 - S + τ𝒫)⁻¹𝒫` is symmetric. -/
lemma formU_transpose {n : Type*} [Fintype n] [DecidableEq n] {S : Matrix n n ℝ} (hS : (cplx S)ᵀ = cplx S) (τ : ℝ)
    (T : Matrix n n ℂ) : (formU S τ T)ᵀ = formU S τ T := by
  have hP : (formP T)ᵀ = formP T := by rw [formP, transpose_mul, transpose_transpose]
  have hA : (1 - cplx S + (τ : ℂ) • formP T)ᵀ = 1 - cplx S + (τ : ℂ) • formP T := by
    rw [transpose_add, transpose_sub, transpose_one, hS, transpose_smul, hP]
  rw [formU, generalMinForm, transpose_sub, transpose_smul, transpose_mul, transpose_mul, hP, transpose_nonsing_inv, hA,
    Matrix.mul_assoc]

lemma block_transpose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block Gᵀ x y = (block G y x)ᵀ := by
  ext a b
  rfl

lemma matImPart_transpose {n : Type*} (A : Matrix n n ℂ) : matImPart Aᵀ = (matImPart A)ᵀ := by
  have e : (Aᵀ)ᴴ = (Aᴴ)ᵀ := by
    ext i j
    rfl
  rw [matImPart, matImPart, e, transpose_smul, transpose_sub]

/-- A real quadratic form does not see a transposition. -/
lemma form_transpose {n : Type*} [Fintype n] (Y : Matrix n n ℂ) (f : n → ℂ) : f ⬝ᵥ (Yᵀ *ᵥ f) = f ⬝ᵥ (Y *ᵥ f) := by
  rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]

/-- The PSD bounds on a block survive the transposition. -/
lemma posSemidef_sub_smul_transpose {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {c : ℂ}
    (h : (A - c • 1).PosSemidef) : (Aᵀ - c • 1).PosSemidef := by
  have e : Aᵀ - c • (1 : Matrix n n ℂ) = (A - c • 1)ᵀ := by rw [transpose_sub, transpose_smul, transpose_one]
  rw [e]
  exact h.transpose

lemma posSemidef_smul_sub_transpose {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {c : ℂ}
    (h : (c • 1 - A).PosSemidef) : (c • 1 - Aᵀ).PosSemidef := by
  have e : c • (1 : Matrix n n ℂ) - Aᵀ = (c • 1 - A)ᵀ := by rw [transpose_sub, transpose_smul, transpose_one]
  rw [e]
  exact h.transpose

/-- The norm of a block of the transposed matrix. -/
lemma norm_block_transpose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : ‖block Gᵀ x y‖ = ‖block G y x‖ := by
  rw [block_transpose, norm_transpose_eq]

lemma profile_comm (Cpr q J : ℝ) (x y : Fin 3 → ℤ) : profile Cpr q J x y = profile Cpr q J y x := by
  rw [profile, profile, QD.Lib.SupDist.supDist_comm]

lemma crude_transpose {Cpr q J R : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G) :
    CrudeBoundsCore Cpr q J R Hᵀ Gᵀ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩
  · change ‖Hᵀ‖ ≤ R
    rw [norm_transpose_eq]
    exact h1
  · rw [block_transpose, matImPart_transpose]
    exact ⟨posSemidef_sub_smul_transpose (h2 x).1, posSemidef_smul_sub_transpose (h2 x).2⟩
  · change ‖block Gᵀ x y‖ ≤ _
    rw [norm_block_transpose, profile_comm]
    exact h3 y x

/-- The displacement error is unchanged when `X` is transposed and the kernel is symmetric (the power is even). -/
lemma displacementError_transpose {τ η : ℝ} (i : Fin 3) {X K : Matrix Λ Λ ℂ} (hK : Kᵀ = K) :
    displacementError τ η i Xᵀ K = displacementError τ η i X K := by
  have e : (Matrix.of fun x y : Λ =>
      ((((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength τ η : ℂ)) ^ Numbers.displacementPower * (Xᵀ - K) x y)) =
      (Matrix.of fun x y : Λ =>
        ((((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength τ η : ℂ)) ^ Numbers.displacementPower * (X - K) x y))ᵀ := by
    ext x y
    have hp : Even Numbers.displacementPower := by
      rw [Numbers.displacementPower]
      decide
    have e1 : (((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength τ η : ℂ)) =
        -((((y.1 i - x.1 i : ℤ) : ℂ) / (heightLength τ η : ℂ))) := by
      push_cast
      ring
    have hk : K x y = K y x := by
      conv_lhs => rw [← hK]
      rfl
    have e2 : (Xᵀ - K) x y = (X - K) y x := by
      rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.transpose_apply, hk]
    rw [Matrix.transpose_apply, Matrix.of_apply, Matrix.of_apply, e1, hp.neg_pow, e2]
  rw [displacementError, displacementError, e]
  exact congrArg (heightLength τ η ^ (-2 : ℝ) * ·) (norm_transpose_eq _)

/-- Range one survives the transposition. -/
lemma isRangeOne_transpose {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : IsRangeOne H) : IsRangeOne Hᵀ := by
  intro x y hxy hb
  rw [block_transpose, h y x (Ne.symm hxy) fun h' => hb ?_, transpose_zero]
  unfold IsNNBond at h' ⊢
  rw [← h']
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Int.natAbs_neg, neg_sub]

/-- The row block sums beyond `r` of the transpose are the column block sums. -/
lemma absBlockRowSumBeyond_transpose (r : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    absBlockRowSumBeyond r Gᵀ = absBlockColSumBeyond r G := by
  unfold absBlockRowSumBeyond absBlockColSumBeyond
  refine congrArg _ (funext fun x => ?_)
  have hf : (Finset.univ.filter fun y : Λ => r < (supDist x.1 y.1 : ℝ)) =
      Finset.univ.filter fun y : Λ => r < (supDist y.1 x.1 : ℝ) := by
    refine Finset.filter_congr fun y _ => ?_
    rw [QD.Lib.SupDist.supDist_comm]
  rw [hf]
  refine Finset.sum_congr rfl fun y _ => ?_
  exact norm_block_transpose G x y

lemma absBlockColSumBeyond_transpose (r : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    absBlockColSumBeyond r Gᵀ = absBlockRowSumBeyond r G := by
  have h := absBlockRowSumBeyond_transpose r Gᵀ
  rw [transpose_transpose] at h
  exact h.symm

lemma blockTails_transpose {r ε : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : BlockTailsAtMost r ε G) :
    BlockTailsAtMost r ε Gᵀ := by
  rw [BlockTailsAtMost, absBlockRowSumBeyond_transpose, absBlockColSumBeyond_transpose]
  exact ⟨h.2, h.1⟩

variable {S : Matrix Λ Λ ℝ}

/-- `𝒞⁰` of the transposed input is the transposed `𝒞⁰`. -/
lemma realC_transpose (hS : (cplx S)ᵀ = cplx S) (𝒬 : Matrix Λ Λ ℂ) {s E : ℝ} {g : Λ → ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hN : IsUnit (1 + ((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ * (1 - cplx S)))) :
    realC S 𝒬 s E g (shiftedResolvent Hᵀ S s (E : ℂ) g) = (realC S 𝒬 s E g (shiftedResolvent H S s (E : ℂ) g))ᵀ := by
  rw [realC, realC, shiftedResolvent_transpose, twoRes_conj_transpose, (transfer_transpose hS _ _ hN).2,
    QD.Lib.Smooth.comparison_transpose]

/-- (G1) survives the transposition. -/
lemma regularG1_transpose (hS : (cplx S)ᵀ = cplx S) {Cpr ν₀ q₀ J E : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {g : Λ → ℂ} (h : RegularG1 S Cpr ν₀ q₀ J E H g) : RegularG1 S Cpr ν₀ q₀ J E Hᵀ g := by
  obtain ⟨hcr, hss, hdisp⟩ := h
  refine ⟨?_, ?_, fun i => ?_⟩
  · rw [shiftedResolvent_transpose]
    exact crude_transpose hcr
  · rw [shiftedResolvent_transpose, twoRes_transpose,
      ← walkKernel_transpose hS (timeOf J) (mscBoundary E) (mscBoundary E), ← transpose_sub]
    exact (congrArg (J ^ (-2 : ℝ) * ·) (norm_transpose_eq _)).trans_le hss
  · rw [shiftedResolvent_transpose, twoRes_conj_transpose, displacementError_transpose i (walkKernel_transpose hS _ _ _)]
    exact hdisp i

/-- (G2) survives the transposition. -/
lemma regularG2_transpose {Cemp J E a : ℝ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : Λ → ℂ}
    (h : RegularG2 S Cemp J E a H g) : RegularG2 S Cemp J E a Hᵀ g := by
  intro Q hQ hQb
  obtain ⟨h1, h2, h3⟩ := h Q hQ hQb
  refine ⟨h1, ?_, h3⟩
  rw [shiftedResolvent_transpose]
  have e : (fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᵀ x x)) =
      fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x x) := by
    funext x
    exact norm_block_transpose _ x x
  rw [e]
  exact h2

end QD.Lib.TransposeClauses
