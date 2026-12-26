module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M9.Event
public import QD.Lib.TransposeResolvent
public import QD.Lib.MatrixBasics
public import QD.Lib.SupDist
public import QD.Lib.SmoothCompare
public import QD.Lib.TransposeBasics

/-!
# The regular input is regular after entrywise conjugation

proof of Lemma 14.16: "take the event that the input satisfies (G1)–(G3) at `E` … and intersect it with its
conjugate". For a Hermitian input `H̄ = Hᵀ`, the shifted resolvent is transposed, `X⁺⁺` is unchanged, `X⁺` and `𝒞⁰` are
transposed and `𝒰⁰` is symmetric, so (G1)–(G4) hold for `H̄` with the same trace field. No law of the conjugate family is used.
-/

@[expose] public section

open Matrix
open scoped Matrix ComplexConjugate ENNReal Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Corrected

open QD.Lib.TransposeResolvent QD.Lib.TransposeBasics

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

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

lemma crude_transpose {Cpr q J R : ℝ} {H G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : CrudeBoundsCore Cpr q J R H G) :
    CrudeBoundsCore Cpr q J R Hᵀ Gᵀ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun x => ?_, fun x y => ?_⟩
  · change ‖Hᵀ‖ ≤ R
    rw [norm_transpose_eq]
    exact h1
  · rw [block_transpose, matImPart_transpose]
    obtain ⟨h4, h5⟩ := h2 x
    have e1 : (matImPart (block G x x))ᵀ - ((R⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1)ᵀ := by
      rw [transpose_sub, transpose_smul, transpose_one]
    have e2 : ((R : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) - (matImPart (block G x x))ᵀ =
        (((R : ℝ) : ℂ) • 1 - matImPart (block G x x))ᵀ := by
      rw [transpose_sub, transpose_smul, transpose_one]
    rw [e1, e2]
    exact ⟨h4.transpose, h5.transpose⟩
  · change ‖block Gᵀ x y‖ ≤ _
    rw [block_transpose, norm_transpose_eq, profile, QD.Lib.SupDist.supDist_comm]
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

variable {S : Matrix Λ Λ ℝ}

/-- `𝒞⁰` of the transposed input is the transposed `𝒞⁰`. -/
lemma realC_transpose (hS : (cplx S)ᵀ = cplx S) (𝒬 : Matrix Λ Λ ℂ) {s E : ℝ} {g : Λ → ℂ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hN : IsUnit (1 + ((1 - s : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H S s (E : ℂ) g) (shiftedResolvent H S s (E : ℂ) g)ᴴ * (1 - cplx S)))) :
    realC S 𝒬 s E g (shiftedResolvent Hᵀ S s (E : ℂ) g) = (realC S 𝒬 s E g (shiftedResolvent H S s (E : ℂ) g))ᵀ := by
  rw [realC, realC, shiftedResolvent_transpose, twoRes_conj_transpose, (transfer_transpose hS _ _ hN).2,
    QD.Lib.Smooth.comparison_transpose]

/-- **The regular input stays regular after transposition.** -/
lemma regular_transpose (hS : (cplx S)ᵀ = cplx S) {Cpr ν₀ Cemp q₀ γ₃ CG J E a e : ℝ} {𝒢 : Finpartition Λ}
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : Regular S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H) :
    Regular S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e Hᵀ := by
  obtain ⟨hHerm, hRO, g, hbr, ⟨hcr, hss, hdisp⟩, hG2, hN, hrel, hG4⟩ := h
  have hτ : (1 - timeOf J : ℝ) = tauOf J := sub_sub_cancel 1 _
  have hN' : IsUnit (1 + ((1 - timeOf J : ℝ) : ℂ) • (twoRes (shiftedResolvent H S (timeOf J) (E : ℂ) g)
      (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx S))) := by rwa [hτ]
  have hC := realC_transpose hS (cellAverage 𝒢) hN'
  have hU := formU_transpose hS (1 - timeOf J) (realT (cellAverage 𝒢) (timeOf J) E g)
  rw [← realU] at hU
  refine ⟨hHerm.transpose, fun x y hxy hb => ?_, g, isPositiveBranch_transpose hbr, ⟨?_, ?_, fun i => ?_⟩,
    fun Q hQ hQb => ?_, ?_, ?_, ?_⟩
  · rw [block_transpose, hRO y x (Ne.symm hxy) fun h' => hb ?_, transpose_zero]
    unfold IsNNBond at h' ⊢
    rw [← h']
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.natAbs_neg, neg_sub]
  · rw [shiftedResolvent_transpose]
    exact crude_transpose hcr
  · rw [shiftedResolvent_transpose, twoRes_transpose,
      ← walkKernel_transpose hS (timeOf J) (mscBoundary E) (mscBoundary E), ← transpose_sub]
    exact (congrArg (J ^ (-2 : ℝ) * ·) (norm_transpose_eq _)).trans_le hss
  · rw [shiftedResolvent_transpose, twoRes_conj_transpose, displacementError_transpose i (walkKernel_transpose hS _ _ _)]
    exact hdisp i
  · obtain ⟨h1, h2, h3⟩ := hG2 Q hQ hQb
    refine ⟨h1, ?_, h3⟩
    rw [shiftedResolvent_transpose]
    have e : (fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g)ᵀ x x)) =
        fun x => matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g) x x) := by
      funext x
      change ‖block _ x x‖ = ‖block _ x x‖
      rw [block_transpose, norm_transpose_eq]
    rw [e]
    exact h2
  · rw [shiftedResolvent_transpose, twoRes_conj_transpose]
    exact (transfer_transpose hS _ _ (by rwa [← hτ])).1
  · have e2 : (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H S (timeOf J) (E : ℂ) g))ᵀ -
        realU S (cellAverage 𝒢) (timeOf J) E g = (realC S (cellAverage 𝒢) (timeOf J) E g
          (shiftedResolvent H S (timeOf J) (E : ℂ) g) - realU S (cellAverage 𝒢) (timeOf J) E g)ᵀ := by
      rw [transpose_sub, hU]
    rw [hC, e2, relNorm_transpose hU]
    exact hrel
  · rw [hC, transpose_transpose, ← QD.Lib.MatrixBasics.relNorm_neg, neg_sub]
    exact hG4

end QD.M9Corrected
