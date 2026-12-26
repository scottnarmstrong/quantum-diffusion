module

public import QD.Proofs.Continuation.OppSpec
public import QD.Proofs.Continuation.OppBounds

/-!
# Two data near the reference, opposite signs (proof of Proposition 5.9)

The differences of the transforms of two data are bounded by `C‖diag([v])𝒬‖`, and those of the changes of transforms by the
same times `c⁻⁴(|Δ|/(|Δ| + τ'))^{1/2}`. With the bounds on `𝒲⁻¹` this bounds `[𝒴]` and `[C_{τ'}]`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator

namespace QD.Continuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Differences of the transforms of two data. -/
lemma opp_trans_diff {S : Matrix n n ℝ} (hSn : ‖cplx S‖ ≤ 1) {κ κ' : ℂ} {D D₂ : Matrix n n ℂ} {q q4 θ d1 R : ℝ}
    (hκ : ‖κ‖ ≤ q) (hκs : ‖κ' - κ‖ ≤ q4 * √θ) (hDD : ‖D - D₂‖ ≤ d1) (hD₂ : ‖D₂‖ ≤ R) (hqR : q * R ≤ 1 / 2)
    (hTu : IsUnit (1 + κ • D)) (hTu₂ : IsUnit (1 + κ • D₂)) (hTi : ‖(1 + κ • D)⁻¹‖ ≤ 2)
    (hTi₂ : ‖(1 + κ • D₂)⁻¹‖ ≤ 2) (hTn₂ : ‖1 + κ • D₂‖ ≤ 2)
    (hPu : IsUnit (transformS S (1 + κ • D))) (hPu₂ : IsUnit (transformS S (1 + κ • D₂)))
    (hPi : ‖(transformS S (1 + κ • D))⁻¹‖ ≤ 2) (hPi₂ : ‖(transformS S (1 + κ • D₂))⁻¹‖ ≤ 2)
    (hPn : ‖transformS S (1 + κ • D)‖ ≤ 2) :
    ‖(1 + κ • D) - (1 + κ • D₂)‖ ≤ q * d1 ∧
      ‖transformS S (1 + κ • D) - transformS S (1 + κ • D₂)‖ ≤ q * d1 ∧
      ‖(transformS S (1 + κ • D))ᵀ * (1 + κ • D) - (transformS S (1 + κ • D₂))ᵀ * (1 + κ • D₂)‖ ≤ 4 * (q * d1) ∧
      ‖(1 + κ • D)⁻¹ * (1 + κ' • D) - (1 + κ • D₂)⁻¹ * (1 + κ' • D₂)‖ ≤ 4 * q4 * d1 * √θ ∧
      ‖(transformS S (1 + κ • D))⁻¹ * transformS S (1 + κ' • D) -
        (transformS S (1 + κ • D₂))⁻¹ * transformS S (1 + κ' • D₂)‖ ≤ 4 * q4 * d1 * √θ := by
  have hd1 : 0 ≤ d1 := (norm_nonneg _).trans hDD
  have hq0 : 0 ≤ q := (norm_nonneg _).trans hκ
  have hq40 : 0 ≤ q4 * √θ := (norm_nonneg _).trans hκs
  have hTT : ‖(1 + κ • D) - (1 + κ • D₂)‖ ≤ q * d1 := by
    rw [add_sub_add_left_eq_sub, ← smul_sub, norm_smul]
    exact mul_le_mul hκ hDD (norm_nonneg _) hq0
  have hSmul : ∀ Z : Matrix n n ℂ, ‖cplx S * Z‖ ≤ ‖Z‖ := fun Z =>
    (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right hSn (norm_nonneg _)).trans_eq (one_mul _))
  have hPP : ‖transformS S (1 + κ • D) - transformS S (1 + κ • D₂)‖ ≤ q * d1 := by
    rw [transformS, transformS, add_sub_add_left_eq_sub, ← Matrix.mul_sub, sub_sub_sub_cancel_right]
    exact (hSmul _).trans hTT
  refine ⟨hTT, hPP, ?_, ?_, ?_⟩
  · set T := 1 + κ • D
    set T₂ := 1 + κ • D₂
    set P := transformS S T
    set P₂ := transformS S T₂
    have e1 : Pᵀ * T - P₂ᵀ * T₂ = Pᵀ * (T - T₂) + (P - P₂)ᵀ * T₂ := by
      rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]; abel
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    have h1 : ‖Pᵀ * (T - T₂)‖ ≤ 2 * (q * d1) := (norm_mul_le _ _).trans
      (mul_le_mul (by rw [norm_transpose]; exact hPn) hTT (norm_nonneg _) zero_le_two)
    have h2 : ‖(P - P₂)ᵀ * T₂‖ ≤ q * d1 * 2 := (norm_mul_le _ _).trans
      (mul_le_mul (by rw [norm_transpose]; exact hPP) hTn₂ (norm_nonneg _) (mul_nonneg hq0 hd1))
    linarith
  · have hTe : ∀ Z : Matrix n n ℂ, 1 + κ' • Z = (1 + κ • Z) + (κ' - κ) • Z := fun Z => by
      rw [sub_smul]; abel
    rw [hTe D, hTe D₂]
    refine (change_diff_le hTu hTu₂ hTi hTi₂ _ hDD hTT hD₂ hqR).trans ?_
    have := mul_le_mul_of_nonneg_right hκs (by positivity : (0 : ℝ) ≤ 4 * d1)
    linarith
  · have hPe : ∀ Z : Matrix n n ℂ, transformS S (1 + κ' • Z) = transformS S (1 + κ • Z) + (κ' - κ) • (cplx S * Z) :=
      fun Z => by
        simp only [transformS, add_sub_cancel_left, Matrix.mul_smul, sub_smul]
        abel
    rw [hPe D, hPe D₂]
    have hSD : ‖cplx S * D - cplx S * D₂‖ ≤ d1 := by rw [← Matrix.mul_sub]; exact (hSmul _).trans hDD
    refine (change_diff_le hPu hPu₂ hPi hPi₂ _ hSD hPP ((hSmul _).trans hD₂) hqR).trans ?_
    have := mul_le_mul_of_nonneg_right hκs (by positivity : (0 : ℝ) ≤ 4 * d1)
    linarith

/-- The bounds on `[𝒴]` and `[C_{τ'}]` for two data. -/
lemma opp_pair_mats {U : Matrix n n ℂ} (hU1 : star U * U = 1) (hU2 : U * star U = 1) {e e' : n → ℝ}
    (he0 : ∀ k, 0 ≤ e k) {ι r θ Cs q q4 d1 d3 K g lg : ℝ} (hι0 : 0 ≤ ι) (hι1 : ι ≤ 1) (hCs : 0 ≤ Cs) (hr0 : 0 ≤ r)
    (hυ : ∀ k, 0 < ι + (1 - ι) * e k) (hυr : ∀ k, (ι + (1 - ι) * e k)⁻¹ ≤ r) (hθ0 : 0 ≤ θ)
    (he'θ : ∀ k, θ ≤ e' k) (he'1 : ∀ k, e' k ≤ 1) (hq0 : 0 ≤ q) (hq40 : 0 ≤ q4) (hd1 : 0 ≤ d1) (hd3 : 0 ≤ d3)
    (hK0 : 0 ≤ K) (hg : 0 ≤ g) (hlg : 0 ≤ lg)
    {T T₂ P P₂ A A₂ B B₂ Φ Φ₂ Ψ Ψ₂ X X₂ : Matrix n n ℂ}
    (hWu : IsUnit (interpW ι Φ Ψ)) (hWu₂ : IsUnit (interpW ι Φ₂ Ψ₂))
    (hV : relNorm (fc U fun k => (((ι + (1 - ι) * e k)⁻¹ : ℝ) : ℂ)) (interpW ι Φ Ψ)⁻¹ ≤ ENNReal.ofReal Cs)
    (hV₂ : relNorm (fc U fun k => (((ι + (1 - ι) * e k)⁻¹ : ℝ) : ℂ)) (interpW ι Φ₂ Ψ₂)⁻¹ ≤ ENNReal.ofReal Cs)
    (hΨΨ : ‖Ψ - Ψ₂‖ ≤ 4 * (q * d1)) (hΦΦ : relNorm (fc U fun k => (e k : ℂ)) (Φ - Φ₂) ≤ ENNReal.ofReal d3)
    (hT₂ : ‖T₂‖ ≤ 2) (hP : ‖P‖ ≤ 2) (hP₂ : ‖P₂‖ ≤ 2) (hTT : ‖T - T₂‖ ≤ q * d1) (hPP : ‖P - P₂‖ ≤ q * d1)
    (hA : ‖A - 1‖ ≤ K * √θ) (hB : ‖B - 1‖ ≤ K * √θ) (hB₂ : ‖B₂ - 1‖ ≤ K * √θ)
    (hAA : ‖A - A₂‖ ≤ 4 * q4 * d1 * √θ) (hBB : ‖B - B₂‖ ≤ 4 * q4 * d1 * √θ)
    (hGG : relNorm (fc U fun k => (e' k : ℂ))
      (Φ * (interpW ι Φ Ψ)⁻¹ * Ψ - Φ₂ * (interpW ι Φ₂ Ψ₂)⁻¹ * Ψ₂) ≤ ENNReal.ofReal g)
    (hG₂ : relNorm (fc U fun k => (e' k : ℂ)) (Φ₂ * (interpW ι Φ₂ Ψ₂)⁻¹ * Ψ₂) ≤ ENNReal.ofReal lg) :
    ‖T * (interpW ι Φ Ψ)⁻¹ * Pᵀ * X - T₂ * (interpW ι Φ₂ Ψ₂)⁻¹ * P₂ᵀ * X₂‖ ≤
        q * d1 * (Cs * r) * 2 * ‖X‖ + 2 * (Cs ^ 2 * r * (4 * (q * d1) + d3)) * 2 * ‖X‖ +
          2 * (Cs * r) * (q * d1) * ‖X‖ + 2 * (Cs * r) * 2 * ‖X - X₂‖ ∧
      relNorm (fc U fun k => (e' k : ℂ))
          (Bᵀ * (Φ * (interpW ι Φ Ψ)⁻¹ * Ψ) * A - B₂ᵀ * (Φ₂ * (interpW ι Φ₂ Ψ₂)⁻¹ * Ψ₂) * A₂) ≤
        ENNReal.ofReal ((1 + K) * (1 + K) * g + 4 * q4 * d1 * (1 + K) * lg + (1 + K) * (4 * q4 * d1) * lg) := by
  obtain ⟨hWn, hWd⟩ := winv_bounds hU1 hU2 he0 hι0 hι1 hCs hr0 hυ hυr hWu hWu₂ hV hV₂
  obtain ⟨hWn₂, -⟩ := winv_bounds hU1 hU2 he0 hι0 hι1 hCs hr0 hυ hυr hWu₂ hWu hV₂ hV
  have hWW : ‖(interpW ι Φ Ψ)⁻¹ - (interpW ι Φ₂ Ψ₂)⁻¹‖ ≤ Cs ^ 2 * r * (4 * (q * d1) + d3) := by
    refine hWd (Ψ₂ - Ψ) (Φ₂ - Φ) _ _ (by positivity) hd3 (by rw [norm_sub_rev]; exact hΨΨ) ?_ ?_
    · rw [relNorm_sub_comm]; exact hΦΦ
    · simp only [interpW]; module
  refine ⟨ydiff_bound hT₂ hP hP₂ hWn hWn₂ hWW hTT hPP, ?_⟩
  have hqA := qf_one_add_le hU2 hθ0 he'θ he'1 hK0 hA
  have hqB := qf_one_add_le hU2 hθ0 he'θ he'1 hK0
    (by rw [conjTranspose_transpose_sub_one, norm_transpose_conj]; exact hB)
  have hqB₂ := qf_one_add_le hU2 hθ0 he'θ he'1 hK0
    (by rw [conjTranspose_transpose_sub_one, norm_transpose_conj]; exact hB₂)
  have hqAA := qf_mulVec_le hU2 hθ0 he'θ he'1 (by positivity) hAA
  have hBB' : ‖(B - B₂)ᵀᴴ‖ ≤ 4 * q4 * d1 * √θ := by rw [norm_transpose_conj]; exact hBB
  have hqBB := qf_mulVec_le (K := 4 * q4 * d1) hU2 hθ0 he'θ he'1 (by positivity) hBB'
  have hka : 0 ≤ 1 + K := by linarith
  exact relNorm_change_le hg hlg hka hka (by positivity) (by positivity) hGG hG₂ hqA hqB hqB₂ hqAA hqBB

end QD.Continuation
