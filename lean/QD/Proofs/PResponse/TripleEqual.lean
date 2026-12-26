module

public import QD.Proofs.PResponse.EqualPair
public import QD.Proofs.PResponse.PairLines
public import QD.Lib.OppositeSigns

/-!
# Proposition 17.1: one pair of equal signs of a datum, for `𝒴` and `X_1` (Steps 3-4)

proof of Proposition 17.1. `equal_triple`: at the datum `U ∋ z₁, z₂` (upper, common `Im = η`), from the (G5)
same-sign error `≤ b₅`, a kernel bound `‖K‖ ≤ k` with `τk + b₅ ≤ ½` and the time-one clauses `contBody` (`b`):
`1 - τXS` and `1 - τXᴴS` are invertible, `‖𝒴‖, ‖𝒴(Xᴴ)‖ ≤ τ⁻¹`, and `‖X_1(z₁, z₂)‖, ‖X_1(z̄₁, z̄₂)‖ ≤ τ⁻¹ + b/η`
(two lower parameters by adjunction).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset Site} {M : ℕ}

/-- `τ‖𝒴‖ ≤ 1` as `‖𝒴‖ ≤ τ⁻¹`. -/
lemma matOpNorm_le_inv {τ : ℝ} (hτ : 0 < τ) {Y : Matrix Λ Λ ℂ} (h : τ * ‖Y‖ ≤ 1) : matOpNorm Y ≤ τ⁻¹ := by
  change ‖Y‖ ≤ τ⁻¹
  calc ‖Y‖ = τ⁻¹ * (τ * ‖Y‖) := by field_simp
    _ ≤ τ⁻¹ * 1 := mul_le_mul_of_nonneg_left h (inv_nonneg.2 hτ.le)
    _ = τ⁻¹ := mul_one _

/-- The continuation at an equal pair: invertible, `‖𝒴‖ ≤ τ⁻¹` (proof of Proposition 17.1). -/
lemma equal_cont {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {τ η b k : ℝ} (hτ : 0 < τ) (hη : 0 ≤ η)
    {X K : Matrix Λ Λ ℂ} (hG5 : sameSignError τ η X K ≤ b) (hK : ‖K‖ ≤ k) (hsmall : τ * k + b ≤ 1 / 2) :
    IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧ matOpNorm (continuation S τ X) ≤ τ⁻¹ := by
  have hb : (τ + η) * ‖X - K‖ ≤ b := by
    unfold sameSignError at hG5
    rwa [QD.Lib.ContinuationReverse.heightLength_rpow_neg_two (by linarith)] at hG5
  have hX : τ * ‖X‖ ≤ 1 / 2 := by
    have h1 := tau_norm_le hτ.le hη X K
    have h2 := mul_le_mul_of_nonneg_left hK hτ.le
    linarith
  obtain ⟨hU, hY⟩ := norm_continuation_le_of hS hτ hX
  exact ⟨hU, matOpNorm_le_inv hτ hY⟩

/-- **One pair of equal signs of a datum** (proof of Proposition 17.1). -/
theorem equal_triple {S : Matrix Λ Λ ℝ} (hS : ‖cplx S‖ ≤ 1) {sJ τ η b₅ k b : ℝ} (hτ : 0 < τ) (hτs : 1 - sJ = τ)
    {U : List ℂ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH₁ : H₁.IsHermitian) {ga : ℂ → Λ → ℂ}
    (hc : QD.Lib.ContMeasurable.contBody S sJ U b H₀ H₁ ga) {z₁ z₂ : ℂ} (h₁ : z₁ ∈ U) (h₂ : z₂ ∈ U)
    (hη : z₁.im = η) (hη0 : 0 < η) {K : Matrix Λ Λ ℂ}
    (hG5 : sameSignError τ η (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ z₂ (ga z₂))) K ≤ b₅)
    (hK : ‖K‖ ≤ k) (hsmall : τ * k + b₅ ≤ 1 / 2) :
    let X := twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ z₂ (ga z₂))
    IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧ matOpNorm (continuation S τ X) ≤ τ⁻¹ ∧
      IsUnit (1 - (τ : ℂ) • (Xᴴ * cplx S)) ∧ matOpNorm (continuation S τ Xᴴ) ≤ τ⁻¹ ∧
      matOpNorm (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂)) ≤ τ⁻¹ + b / η ∧
      matOpNorm (twoRes (matResolvent H₁ (conj z₁)) (matResolvent H₁ (conj z₂))) ≤ τ⁻¹ + b / η := by
  intro X
  obtain ⟨hU, hY⟩ := equal_cont hS hτ hη0.le hG5 hK hsmall
  have hG5' : sameSignError τ η Xᴴ Kᴴ ≤ b₅ := by rwa [sameSignError_conjTranspose]
  have hK' : ‖Kᴴ‖ ≤ k := by rwa [norm_conjTranspose_eq]
  obtain ⟨hU', hY'⟩ := equal_cont hS hτ hη0.le hG5' hK' hsmall
  have hx1 : matOpNorm (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂)) ≤ τ⁻¹ + b / η := by
    have := equal_x1_norm_le hc h₁ h₂ (hη ▸ hη0)
    rw [hη, hτs] at this
    linarith
  refine ⟨hU, hY, hU', hY', hx1, ?_⟩
  rw [matResolvent_conj hH₁, matResolvent_conj hH₁, QD.Lib.OppositeSigns.twoRes_conjTranspose_conjTranspose]
  change ‖(twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂))ᴴ‖ ≤ τ⁻¹ + b / η
  rw [Matrix.l2_opNorm_conjTranspose]
  exact hx1

end QD.PResponse
