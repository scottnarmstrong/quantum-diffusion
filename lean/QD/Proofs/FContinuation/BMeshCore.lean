module

public import QD.Proofs.FContinuation.BMeshReal

/-!
# Proposition 11.5, Step 4: the three estimates for the walk of a cube and the average of a grid

proof of Proposition 11.5. The data `X₂` at `s₂` and `X₁` at `s₁`, continued by `b = s₂ - s₁` to `Y₁`, and the mesh
point `s' = s₂ + δ` with `τ' = 1 - s'`. From the estimates at `τ'` of `𝒴₂ = 𝒴(δ)X₂` and `𝒴(δ + b)X₁ = 𝒴(δ)Y₁`: the equal-sign
distance (`same_core`), the opposite-sign distance (`opp_core`) and the further differences at a real parameter (`real_core`)
at `τ₂ = τ' + δ`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ENNReal ComplexOrder

namespace QD.FContinuation

open QD.Lib
open QD.Lib.ContinuationCompose

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The facts on the walk matrix used here. -/
lemma walk_facts {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) :
    (∀ x y, walkMatrix c Λ x y = walkMatrix c Λ y x) ∧ (∀ x, ∑ y, walkMatrix c Λ x y = 1) ∧
      ‖cplx (walkMatrix c Λ)‖ ≤ 1 ∧ (cplx (walkMatrix c Λ)).PosSemidef ∧ (1 - cplx (walkMatrix c Λ)).PosSemidef := by
  obtain ⟨-, -, -, h1, h2, h3, -⟩ := Walk.walkMatrix_facts (Λ := Λ) hc hdeg
  exact ⟨Walk.walkMatrix_symm, Walk.walkMatrix_row_sum, h1, h2, h3⟩

/-- The transfer inverse `(1 + τX(1 - S))⁻¹` exists and has norm at most `K`. -/
def InvBound (S : Matrix Λ Λ ℝ) (τ : ℝ) (X : Matrix Λ Λ ℂ) (K : ℝ) : Prop :=
  IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S))) ∧ ‖(1 + (τ : ℂ) • (X * (1 - cplx S)))⁻¹‖ ≤ K

variable {S : Matrix Λ Λ ℝ}

/-- **Equal signs**: `(τ₂ + η)‖X₂ - Y₁‖ ≤ (1 + 7δK) e'`. -/
lemma same_core (hS : ‖cplx S‖ ≤ 1) {τ' δ b η K e' : ℝ} {X₂ X₁ : Matrix Λ Λ ℂ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ) (hη : 0 ≤ η)
    (hδK : δ * K ≤ 1 / 2) (hlow : 1 ≤ K * (τ' + η)) (hY₂ : ‖X₂‖ ≤ K) (hY₁ : ‖continuation S b X₁‖ ≤ K)
    (hu : IsUnit (1 - (b : ℂ) • (X₁ * cplx S)))
    (h : distSame τ' η (continuation S δ X₂) (continuation S (δ + b) X₁) ≤ e') :
    distSame (τ' + δ) η X₂ (continuation S b X₁) ≤ (1 + 7 * δ * K) * e' := by
  rw [continuation_add hu] at h
  have hw := weight_move hS hη hτ' hδ hY₁ hY₂ hδK hlow
  have hK : 0 ≤ K := (norm_nonneg _).trans hY₂
  unfold distSame at h ⊢
  refine hw.trans (mul_le_mul_of_nonneg_left h (by positivity))

/-- **Opposite signs**: the distance at `τ₂` from the estimate with `C°` at `τ'`. -/
lemma opp_core {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {Δ vs : ℂ} {v₂ v₁ : Λ → ℂ} {τ' δ b K e' Cs dv : ℝ} {X₂ X₁ : Matrix Λ Λ ℂ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ)
    (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K) (he' : 0 ≤ e') (hdv : 0 ≤ dv) (hδK : δ * K ^ 13 ≤ 1 / 2)
    (hΔ : ‖Δ‖ ≤ K) (hvs : ‖vs‖ ≤ K) (hd₂ : 1 ≤ K * ‖Δ + ((τ' + δ : ℝ) : ℂ) * vs‖)
    (hd' : 1 ≤ K * ‖Δ + (τ' : ℂ) * vs‖) (hCs : ‖Δ‖ + (τ' + δ) ≤ Cs * ‖Δ + ((τ' + δ : ℝ) : ℂ) * vs‖)
    (hv₂ : ∀ x, ‖v₂ x - vs‖ ≤ K) (hv₁ : ∀ x, ‖v₁ x - vs‖ ≤ K)
    (hq : ∀ x, ‖(cellAverage 𝒢 *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv) (hw : 1 ≤ K * (τ' + ‖Δ‖))
    (hY₂ : ‖X₂‖ ≤ K) (hY₁ : ‖continuation (walkMatrix c Λ) b X₁‖ ≤ K)
    (hu : IsUnit (1 - (b : ℂ) • (X₁ * cplx (walkMatrix c Λ))))
    (hcase : 1 ≤ K * ‖Δ‖ ∨ (Δ = 0 ∧
      HasZeroSums (circDiff (walkMatrix c Λ) (cellAverage 𝒢) (τ' + δ) Δ vs v₂ X₂ v₁
        (continuation (walkMatrix c Λ) b X₁)) ∧
      HasZeroSums (circDiff (walkMatrix c Λ) (cellAverage 𝒢) τ' Δ vs v₂ (continuation (walkMatrix c Λ) δ X₂) v₁
        (continuation (walkMatrix c Λ) (δ + b) X₁)) ∧
      ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re))
    (h : distOppCirc (walkMatrix c Λ) (cellAverage 𝒢) τ' Δ vs v₂ (continuation (walkMatrix c Λ) δ X₂) v₁
      (continuation (walkMatrix c Λ) (δ + b) X₁) ≤ ENNReal.ofReal e') :
    distOpp (walkMatrix c Λ) (cellAverage 𝒢) (τ' + δ) Δ vs v₂ X₂ v₁ (continuation (walkMatrix c Λ) b X₁) ≤
      ENNReal.ofReal ((1 + 7 * δ * K) * e' + 2880 * δ * K ^ 13 + Cs ^ 2 * dv) := by
  obtain ⟨hsymm, hrow, hS, hS0, hL⟩ := walk_facts (Λ := Λ) hc hdeg
  set S := walkMatrix c Λ
  set 𝒬 := cellAverage 𝒢
  rw [continuation_add hu] at h hcase
  set Y₁ := continuation S b X₁
  have hK0 : 0 ≤ K := by linarith
  have hδK1 : δ * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by norm_num)) hδ).trans hδK
  have h𝒬 : ‖𝒬‖ ≤ 1 := QD.Lib.PairBounds.norm_cellAverage_le 𝒢
  have hW : ∀ v : Λ → ℂ, (∀ x, ‖v x - vs‖ ≤ K) → ‖Matrix.diagonal (fun x => v x - vs) * 𝒬‖ ≤ K := fun v hv =>
    (norm_mul_le_of (norm_diagonal_le hK0 hv) h𝒬).trans_eq (mul_one K)
  have hu' : ∀ v : Λ → ℂ, (∀ x, ‖v x - vs‖ ≤ K) → ∀ x, ‖(𝒬ᵀ *ᵥ fun y => v y - vs) x‖ ≤ K := fun v hv x => by
    rw [cellAverage_transpose]
    exact QD.Lib.FContinuationShared.norm_cellAverage_mulVec_apply_le 𝒢 hv x
  have m₂ := circ_datum_move hS 𝒬 hτ' hδ h1 hK hΔ hvs hd₂ hd' (hW v₂ hv₂) (hu' v₂ hv₂) hY₂ hδK1
  have m₁ := circ_datum_move hS 𝒬 hτ' hδ h1 hK hΔ hvs hd₂ hd' (hW v₁ hv₁) (hu' v₁ hv₁) hY₁ hδK1
  have hE : ‖circDiff S 𝒬 (τ' + δ) Δ vs v₂ X₂ v₁ Y₁ -
      circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ X₂) v₁ (continuation S δ Y₁)‖ ≤ 2 * (720 * δ * K ^ 12) := by
    have e : circDiff S 𝒬 (τ' + δ) Δ vs v₂ X₂ v₁ Y₁ -
        circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ X₂) v₁ (continuation S δ Y₁) =
        (centredCirc S (τ' + δ) Δ vs X₂ (transformT 𝒬 (τ' + δ) Δ vs v₂) -
          centredCirc S τ' Δ vs (continuation S δ X₂) (transformT 𝒬 τ' Δ vs v₂)) -
        (centredCirc S (τ' + δ) Δ vs Y₁ (transformT 𝒬 (τ' + δ) Δ vs v₁) -
          centredCirc S τ' Δ vs (continuation S δ Y₁) (transformT 𝒬 τ' Δ vs v₁)) := by
      simp only [circDiff]
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hq' : ∀ x, ‖(𝒬ᵀ *ᵥ fun y => v₂ y - v₁ y) x‖ ≤ dv := by
    rw [cellAverage_transpose]
    exact hq
  have hcase' : 1 ≤ K * ‖Δ‖ ∨ (‖Δ‖ = 0 ∧
      HasZeroSums (circDiff S 𝒬 (τ' + δ) Δ vs v₂ X₂ v₁ Y₁ -
        circDiff S 𝒬 τ' Δ vs v₂ (continuation S δ X₂) v₁ (continuation S δ Y₁)) ∧
      ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re) := by
    rcases hcase with h0 | ⟨h0, hz₂, hz', hgap⟩
    · exact Or.inl h0
    · exact Or.inr ⟨by rw [h0, norm_zero], hasZeroSums_sub hz₂ hz', hgap⟩
  have hmain := distOpp_move hsymm hrow hL hS0 hS 𝒬 hτ' hδ h1 hK he' hdv hY₁ hY₂ hδK1 hw hcase' hE hCs hq' h
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  nlinarith

/-- **At a real parameter**: the further differences at `τ₂` from those at `τ'`. -/
lemma real_core {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {vs : ℂ} {v₂ v₁ : Λ → ℂ} {τ' δ b K e' : ℝ} {X₂ X₁ : Matrix Λ Λ ℂ} (hτ' : 0 ≤ τ') (hδ : 0 ≤ δ)
    (h1 : τ' + δ ≤ 1) (hK : 1 ≤ K) (he' : 0 ≤ e') (hδK : δ * K ^ 13 ≤ 1 / 2) (hvs : ‖vs‖ ≤ K)
    (hd₂ : 1 ≤ K * ‖0 + ((τ' + δ : ℝ) : ℂ) * vs‖) (hd' : 1 ≤ K * ‖0 + (τ' : ℂ) * vs‖)
    (hv₂ : ∀ x, ‖v₂ x - vs‖ ≤ K) (hv₁ : ∀ x, ‖v₁ x - vs‖ ≤ K) (hKτ : 1 ≤ K * τ')
    (hgap : ∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ K * (star f ⬝ᵥ ((1 - cplx (walkMatrix c Λ)) *ᵥ f)).re)
    (hY₂ : ‖X₂‖ ≤ K) (hY₁ : ‖continuation (walkMatrix c Λ) b X₁‖ ≤ K)
    (hu : IsUnit (1 - (b : ℂ) • (X₁ * cplx (walkMatrix c Λ))))
    (hz₂ : HasZeroSums (comparisonC (transformT (cellAverage 𝒢) (τ' + δ) 0 vs v₂) (transfer (walkMatrix c Λ) (τ' + δ) X₂) -
      comparisonC (transformT (cellAverage 𝒢) (τ' + δ) 0 vs v₁)
        (transfer (walkMatrix c Λ) (τ' + δ) (continuation (walkMatrix c Λ) b X₁))))
    (hz' : HasZeroSums (comparisonC (transformT (cellAverage 𝒢) τ' 0 vs v₂)
        (transfer (walkMatrix c Λ) τ' (continuation (walkMatrix c Λ) δ X₂)) -
      comparisonC (transformT (cellAverage 𝒢) τ' 0 vs v₁)
        (transfer (walkMatrix c Λ) τ' (continuation (walkMatrix c Λ) (δ + b) X₁))))
    (hi₂ : InvBound (walkMatrix c Λ) (τ' + δ) X₂ K)
    (hi₁ : InvBound (walkMatrix c Λ) (τ' + δ) (continuation (walkMatrix c Λ) b X₁) K)
    (hi₂' : InvBound (walkMatrix c Λ) τ' (continuation (walkMatrix c Λ) δ X₂) K)
    (hi₁' : InvBound (walkMatrix c Λ) τ' (continuation (walkMatrix c Λ) (δ + b) X₁) K)
    (h : M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) τ' vs v₂ (continuation (walkMatrix c Λ) δ X₂) v₁
      (continuation (walkMatrix c Λ) (δ + b) X₁) ≤ ENNReal.ofReal e') :
    M7.realDataDiff (walkMatrix c Λ) (cellAverage 𝒢) (τ' + δ) vs v₂ X₂ v₁ (continuation (walkMatrix c Λ) b X₁) ≤
      ENNReal.ofReal ((1 + δ * K) * e' + 162 * δ * K ^ 13) := by
  obtain ⟨hsymm, hrow, hS, hS0, hL⟩ := walk_facts (Λ := Λ) hc hdeg
  set S := walkMatrix c Λ
  set 𝒬 := cellAverage 𝒢
  rw [continuation_add hu] at h hz' hi₁'
  set Y₁ := continuation S b X₁
  have hK0 : 0 ≤ K := by linarith
  have hδK1 : δ * K ≤ 1 / 2 := (mul_le_mul_of_nonneg_left (le_self_pow₀ hK (by norm_num)) hδ).trans hδK
  have hτpos : 0 < τ' := by
    by_contra hn
    have : τ' = 0 := le_antisymm (not_lt.1 hn) hτ'
    rw [this, mul_zero] at hKτ
    linarith
  have h𝒬 : ‖𝒬‖ ≤ 1 := QD.Lib.PairBounds.norm_cellAverage_le 𝒢
  have hc' := (scalar_bounds hτ' hδ h1 hK (by rw [norm_zero]; linarith) hvs hd₂ hd').2.1
  have hT : ∀ v : Λ → ℂ, (∀ x, ‖v x - vs‖ ≤ K) → ‖transformT 𝒬 τ' 0 vs v‖ ≤ 2 * K ^ 2 := fun v hv => by
    rw [transformT_eq]
    refine (norm_one_add_le (a := K * K) ?_).trans (by nlinarith)
    rw [norm_smul]
    refine mul_le_mul hc' ((norm_mul_le_of (norm_diagonal_le hK0 hv) h𝒬).trans_eq (mul_one K)) (norm_nonneg _) hK0
  have hF₂ := transfer_datum_move hS hτ' hδ h1 hK hY₂ hδK1 hi₂.1 hi₂'.1 hi₂.2 hi₂'.2
  have hF₁ := transfer_datum_move hS hτ' hδ h1 hK hY₁ hδK1 hi₁.1 hi₁'.1 hi₁.2 hi₁'.2
  have hmain := realDataDiff_move hsymm hrow hL hS0 𝒬 hτpos hδ h1 hK he' hKτ hgap hz₂ hz' (hT v₂ hv₂) (hT v₁ hv₁)
    hF₂ hF₁ h
  refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
  have h5 : δ * K ^ 5 ≤ δ * K ^ 13 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by norm_num)) hδ
  have e : 2 * K * (2 * (2 * K ^ 2 * (9 * δ * K ^ 5) * (2 * K ^ 2))) + 2 * (9 * δ * K ^ 5) =
      144 * (δ * K ^ 10) + 18 * (δ * K ^ 5) := by ring
  have h10 : δ * K ^ 10 ≤ δ * K ^ 13 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hK (by norm_num)) hδ
  linarith

end QD.FContinuation
