module

public import QD.Lib.M9FullCore.AgrT

/-!
# Lemma 14.20: local agreement of the comparison matrices at the common parameter (Step 3)

proof of Lemma 14.20: with the band data `CubeBand` of a cube and of a subcube at `z₀` and agreeing transforms
`T` (range `r_T`, norm at most `2`), the comparison matrices `Tᵗ𝓕T` of the two cubes agree near a site
(`agr_comparisonC_transfer`): the banded transfers agree (`agr_band`), so do `Tᵗ𝓕_L T` (`agr_comparisonC`), and each
`Tᵗ𝓕T` is within `4 bandErr` of `Tᵗ𝓕_L T`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma norm_transferL_le {n : Type*} [Fintype n] [DecidableEq n] (Sc : Matrix n n ℂ) (τ : ℝ) (β : ℂ) (m : ℕ)
    (Xb : Matrix n n ℂ) {p tX : ℝ} (hp : ‖QD.polyInverse β m (matY Sc τ Xb)‖ ≤ p) (htX : ‖(τ : ℂ) • Xb‖ ≤ tX) :
    ‖transferL Sc τ β m Xb‖ ≤ 1 + p * tX := by
  rw [transferL_eq]
  refine (norm_sub_le _ _).trans (add_le_add norm_one_le ((norm_mul_le _ _).trans ?_))
  exact mul_le_mul hp htX (norm_nonneg _) ((norm_nonneg _).trans hp)

lemma norm_comparisonC_sub_le {n : Type*} [Fintype n] [DecidableEq n] {T F F' : Matrix n n ℂ} {d : ℝ}
    (hT : ‖T‖ ≤ 2) (hF : ‖F - F'‖ ≤ d) : ‖comparisonC T F - comparisonC T F'‖ ≤ 4 * d := by
  have e : comparisonC T F - comparisonC T F' = Tᵀ * (F - F') * T := by
    rw [comparisonC, comparisonC, Matrix.mul_sub, Matrix.sub_mul]
  rw [e]
  have hTt := (QD.Lib.MatrixBasics.norm_transpose_le_self T).trans hT
  have hd : 0 ≤ d := (norm_nonneg _).trans hF
  refine (norm_mul_le _ _).trans ?_
  have h1 : ‖Tᵀ * (F - F')‖ ≤ 2 * d := (norm_mul_le _ _).trans (mul_le_mul hTt hF (norm_nonneg _) (by norm_num))
  nlinarith [norm_nonneg (Tᵀ * (F - F')), norm_nonneg T]

/-- The norm bound of the banded transfer of a cube with band data. -/
noncomputable def fLBound (C c' t a b : ℝ) (m : ℕ) : ℝ :=
  1 + (b + C * (2 * t + Real.exp (-(c' * m)))) * (a + t)

/-- **Agreement of the comparison matrices** of a cube and of a subcube at the common parameter about a site. -/
theorem agr_comparisonC_transfer (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ) (c : Cond) (τ : ℝ) (β : ℂ) (m : ℕ)
    {r a b C c' tl Gb η ρ rT ηT : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hC : 0 ≤ C) (htl : 0 ≤ tl) (hη : 0 ≤ η)
    (hS : ∀ Λ' : Finset (Fin 3 → ℤ), ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2)
    {G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    (hB₁ : CubeBand c Λ τ β m r a b C c' tl Gb G₁) (hB₂ : CubeBand c Λ₂ τ β m r a b C c' tl Gb G₂) (x : Fin 3 → ℤ)
    (hin : ∀ w ∈ Λ, (supDist w x : ℝ) ≤ (ρ + rT) + (2 * m + 1) * (r + 1) + r + 1 → w ∈ Λ₂)
    (hrow : ∀ w : Λ, w.1 ∈ ball x ((ρ + rT) + (2 * m + 1) * (r + 1)) →
      ‖siteProj M w * (G₁ - extendByZero G₂)‖ ≤ η)
    {T : Matrix Λ Λ ℂ} {T₂ : Matrix Λ₂ Λ₂ ℂ} (hTr : Rng id rT T) (hT₂r : Rng id rT T₂) (hTn : ‖T‖ ≤ 2)
    (hT₂n : ‖T₂‖ ≤ 2) (hT : Agr h x (ρ + (rT + ((2 * m + 1) * (r + 1) + r))) ηT T T₂) :
    Agr h x ρ ((ηT * fLBound C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m +
        2 * agrErr β m C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b ‖(τ : ℂ)‖ (Λ.card * (η * (2 * Gb + η)))) * 2 +
        2 * fLBound C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m * ηT +
        4 * bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m + 4 * bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m)
      (comparisonC T (transfer (walkMatrix c Λ) τ (twoRes G₁ G₁ᴴ)))
      (comparisonC T₂ (transfer (walkMatrix c Λ₂) τ (twoRes G₂ G₂ᴴ))) := by
  have hF := agr_band hM h c τ β m hr ha hC htl hη hS hB₁ hB₂ x hin hrow
  have hFn₁ := norm_transferL_le (cplx (walkMatrix c Λ)) τ β m _ (hB₁.poly_le hM hC htl (hS Λ)) (hB₁.tX hM htl)
  have hFn₂ := norm_transferL_le (cplx (walkMatrix c Λ₂)) τ β m _ (hB₂.poly_le hM hC htl (hS Λ₂))
    (hB₂.tX hM htl)
  have hF₂r := rng_transferL hr (rng_cplx_walk c Λ₂) (rng_trunc r (twoRes G₂ G₂ᴴ)) τ β m
  have hR : (0 : ℝ) ≤ (2 * m + 1) * (r + 1) + r := by positivity
  have hA := agr_comparisonC hR hTr hT₂r hF₂r hTn hT₂n hFn₁ hFn₂ hT hF
  refine hA.of_near (norm_comparisonC_sub_le hTn (hB₁.band hM hC htl (hS Λ)))
    (norm_comparisonC_sub_le hT₂n (hB₂.band hM hC htl (hS Λ₂)))

lemma norm_traceGap_conj_sub_le (u w : ℂ) :
    ‖(u - (starRingEnd ℂ) u) / (2 * Complex.I) - (w - (starRingEnd ℂ) w) / (2 * Complex.I)‖ ≤ ‖u - w‖ := by
  have e : (u - (starRingEnd ℂ) u) / (2 * Complex.I) - (w - (starRingEnd ℂ) w) / (2 * Complex.I) =
      ((u - w) - (starRingEnd ℂ) (u - w)) / (2 * Complex.I) := by
    rw [map_sub]
    ring
  rw [e, norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  have := norm_sub_le (u - w) ((starRingEnd ℂ) (u - w))
  rw [Complex.norm_conj] at this
  linarith

/-- **Agreement of the transforms of an opposite pair** `pairT 𝒬 s z (conj z) m₁ m₂ g (conj g)` of a cube and a subcube about a
site: the grids agree near the site and the trace fields agree up to `η`. -/
lemma agr_pairT {h : Λ₂ ⊆ Λ} {x : Fin 3 → ℤ} {ρ η a : ℝ} (hη : 0 ≤ η) (ha0 : 0 ≤ a) (𝒢 : Finpartition Λ)
    (𝒢₂ : Finpartition Λ₂) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g : Λ → ℂ) (g₂ : Λ₂ → ℂ)
    (ha : ∀ y : Λ₂, ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y - vStarPair m₁ m₂‖ ≤ a)
    (hR : ∀ y : Λ, y.1 ∈ ball x ρ → y.1 ∈ Λ₂)
    (hpart : ∀ y : Λ, y.1 ∈ ball x ρ → 𝒢₂.part y.1 = 𝒢.part y.1)
    (hg : ∀ y : Λ, ∀ hy : y.1 ∈ ball x ρ, ‖g y - g₂ ⟨y.1, hR y hy⟩‖ ≤ η) :
    Agr h x ρ (‖((1 - s : ℝ) : ℂ) / (specGap z₁ z₂ + (1 - s : ℝ) * vStarPair m₁ m₂)‖ * η)
      (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g fun w => (starRingEnd ℂ) (g w))
      (pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ fun w => (starRingEnd ℂ) (g₂ w)) :=
  agr_transformT hη 𝒢 𝒢₂ (1 - s) _ _ _ _ ha0 ha hR hpart fun y hy =>
    (norm_traceGap_conj_sub_le _ _).trans (hg y hy)

end QD.Lib.M9FullCore
