module

public import QD.Lib.M9FullCore.AgrC
public import QD.Lib.M9FullCore.UBand
public import QD.Lib.LocalitySetup

/-!
# Lemma 14.20: agreement of the forms of the cube and a subcube at a common pair (Step 3)

proof of Lemma 14.20: "Each retained product … sees the same grid, trace and inverse to the chosen precision in a
box of radius `10J^9` about the center. … Thus `𝒞, 𝓕` and the expression for `𝒰` agree there". For the transform
`T = pairT 𝒬 s z₁ z₂ m₁ m₂ g ḡ` of the cube and `T₂` of a subcube, built from grids whose cells agree near the site and from trace
fields `g, g₂` agreeing there up to `η_g`: `agr_comparisonC_pair` (the comparison matrices `Tᵗ𝓕T`, from `agr_pairT` and
`agr_comparisonC_transfer`) and `agr_formU_pair` (the reference forms `formU S τ T`, from `agr_pairT` and `exists_agr_formU`).
The range of `T` is the grid diameter (`Lib.Locality.rng_transformT`, `Lib.Locality.rng_cellAverage`).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

open QD.Lib.Approx

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The transform of a pair has range the grid diameter. -/
lemma rng_pairT (𝒢 : Finpartition Λ) {d : ℝ} (hd : (M3.gridDiameter 𝒢 : ℝ) ≤ d) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ)
    (g₁ g₂ : Λ → ℂ) : Rng id d (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g₁ g₂) := by
  have h0 : (0 : ℝ) ≤ M3.gridDiameter 𝒢 := Nat.cast_nonneg _
  have h := QD.Lib.Locality.rng_transformT h0 (QD.Lib.Locality.rng_cellAverage 𝒢) (1 - s) (specGap z₁ z₂)
    (vStarPair m₁ m₂) (traceGap g₁ g₂)
  exact fun i j hij => (h i j hij).trans hd

/-- The error of the transforms of a pair, `‖(1-s)/(Δ + (1-s)v_*)‖ η_g`. -/
noncomputable def pairErr (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (ηg : ℝ) : ℝ :=
  ‖((1 - s : ℝ) : ℂ) / (specGap z₁ z₂ + (1 - s : ℝ) * vStarPair m₁ m₂)‖ * ηg

lemma pairErr_nonneg (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) {ηg : ℝ} (hη : 0 ≤ ηg) : 0 ≤ pairErr s z₁ z₂ m₁ m₂ ηg :=
  mul_nonneg (norm_nonneg _) hη

/-- **Agreement of the comparison matrices of a pair** on the cube and a subcube. -/
theorem agr_comparisonC_pair (hM : 1 ≤ M) (h : Λ₂ ⊆ Λ) (c : Cond) (τ : ℝ) (β : ℂ) (m : ℕ)
    {r a b C c' tl Gb η ρ d ηg av : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hC : 0 ≤ C) (htl : 0 ≤ tl) (hη : 0 ≤ η)
    (hηg : 0 ≤ ηg) (hav : 0 ≤ av)
    (hS : ∀ Λ' : Finset (Fin 3 → ℤ), ‖1 - cplx (walkMatrix c Λ')‖ ≤ 2)
    {G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ}
    (hB₁ : CubeBand c Λ τ β m r a b C c' tl Gb G₁) (hB₂ : CubeBand c Λ₂ τ β m r a b C c' tl Gb G₂) (x : Fin 3 → ℤ)
    (hin : ∀ w ∈ Λ, (supDist w x : ℝ) ≤ (ρ + d) + (2 * m + 1) * (r + 1) + r + 1 → w ∈ Λ₂)
    (hrow : ∀ w : Λ, w.1 ∈ ball x ((ρ + d) + (2 * m + 1) * (r + 1)) →
      ‖siteProj M w * (G₁ - extendByZero G₂)‖ ≤ η)
    (𝒢 : Finpartition Λ) (𝒢₂ : Finpartition Λ₂) (h𝒢 : (M3.gridDiameter 𝒢 : ℝ) ≤ d)
    (h𝒢₂ : (M3.gridDiameter 𝒢₂ : ℝ) ≤ d) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g : Λ → ℂ) (g₂ : Λ₂ → ℂ)
    (hav₂ : ∀ y : Λ₂, ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y - vStarPair m₁ m₂‖ ≤ av)
    (hR : ∀ y : Λ, y.1 ∈ ball x (ρ + (d + ((2 * m + 1) * (r + 1) + r))) → y.1 ∈ Λ₂)
    (hpart : ∀ y : Λ, y.1 ∈ ball x (ρ + (d + ((2 * m + 1) * (r + 1) + r))) → 𝒢₂.part y.1 = 𝒢.part y.1)
    (hg : ∀ y : Λ, ∀ hy : y.1 ∈ ball x (ρ + (d + ((2 * m + 1) * (r + 1) + r))), ‖g y - g₂ ⟨y.1, hR y hy⟩‖ ≤ ηg)
    (hTn : ‖pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w))‖ ≤ 2)
    (hT₂n : ‖pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w))‖ ≤ 2) :
    Agr h x ρ ((pairErr s z₁ z₂ m₁ m₂ ηg * fLBound C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m +
        2 * agrErr β m C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b ‖(τ : ℂ)‖ (Λ.card * (η * (2 * Gb + η)))) * 2 +
        2 * fLBound C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m * pairErr s z₁ z₂ m₁ m₂ ηg +
        4 * bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m + 4 * bandErr C c' (‖(τ : ℂ)‖ * (Gb * tl)) a b m)
      (comparisonC (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w)))
        (transfer (walkMatrix c Λ) τ (twoRes G₁ G₁ᴴ)))
      (comparisonC (pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)))
        (transfer (walkMatrix c Λ₂) τ (twoRes G₂ G₂ᴴ))) := by
  have hT := agr_pairT (h := h) hηg hav 𝒢 𝒢₂ s z₁ z₂ m₁ m₂ g g₂ hav₂ hR hpart hg
  exact agr_comparisonC_transfer hM h c τ β m hr ha hC htl hη hS hB₁ hB₂ x hin hrow (rng_pairT 𝒢 h𝒢 _ _ _ _ _ _ _)
    (rng_pairT 𝒢₂ h𝒢₂ _ _ _ _ _ _ _) hTn hT₂n hT

/-- The radius on which the transforms must agree for `agr_formU_pair`. -/
noncomputable def uRad (ρ d : ℝ) (m L : ℕ) : ℝ :=
  ρ + (2 * d + ((2 * m + 1) * (L + 2 * d) + L)) + d

/-- **Agreement of the reference forms of a pair** on the cube and a subcube. -/
theorem agr_formU_pair (hPoly : QD.PolyinverseClaim.Stmt) :
    ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
      ∀ {Λ Λ₂ : Finset (Fin 3 → ℤ)} (h : Λ₂ ⊆ Λ) (x : Fin 3 → ℤ) (c : Cond) (τ : ℝ) (m L : ℕ) (ρ d ηg av δ : ℝ)
        (𝒢 : Finpartition Λ) (𝒢₂ : Finpartition Λ₂) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g : Λ → ℂ) (g₂ : Λ₂ → ℂ),
        ‖cplx (walkMatrix c Λ)‖ ≤ 1 → ‖cplx (walkMatrix c Λ₂)‖ ≤ 1 → 0 < τ → 1 ≤ m → 0 ≤ d → 0 ≤ ηg → 0 ≤ av →
        ‖resK (cplx (walkMatrix c Λ)) τ - resL (cplx (walkMatrix c Λ)) τ L‖ ≤ δ →
        ‖resK (cplx (walkMatrix c Λ₂)) τ - resL (cplx (walkMatrix c Λ₂)) τ L‖ ≤ δ → δ ≤ ε₀ →
        (M3.gridDiameter 𝒢 : ℝ) ≤ d → (M3.gridDiameter 𝒢₂ : ℝ) ≤ d →
        ‖pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w)) - 1‖ ≤ 1 / 8 →
        ‖pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)) - 1‖ ≤ 1 / 8 →
        (∀ w ∈ Λ, (supDist w x : ℝ) ≤ ρ + (2 * d + ((2 * m + 1) * (L + 2 * d) + L)) + L + 1 → w ∈ Λ₂) →
        (∀ y : Λ₂, ‖traceGap g₂ (fun w => (starRingEnd ℂ) (g₂ w)) y - vStarPair m₁ m₂‖ ≤ av) →
        ∀ hR : (∀ y : Λ, y.1 ∈ ball x (uRad ρ d m L) → y.1 ∈ Λ₂),
        (∀ y : Λ, y.1 ∈ ball x (uRad ρ d m L) → 𝒢₂.part y.1 = 𝒢.part y.1) →
        (∀ y : Λ, ∀ hy : y.1 ∈ ball x (uRad ρ d m L), ‖g y - g₂ ⟨y.1, hR y hy⟩‖ ≤ ηg) →
        Agr h x ρ (uErr (β₀ : ℂ) m (pairErr s z₁ z₂ m₁ m₂ ηg * 2 + 2 * pairErr s z₁ z₂ m₁ m₂ ηg) (1 + δ) (2 + δ)
            (2 + C * (δ + Real.exp (-(c' * m)))) 4 + uBandErr C c' δ m + uBandErr C c' δ m)
          (formU (walkMatrix c Λ) τ (pairT (cellAverage 𝒢) s z₁ z₂ m₁ m₂ g (fun w => (starRingEnd ℂ) (g w))))
          (formU (walkMatrix c Λ₂) τ
            (pairT (cellAverage 𝒢₂) s z₁ z₂ m₁ m₂ g₂ (fun w => (starRingEnd ℂ) (g₂ w)))) := by
  obtain ⟨β₀, c', C, ε₀, hβ₀, hc', hC, hε₀, hU⟩ := exists_agr_formU hPoly
  refine ⟨β₀, c', C, ε₀, hβ₀, hc', hC, hε₀, ?_⟩
  intro Λ Λ₂ h x c τ m L ρ d ηg av δ 𝒢 𝒢₂ s z₁ z₂ m₁ m₂ g g₂ hS₁ hS₂ hτ hm hd hηg hav hδ₁ hδ₂ hδ h𝒢 h𝒢₂ hT₁ hT₂
    hin hav₂ hR hpart hg
  exact hU h x c τ m L ρ d _ δ _ _ hS₁ hS₂ hτ hm hd hδ₁ hδ₂ hδ (rng_pairT 𝒢 h𝒢 _ _ _ _ _ _ _)
    (rng_pairT 𝒢₂ h𝒢₂ _ _ _ _ _ _ _) hT₁ hT₂ hin (agr_pairT (h := h) hηg hav 𝒢 𝒢₂ s z₁ z₂ m₁ m₂ g g₂ hav₂ hR hpart hg)

end QD.Lib.M9FullCore
