module

public import QD.Lib.M9FullCore.SuppFull
public import QD.Lib.M9FullCore.Floor
public import QD.Lib.SupDist
public import QD.Lib.Walk

/-!
# Lemma 14.20: (14.37) for every supported vector

proof of Lemma 14.20 ("each change of a quadratic form … is at most `CJ^{-0.35}‖f‖²`. The first line of
(14.26) therefore gives (14.37)"). `supp_all`: for real `f` supported in a box of radius `ρ₀` about any
point, the box lies in the ball of radius `2ρ₀` about a site `x₁` of the support, and `SuppFull.supported_assembly` on the
subcube of `x₁` gives the bound, with the floor `∑f² ≤ K fᵗ𝒰f` and `𝒰 ⪰ 0` on the cube.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M9Full

open QD.Lib.M9FullCore

/-- **(14.37) for every supported vector**, from the data of the subcube of every site. -/
theorem supp_all {Λ : Finset (Fin 3 → ℤ)} (Λ₂ : Λ → Finset (Fin 3 → ℤ)) (h : ∀ x, Λ₂ x ⊆ Λ) {ρ₀ : ℝ}
    {C₁ U₁ C₁' U₁' : Matrix Λ Λ ℂ} (C₂ U₂ C₂e U₂e C₂' U₂' : ∀ x, Matrix (Λ₂ x) (Λ₂ x) ℂ) {κ₁ κ₂ κt ηC ηU e K : ℝ}
    (h1 : matOpNorm (C₁' - C₁) + matOpNorm (U₁' - U₁) ≤ κ₁)
    (h2 : ∀ x, matOpNorm (C₂' x - C₂e x) + matOpNorm (U₂' x - U₂e x) ≤ κ₂)
    (ht : ∀ x, matOpNorm (C₂e x - C₂ x) + matOpNorm (U₂e x - U₂ x) ≤ κt)
    (hC : ∀ x, Agr (h x) x.1 (2 * ρ₀) ηC C₁' (C₂' x)) (hU : ∀ x, Agr (h x) x.1 (2 * ρ₀) ηU U₁' (U₂' x))
    (he : 0 ≤ e) (hK0 : 0 ≤ K) (hU₂ : ∀ x, (U₂ x).PosSemidef)
    (hrel : ∀ x, relNorm (U₂ x) (C₂ x - U₂ x) ≤ ENNReal.ofReal e) (hq : U₁.PosSemidef)
    (hK : ∀ f : Λ → ℝ, IsSupportedInBox ρ₀ f →
      ∑ x, f x ^ 2 ≤ K * ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re)
    (f : Λ → ℝ) (hf : IsSupportedInBox ρ₀ f) :
    ‖(fun x => (f x : ℂ)) ⬝ᵥ ((C₁ - U₁) *ᵥ fun x => (f x : ℂ))‖ ≤
      (e + (1 + e) * (κ₁ + κ₂ + κt + ηC + ηU) * K) *
        ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re := by
  have hq' : 0 ≤ ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re := by
    have h0 := (Complex.le_def.1 (hq.dotProduct_mulVec_nonneg fun x => (f x : ℂ))).1
    rwa [star_ofReal_vec] at h0
  by_cases hz : ∀ x, f x = 0
  · have hv : (fun x => (f x : ℂ)) = 0 := funext fun x => by simp [hz x]
    rw [hv, zero_dotProduct, norm_zero, zero_dotProduct, Complex.zero_re, mul_zero]
  push Not at hz
  obtain ⟨x₁, hx₁⟩ := hz
  obtain ⟨c₀, hc₀⟩ := hf
  have hball : ∀ x : Λ, f x ≠ 0 → x.1 ∈ ball x₁.1 (2 * ρ₀) := fun x hx => by
    rw [mem_ball]
    have h1 := hc₀ x hx
    have h2 := hc₀ x₁ hx₁
    have h3 := QD.Lib.Walk.supDist_triangle x.1 c₀ x₁.1
    rw [QD.Lib.SupDist.supDist_comm x.1 c₀] at h3
    have h3' : (supDist x.1 x₁.1 : ℝ) ≤ supDist c₀ x.1 + supDist c₀ x₁.1 := by exact_mod_cast h3
    linarith
  exact supported_assembly (h x₁) f hball h1 (h2 x₁) (ht x₁) (hC x₁) (hU x₁) he hK0 (hU₂ x₁) (hrel x₁) hq'
    (hK f ⟨c₀, hc₀⟩)

end QD.M9Full
