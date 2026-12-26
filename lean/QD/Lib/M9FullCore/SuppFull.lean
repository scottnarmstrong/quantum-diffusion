module

public import QD.Lib.M9FullCore.Chain
public import QD.Lib.RealFactors
public import QD.Lib.PropagationShared
public import QD.Statements.M1.M1Variational

/-!
# Lemma 14.20: the assembly of (14.37) from the chain of changes (Step 3)

proof of Lemma 14.20: "By (14.34), the comparison of restrictions and the two returns to `E`, each change
of a quadratic form, including the comparison energy itself, is at most `CJ^{-0.35}‖f‖²`. The first line of (14.26)
therefore gives (14.37)". `supported_assembly` takes the changes in the form the statements give them: the full cube
from `E` to the common parameter (`κ₁`, `M9ChangeformsClaim`), the subcube back to `E` (`κ₂`, `M9ChangeformsClaim`) and from the
branch
of `H` to that of `H - V` (`κ_t`, Lemma 14.18), the agreement of the cube and the subcube at the common parameter (`η_C, η_U`),
the relative bound `e` (Lemma 14.16) and the floor `∑f² ≤ K fᵗ𝒰f`. `realU_posSemidef`: `𝒰⁰` is positive semidefinite on a
box (Lemma 5.11) when the real transform is within `1/2` of the identity.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

/-- `𝒰⁰` is positive semidefinite on a box. -/
lemma realU_posSemidef (hVar : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hΛ : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (𝒢 : Finpartition Λ)
    {s E : ℝ} (hs : s < 1) (g : Λ → ℂ) (hT : ‖realT (cellAverage 𝒢) s E g - 1‖ ≤ 1 / 2) :
    (realU (walkMatrix c Λ) (cellAverage 𝒢) s E g).PosSemidef := by
  have hτ : 0 < 1 - s := by linarith
  have hU := (hVar cstar hc0 hc1 Λ hΛ c hc hdeg (1 - s) hτ).2 (realT (cellAverage 𝒢) s E g)
    (QD.Lib.RealFactors.realT_im_eq_zero 𝒢 s E g) (QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le hT (by norm_num))
  obtain ⟨-, hUe, -, hpsd, -⟩ := hU
  rw [realU, ← hUe]
  exact hpsd

/-- **The assembly of (14.37).** -/
theorem supported_assembly (h : Λ₂ ⊆ Λ) {x₀ : Fin 3 → ℤ} {ρ : ℝ} (f : Λ → ℝ)
    (hf : ∀ x : Λ, f x ≠ 0 → x.1 ∈ ball x₀ ρ)
    {C₁ U₁ C₁' U₁' : Matrix Λ Λ ℂ} {C₂ U₂ C₂e U₂e C₂' U₂' : Matrix Λ₂ Λ₂ ℂ} {κ₁ κ₂ κt ηC ηU e K : ℝ}
    (h1 : matOpNorm (C₁' - C₁) + matOpNorm (U₁' - U₁) ≤ κ₁)
    (h2 : matOpNorm (C₂' - C₂e) + matOpNorm (U₂' - U₂e) ≤ κ₂)
    (ht : matOpNorm (C₂e - C₂) + matOpNorm (U₂e - U₂) ≤ κt)
    (hC : Agr h x₀ ρ ηC C₁' C₂') (hU : Agr h x₀ ρ ηU U₁' U₂') (he : 0 ≤ e) (hK0 : 0 ≤ K) (hU₂ : U₂.PosSemidef)
    (hrel : relNorm U₂ (C₂ - U₂) ≤ ENNReal.ofReal e)
    (hq : 0 ≤ ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re)
    (hK : ∑ x, f x ^ 2 ≤ K * ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re) :
    ‖(fun x => (f x : ℂ)) ⬝ᵥ ((C₁ - U₁) *ᵥ fun x => (f x : ℂ))‖ ≤
      (e + (1 + e) * (κ₁ + κ₂ + κt + ηC + ηU) * K) *
        ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re := by
  have hC₂ : ‖C₂' - C₂‖ ≤ ‖C₂' - C₂e‖ + ‖C₂e - C₂‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (C₂' - C₂e) (C₂e - C₂)
  have hU₂' : ‖U₂' - U₂‖ ≤ ‖U₂' - U₂e‖ + ‖U₂e - U₂‖ := by
    simpa only [sub_add_sub_cancel] using norm_add_le (U₂' - U₂e) (U₂e - U₂)
  have hcore := supported_core h f hf (le_of_eq (norm_sub_rev C₁ C₁')) (le_of_eq (norm_sub_rev U₁ U₁')) hC hU hC₂ hU₂'
    he hU₂ hrel hK
  rw [Matrix.sub_mulVec, dotProduct_sub]
  refine hcore.trans (mul_le_mul_of_nonneg_right ?_ hq)
  have m1 : matOpNorm (C₁' - C₁) = ‖C₁' - C₁‖ := rfl
  have m2 : matOpNorm (U₁' - U₁) = ‖U₁' - U₁‖ := rfl
  have m3 : matOpNorm (C₂' - C₂e) = ‖C₂' - C₂e‖ := rfl
  have m4 : matOpNorm (U₂' - U₂e) = ‖U₂' - U₂e‖ := rfl
  have m5 : matOpNorm (C₂e - C₂) = ‖C₂e - C₂‖ := rfl
  have m6 : matOpNorm (U₂e - U₂) = ‖U₂e - U₂‖ := rfl
  rw [m1, m2] at h1
  rw [m3, m4] at h2
  rw [m5, m6] at ht
  have hηC := hC.nonneg
  have hηU := hU.nonneg
  have n1 := norm_nonneg (C₁' - C₁)
  have n2 := norm_nonneg (U₁' - U₁)
  have n3 := norm_nonneg (C₂' - C₂e)
  have n4 := norm_nonneg (U₂' - U₂e)
  have n5 := norm_nonneg (C₂e - C₂)
  have n6 := norm_nonneg (U₂e - U₂)
  set W := κ₁ + κ₂ + κt + ηC + ηU with hW
  set A := ‖C₁' - C₁‖ + ηC + (‖C₂' - C₂e‖ + ‖C₂e - C₂‖) with hAdef
  set B := ‖U₁' - U₁‖ + ηU + (‖U₂' - U₂e‖ + ‖U₂e - U₂‖) with hBdef
  have hAB : A + B ≤ W := by linarith
  have hB : B ≤ W := by linarith
  have hsum : A + B + e * B ≤ (1 + e) * W := by nlinarith [mul_le_mul_of_nonneg_left hB he]
  nlinarith [mul_le_mul_of_nonneg_right hsum hK0]

end QD.Lib.M9FullCore
