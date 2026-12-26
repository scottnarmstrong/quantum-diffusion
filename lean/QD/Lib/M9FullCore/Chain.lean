module

public import QD.Lib.M9FullCore.Supported
public import QD.Lib.M9FullCore.Floor
public import QD.Lib.M9FullCore.LocPoly

/-!
# Lemma 14.20: the chain of quadratic forms for (14.37) (Step 3)

proof of Lemma 14.20: "Copy `f` to the corresponding subcube. By (14.34), the comparison of
restrictions and the two returns to `E`, each change of a quadratic form, including the comparison energy itself, is at most
`CJ^{-0.35}‖f‖²`. The first line of (14.26) therefore gives (14.37)". For `f` supported in a ball,
`form_chain` bounds the difference of the forms of `A₁` (cube) and `A₂` (subcube) through matrices `B₁, B₂` agreeing on the
ball; `supported_core` assembles (14.37) from the changes of `𝒞` and `𝒰`, their agreement at the common parameter,
the relative bound on the subcube and the floor `‖f‖² ≤ K fᵗ𝒰f`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Lib.M9FullCore

variable {Λ Λ₂ : Finset (Fin 3 → ℤ)}

lemma norm_form_le (A : Matrix Λ Λ ℂ) (f : Λ → ℝ) :
    ‖(fun x => (f x : ℂ)) ⬝ᵥ (A *ᵥ fun x => (f x : ℂ))‖ ≤ ‖A‖ * ∑ x, f x ^ 2 := by
  have h := QD.Lib.dot_le A (fun x => (f x : ℂ)) (fun x => (f x : ℂ))
  rwa [star_ofReal_vec, mul_assoc, ← sq, nv_sq_ofReal] at h

lemma sum_sq_restrict_le (h : Λ₂ ⊆ Λ) (f : Λ → ℝ) : ∑ y : Λ₂, f ⟨y.1, h y.2⟩ ^ 2 ≤ ∑ x, f x ^ 2 := by
  let e : Λ₂ ↪ Λ := ⟨fun y => ⟨y.1, h y.2⟩, fun a b hab => Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
  calc ∑ y : Λ₂, f ⟨y.1, h y.2⟩ ^ 2 = ∑ x ∈ Finset.univ.map e, f x ^ 2 := (Finset.sum_map Finset.univ e (fun x => f x ^ 2)).symm
    _ ≤ ∑ x, f x ^ 2 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

/-- **The chain of forms**: cube to subcube through matrices agreeing on the support. -/
theorem form_chain (h : Λ₂ ⊆ Λ) {R : Set (Fin 3 → ℤ)} (A₁ B₁ : Matrix Λ Λ ℂ) (A₂ B₂ : Matrix Λ₂ Λ₂ ℂ) (f : Λ → ℝ)
    (hf : ∀ x : Λ, f x ≠ 0 → x.1 ∈ R) :
    ‖(fun x => (f x : ℂ)) ⬝ᵥ (A₁ *ᵥ fun x => (f x : ℂ)) -
        (fun y : Λ₂ => (f ⟨y.1, h y.2⟩ : ℂ)) ⬝ᵥ (A₂ *ᵥ fun y : Λ₂ => (f ⟨y.1, h y.2⟩ : ℂ))‖ ≤
      (‖A₁ - B₁‖ + ‖cut R * (B₁ - ext h B₂)‖ + ‖B₂ - A₂‖) * ∑ x, f x ^ 2 := by
  set v : Λ → ℂ := fun x => (f x : ℂ) with hv
  set f₂ : Λ₂ → ℝ := fun y => f ⟨y.1, h y.2⟩ with hf₂
  set v₂ : Λ₂ → ℂ := fun y => (f₂ y : ℂ) with hv₂
  have e1 : v ⬝ᵥ ((A₁ - B₁) *ᵥ v) = v ⬝ᵥ (A₁ *ᵥ v) - v ⬝ᵥ (B₁ *ᵥ v) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have e3 : v₂ ⬝ᵥ ((B₂ - A₂) *ᵥ v₂) = v₂ ⬝ᵥ (B₂ *ᵥ v₂) - v₂ ⬝ᵥ (A₂ *ᵥ v₂) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
  have key : v ⬝ᵥ (A₁ *ᵥ v) - v₂ ⬝ᵥ (A₂ *ᵥ v₂) =
      v ⬝ᵥ ((A₁ - B₁) *ᵥ v) + (v ⬝ᵥ (B₁ *ᵥ v) - v₂ ⬝ᵥ (B₂ *ᵥ v₂)) + v₂ ⬝ᵥ ((B₂ - A₂) *ᵥ v₂) := by
    rw [e1, e3]
    ring
  have h1 := norm_form_le (A₁ - B₁) f
  have h2 := form_restrict_le h B₁ B₂ f hf
  have h3 := (norm_form_le (B₂ - A₂) f₂).trans
    (mul_le_mul_of_nonneg_left (sum_sq_restrict_le h f) (norm_nonneg _))
  rw [key]
  refine norm_add₃_le.trans ?_
  have := add_le_add (add_le_add h1 h2) h3
  linarith

/-- **The assembly of (14.37).** `C₁, U₁` are the forms of the cube at `E`, `C₁', U₁'` at the common parameter,
`C₂', U₂'` those of the subcube there, `C₂, U₂` the subcube's forms on which (14.26) gives the relative bound `e`. -/
theorem supported_core (h : Λ₂ ⊆ Λ) {x₀ : Fin 3 → ℤ} {ρ : ℝ} (f : Λ → ℝ) (hf : ∀ x : Λ, f x ≠ 0 → x.1 ∈ ball x₀ ρ)
    {C₁ U₁ C₁' U₁' : Matrix Λ Λ ℂ} {C₂ U₂ C₂' U₂' : Matrix Λ₂ Λ₂ ℂ} {dC₁ dU₁ ηC ηU dC₂ dU₂ e K : ℝ}
    (hdC₁ : ‖C₁ - C₁'‖ ≤ dC₁) (hdU₁ : ‖U₁ - U₁'‖ ≤ dU₁) (hC : Agr h x₀ ρ ηC C₁' C₂') (hU : Agr h x₀ ρ ηU U₁' U₂')
    (hdC₂ : ‖C₂' - C₂‖ ≤ dC₂) (hdU₂ : ‖U₂' - U₂‖ ≤ dU₂) (he : 0 ≤ e) (hU₂ : U₂.PosSemidef)
    (hrel : relNorm U₂ (C₂ - U₂) ≤ ENNReal.ofReal e)
    (hK : ∑ x, f x ^ 2 ≤ K * ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re) :
    ‖(fun x => (f x : ℂ)) ⬝ᵥ (C₁ *ᵥ fun x => (f x : ℂ)) - (fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))‖ ≤
      (e + ((dC₁ + ηC + dC₂) + (dU₁ + ηU + dU₂) + e * (dU₁ + ηU + dU₂)) * K) *
        ((fun x => (f x : ℂ)) ⬝ᵥ (U₁ *ᵥ fun x => (f x : ℂ))).re := by
  set v₂ : Λ₂ → ℂ := fun y => (f ⟨y.1, h y.2⟩ : ℂ) with hv₂
  have hC' := (form_chain h C₁ C₁' C₂ C₂' f hf).trans (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add hdC₁ hC) hdC₂) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have hU' := (form_chain h U₁ U₁' U₂ U₂' f hf).trans (mul_le_mul_of_nonneg_right
    (add_le_add (add_le_add hdU₁ hU) hdU₂) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
  have h3 : ‖v₂ ⬝ᵥ (C₂ *ᵥ v₂) - v₂ ⬝ᵥ (U₂ *ᵥ v₂)‖ ≤ e * (v₂ ⬝ᵥ (U₂ *ᵥ v₂)).re := by
    have := form_le_of_relNorm he hU₂ hrel v₂
    rwa [hv₂, star_ofReal_vec, Matrix.sub_mulVec, dotProduct_sub] at this
  have hηC := hC.nonneg
  have hηU := hU.nonneg
  have hd : 0 ≤ dC₁ := (norm_nonneg _).trans hdC₁
  have hd' : 0 ≤ dU₁ := (norm_nonneg _).trans hdU₁
  have hd₂ : 0 ≤ dC₂ := (norm_nonneg _).trans hdC₂
  have hd₂' : 0 ≤ dU₂ := (norm_nonneg _).trans hdU₂
  exact supported_of_near he (by positivity) (by positivity) hC' hU' h3 hK

end QD.Lib.M9FullCore
