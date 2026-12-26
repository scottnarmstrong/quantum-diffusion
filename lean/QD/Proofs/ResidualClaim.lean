module

public import QD.Statements.M1.ResidualClaim
public import QD.Lib.SiteTrace

/-!
# Proof of the text claim `ResidualClaim` ((5.22), §5.4)

The two orders of the resolvent identity, traced at each site, give `v = X(Δ𝟙 + Φ₀v) = Xᵗ(Δ𝟙 + Φ₀v)`. With `Φ₀ = Φ₁ + τ'S`
this is `(1 - XΦ₁) v = X(Δ𝟙 + τ'Sv)` and the same identity for `Xᵗ`; the push-through identity gives the transpose of the
modified continuation.
-/

public section

open scoped Matrix

namespace QD.ResidualClaim

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- The Ward identity of one order of the two resolvents, for a general matrix `Φ` in the shift. -/
lemma traceGap_eq (H' : Matrix (σ × Fin M) (σ × Fin M) ℂ) (Φ : Matrix σ σ ℝ) (z₁ z₂ : ℂ) (g₁ g₂ : σ → ℂ)
    (A₁ A₂ : Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (hA₁ : A₁ = H' - z₁ • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) - orbDiag (cplx Φ *ᵥ g₁))
    (hA₂ : A₂ = H' - z₂ • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) - orbDiag (cplx Φ *ᵥ g₂))
    (h₁ : IsUnit A₁) (h₂ : IsUnit A₂) (t₁ : ∀ x, g₁ x = siteTrace A₁⁻¹ x) (t₂ : ∀ x, g₂ x = siteTrace A₂⁻¹ x) :
    twoRes A₁⁻¹ A₂⁻¹ *ᵥ (fun x => specGap z₁ z₂ + (cplx Φ *ᵥ traceGap g₁ g₂) x) = traceGap g₁ g₂ ∧
      twoRes A₂⁻¹ A₁⁻¹ *ᵥ (fun x => specGap z₁ z₂ + (cplx Φ *ᵥ traceGap g₁ g₂) x) = traceGap g₁ g₂ := by
  set w : σ → ℂ := fun x => specGap z₁ z₂ + (cplx Φ *ᵥ traceGap g₁ g₂) x with hw
  have h2 : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hv : traceGap g₁ g₂ = (2 * Complex.I)⁻¹ • (g₁ - g₂) := by
    ext x
    simp [traceGap, div_eq_inv_mul]
  have hsub : A₂ - A₁ = (2 * Complex.I) • orbDiag w := by
    have hd : (2 * Complex.I) • (orbDiag w : Matrix (σ × Fin M) (σ × Fin M) ℂ) =
        (z₁ - z₂) • 1 + (orbDiag (cplx Φ *ᵥ g₁) - orbDiag (cplx Φ *ᵥ g₂)) := by
      ext p q
      rcases eq_or_ne p q with rfl | hne
      · simp only [orbDiag, hw, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.diagonal_apply_eq,
          Matrix.one_apply_eq, smul_eq_mul, mul_one, specGap, hv, Matrix.mulVec_smul, Matrix.mulVec_sub,
          Pi.smul_apply, Pi.sub_apply]
        field_simp
      · simp [orbDiag, hne]
    rw [hd, hA₁, hA₂]
    module
  have hiff : IsUnit A₁ ↔ IsUnit A₂ := iff_of_true h₁ h₂
  have e₁ : A₁⁻¹ - A₂⁻¹ = (2 * Complex.I) • (A₁⁻¹ * orbDiag w * A₂⁻¹) := by
    rw [Matrix.inv_sub_inv hiff, hsub, Matrix.mul_smul, Matrix.smul_mul]
  have e₂ : A₁⁻¹ - A₂⁻¹ = (2 * Complex.I) • (A₂⁻¹ * orbDiag w * A₁⁻¹) := by
    rw [← neg_sub, Matrix.inv_sub_inv hiff.symm, ← neg_sub A₂, Matrix.mul_neg, Matrix.neg_mul, neg_neg, hsub,
      Matrix.mul_smul, Matrix.smul_mul]
  have key : ∀ Z Z' : Matrix (σ × Fin M) (σ × Fin M) ℂ, A₁⁻¹ - A₂⁻¹ = (2 * Complex.I) • (Z * orbDiag w * Z') →
      twoRes Z Z' *ᵥ w = traceGap g₁ g₂ := by
    intro Z Z' h
    ext x
    have hx : siteTrace (A₁⁻¹ - A₂⁻¹) x = g₁ x - g₂ x := by
      rw [t₁ x, t₂ x]
      simp only [siteTrace, Matrix.sub_apply, Finset.sum_sub_distrib, mul_sub]
    have hy : siteTrace (A₁⁻¹ - A₂⁻¹) x = (2 * Complex.I) * siteTrace (Z * orbDiag w * Z') x := by
      rw [h]
      simp only [siteTrace, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [← QD.Lib.siteTrace_mul_orbDiag_mul, traceGap, ← hx, hy, mul_div_cancel_left₀ _ h2]
  exact ⟨key _ _ e₁, key _ _ e₂⟩

/-- `v = X(w + Φ₁v)` and `1 - XΦ₁` invertible give `(1 - XΦ₁)⁻¹X w = v`. -/
lemma continuation_mulVec {X Φ : Matrix σ σ ℂ} {v w : σ → ℂ} (hX : IsUnit (1 - X * Φ)) (h : X *ᵥ (w + Φ *ᵥ v) = v) :
    ((1 - X * Φ)⁻¹ * X) *ᵥ w = v := by
  have h1 : (1 - X * Φ) *ᵥ v = X *ᵥ w := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, sub_eq_iff_eq_add, ← Matrix.mulVec_add, h]
  rw [← Matrix.mulVec_mulVec, ← h1, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hX), Matrix.one_mulVec]

end QD.ResidualClaim

open QD QD.ResidualClaim in
theorem QD.ResidualClaim.proof : QD.ResidualClaim.Stmt := by
  intro cstar _ _ Λ _ c _ _ M _ H' _ Φ₀ Φ₁ _ hΦ₁ τ' hΦ z₁ z₂ g₁ g₂ Arg h₁ h₂ X hinv
  obtain ⟨hv, hv'⟩ := traceGap_eq H' Φ₀ z₁ z₂ g₁ g₂ (Arg z₁ g₁) (Arg z₂ g₂) rfl rfl h₁.1 h₂.1 h₁.2 h₂.2
  rw [QD.Lib.twoRes_swap (Arg z₁ g₁)⁻¹] at hv'
  set v := traceGap g₁ g₂ with hvdef
  set w : Λ → ℂ := fun x => specGap z₁ z₂ + ((τ' : ℂ) • (cplx (walkMatrix c Λ) *ᵥ v)) x with hw
  have hsplit : (fun x => specGap z₁ z₂ + (cplx Φ₀ *ᵥ v) x) = w + cplx Φ₁ *ᵥ v := by
    have e : cplx Φ₀ = cplx Φ₁ + (τ' : ℂ) • cplx (walkMatrix c Λ) := by
      ext x y
      have := congrFun (congrFun hΦ x) y
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
      simp only [cplx, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_add, ← this, add_sub_cancel]
    funext x
    simp only [hw, e, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply]
    ring
  rw [hsplit] at hv hv'
  change (X *ᵥ (w + cplx Φ₁ *ᵥ v) = v) at hv
  change (Xᵀ *ᵥ (w + cplx Φ₁ *ᵥ v) = v) at hv'
  have hΦt : (cplx Φ₁)ᵀ = cplx Φ₁ := by
    ext x y
    exact congrArg (fun r : ℝ => (r : ℂ)) (hΦ₁.apply x y)
  have hinv' : IsUnit (1 - Xᵀ * cplx Φ₁) := by
    rw [Matrix.isUnit_iff_isUnit_det] at hinv ⊢
    have e : (1 - Xᵀ * cplx Φ₁) = (1 - cplx Φ₁ * X)ᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hΦt]
    rw [e, Matrix.det_transpose, Matrix.det_one_sub_mul_comm]
    exact hinv
  have htr : ((1 - X * cplx Φ₁)⁻¹ * X)ᵀ = (1 - Xᵀ * cplx Φ₁)⁻¹ * Xᵀ := by
    have e : (1 - X * cplx Φ₁)ᵀ = 1 - cplx Φ₁ * Xᵀ := by
      rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul, hΦt]
    have hu : IsUnit (1 - cplx Φ₁ * Xᵀ).det := by
      rw [← e, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).1 hinv
    have hu' := (Matrix.isUnit_iff_isUnit_det _).1 hinv'
    have push : (1 - Xᵀ * cplx Φ₁) * Xᵀ = Xᵀ * (1 - cplx Φ₁ * Xᵀ) := by
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, e]
    calc Xᵀ * (1 - cplx Φ₁ * Xᵀ)⁻¹
        = (1 - Xᵀ * cplx Φ₁)⁻¹ * ((1 - Xᵀ * cplx Φ₁) * Xᵀ) * (1 - cplx Φ₁ * Xᵀ)⁻¹ := by
          rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu']
      _ = (1 - Xᵀ * cplx Φ₁)⁻¹ * Xᵀ := by
          rw [push, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_right _ _ hu]
  refine ⟨continuation_mulVec hinv hv, ?_⟩
  rw [htr]
  exact continuation_mulVec hinv' hv'
