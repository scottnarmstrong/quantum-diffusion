module

public import QD.Statements.M1.EnergyFormClaim
public import QD.Lib.Walk
public import QD.Lib.EnergyForm
public import QD.Proofs.EnergyFormClaim.RelNorm

/-!
# Proof of `EnergyFormClaim`: the relative norm and the energy `ℰ_τ`

The relative norm is treated in `QD.Proofs.EnergyFormClaim.RelNorm`. The energy `ℰ_{τ,a}` is the functional calculus of
`L = 1 - S` at `u ↦ (u + a) / (u + a + τ)`, so its bounds and monotonicity are scalar inequalities on `[0, ∞)`. The kernel of
`L` consists of the constants, because the walk of a box with positive conductances is irreducible.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.EnergyFormClaim

open QD.Lib.EnergyForm

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Matrix n n ℂ}

/-- `L (L + b)⁻¹` has the kernel of `L`. -/
lemma mul_inv_add_mulVec_eq_zero_iff {b : ℂ} (h : IsUnit (L + b • (1 : Matrix n n ℂ))) (f : n → ℂ) :
    (L * (L + b • 1)⁻¹) *ᵥ f = 0 ↔ L *ᵥ f = 0 := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).1 h
  have hcomm : Commute L (L + b • (1 : Matrix n n ℂ)) :=
    (Commute.refl L).add_right ((Commute.one_right L).smul_right b)
  have h1 : (L + b • 1) * (L * (L + b • 1)⁻¹) = L := by
    rw [← mul_assoc, ← hcomm.eq, Matrix.mul_nonsing_inv_cancel_right _ _ hdet]
  have h2 : (L + b • 1)⁻¹ * L = L * (L + b • 1)⁻¹ := by
    conv_lhs => arg 2; rw [← h1]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ hdet]
  constructor
  · intro hf
    rw [← h1, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_zero]
  · intro hf
    rw [← h2, ← Matrix.mulVec_mulVec, hf, Matrix.mulVec_zero]

omit [DecidableEq n] in
/-- The kernel of a real matrix is closed under conjugation; so `Yᴴ` annihilates it exactly when `Yᵀ` does. -/
lemma annihilates_real_iff (Φ : Matrix n n ℝ) (Y : Matrix n n ℂ) :
    (∀ g, cplx Φ *ᵥ g = 0 → Y *ᵥ g = 0 ∧ Yᴴ *ᵥ g = 0) ↔
      ∀ g, cplx Φ *ᵥ g = 0 → Y *ᵥ g = 0 ∧ Yᵀ *ᵥ g = 0 := by
  have hker : ∀ g, cplx Φ *ᵥ g = 0 → cplx Φ *ᵥ star g = 0 := by
    intro g hg
    have h : cplx Φ *ᵥ star g = star (cplx Φ *ᵥ g) := by
      funext x
      simp [Matrix.mulVec, dotProduct, cplx]
    rw [h, hg, star_zero]
  have hstar : ∀ g, Yᴴ *ᵥ g = star (Yᵀ *ᵥ star g) := by
    intro g
    funext x
    simp [Matrix.mulVec, dotProduct]
  refine ⟨fun h g hg => ⟨(h g hg).1, ?_⟩, fun h g hg => ⟨(h g hg).1, ?_⟩⟩
  · have h' := (h _ (hker g hg)).2
    rwa [hstar, star_star, star_eq_zero] at h'
  · rw [hstar, (h _ (hker g hg)).2, star_zero]

/-- **Text claim `EnergyFormClaim`**: the relative norm of a real nonnegative form, and the energy of the walk of a box.
-/
theorem proof : QD.EnergyFormClaim.Stmt := by
  refine ⟨fun Λ Φ _ hΦ Y => ?_, fun cstar hc0 _ Λ hΛ c hc hdeg => ?_⟩
  · refine ⟨(relNorm_lt_top_iff hΦ).trans (annihilates_real_iff Φ Y), fun h => ?_⟩
    exact relNorm_eq_of_annihilates hΦ ((relNorm_lt_top_iff hΦ).1 h)
  intro S
  have hnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  obtain ⟨-, -, -, -, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (Λ := Λ) hnn hdeg
  change (1 - cplx S).PosSemidef at hL
  have hspec : ∀ x ∈ spectrum ℝ (1 - cplx S), 0 ≤ x := fun x hx =>
    spectrum_nonneg_of_nonneg (Matrix.nonneg_iff_posSemidef.2 hL) hx
  have hsa : IsSelfAdjoint (1 - cplx S) := hL.isHermitian
  have hcont : ∀ g : ℝ → ℝ, ContinuousOn g (spectrum ℝ (1 - cplx S)) := fun g =>
    (Matrix.finite_real_spectrum (A := 1 - cplx S)).continuousOn g
  have hE : ∀ τ a : ℝ, 0 < a + τ →
      energyForm S τ a = cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) := fun τ a h =>
    (isUnit_add_and_eq_cfc hL a h).2
  have hlow : ∀ τ a : ℝ, 0 ≤ τ → 0 ≤ a → 0 < a + τ →
      (energyForm S τ a - ((a / (a + τ) : ℝ) : ℂ) • (1 : Matrix Λ Λ ℂ)).PosSemidef := by
    intro τ a hτ ha hat
    rw [← Matrix.le_iff, hE τ a hat, Complex.coe_smul, ← Algebra.algebraMap_eq_smul_one]
    refine (algebraMap_le_cfc_iff _ _ _ (hcont _) hsa).2 fun x hx => ?_
    have hx0 := hspec x hx
    rw [div_le_div_iff₀ hat (by linarith)]
    nlinarith [mul_nonneg hx0 hτ]
  refine ⟨fun τ hτ Y => ?_, fun τ a hτ ha hat => ?_⟩
  · have h0τ : (0 : ℝ) < 0 + τ := by rwa [zero_add]
    have hpsd : (energyForm S τ 0).PosSemidef := by
      simpa using hlow τ 0 hτ.le le_rfl h0τ
    have hker : ∀ g, energyForm S τ 0 *ᵥ g = 0 ↔ ∃ z : ℂ, g = z • fun _ => 1 := by
      intro g
      rw [← walk_ker_iff hc0 hΛ hc hdeg g]
      have h := mul_inv_add_mulVec_eq_zero_iff (isUnit_add_and_eq_cfc hL 0 h0τ).1 g
      simpa only [energyForm, Complex.ofReal_zero, zero_smul, add_zero] using h
    have hrow : Yᴴ *ᵥ (fun _ => 1) = 0 ↔ (fun _ => 1) ᵥ* Y = 0 := by
      have h : Yᴴ *ᵥ (fun _ => 1) = star ((fun _ => 1) ᵥ* Y) := by
        rw [Matrix.star_vecMul]
        congr 1
        funext x
        simp
      rw [h, star_eq_zero]
    rw [relNorm_lt_top_iff hpsd, HasZeroSums, ← hrow]
    refine ⟨fun h => h _ ((hker _).2 ⟨1, (one_smul _ _).symm⟩), fun h g hg => ?_⟩
    obtain ⟨z, rfl⟩ := (hker g).1 hg
    simp [Matrix.mulVec_smul, h.1, h.2]
  · intro ℰ
    have hℰ : ℰ = cfc (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S) := hE τ a hat
    refine ⟨(isUnit_add_and_eq_cfc hL a hat).1, ?_, hlow τ a hτ ha hat, ?_, fun a' haa' => ?_,
      fun τ' hτ' hττ' hat' => ?_⟩
    · rw [hℰ]
      exact cfc_predicate (fun x : ℝ => (x + a) / (x + (a + τ))) (1 - cplx S)
    · rw [← Matrix.le_iff, hℰ]
      refine cfc_le_one _ _ fun x hx => ?_
      have hx0 := hspec x hx
      rw [div_le_one (by linarith)]
      linarith
    · rw [← Matrix.le_iff, hℰ, hE τ a' (by linarith)]
      refine cfc_mono (fun x hx => ?_) (hcont _) (hcont _)
      have hx0 := hspec x hx
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith [mul_nonneg hτ (sub_nonneg.2 haa')]
    · rw [← Matrix.le_iff, hℰ, hE τ' a hat']
      refine cfc_mono (fun x hx => ?_) (hcont _) (hcont _)
      have hx0 := hspec x hx
      exact div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)

end QD.EnergyFormClaim
