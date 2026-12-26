module

public import QD.Proofs.Blocks.Cutoff
public import QD.Proofs.Blocks.Spectral
public import QD.Proofs.Blocks.Events
public import QD.Defs.M15.Upsilon
public import QD.Lib.CalcEvol

/-!
# Proposition 21.1: operator facts on the lattice

Forms `u* Z v` against `‖Z‖`; multipliers are linear in the symbol; the forms of `T` of Proposition 21.4 and of `Υ`
as
`⟪e^{-ir²tH}F₁(H)ψ₁, m e^{-ir²tH}F₂(H)ψ₂⟫`; and the spectral masses `μ_ψ[α,β] ≤ K(β-α+2η)` of `ψ = vecAt x u` on the
resolvent event (proof of Proposition 21.1).
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Matrix

namespace QD.Blocks

variable {M : ℕ}

lemma bilin_le_matOpNorm (A : Matrix (Fin M) (Fin M) ℂ) (u v : EuclideanSpace ℂ (Fin M)) :
    ‖star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp)‖ ≤ matOpNorm A * ‖u‖ * ‖v‖ := by
  have e : star u.ofLp ⬝ᵥ (A *ᵥ v.ofLp) = ⟪u, Matrix.toEuclideanCLM (𝕜 := ℂ) A v⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toEuclideanCLM, dotProduct_comm]
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm v
  unfold matOpNorm
  nlinarith [norm_nonneg u]

/-! ### Multipliers -/

lemma mult_apply {g : Site → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ z, ‖g z‖ ≤ C) (v : Hil M) (a : Site × Fin M) :
    (siteMultiplier M g v : Site × Fin M → ℂ) a = g a.1 * (v : Site × Fin M → ℂ) a := by
  have h : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖g z‖ ≤ C := ⟨C, hC, hg⟩
  simp only [siteMultiplier, h, dite_true]
  rfl

lemma mult_combo {g₁ g₂ : Site → ℂ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hg₁ : ∀ z, ‖g₁ z‖ ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hg₂ : ∀ z, ‖g₂ z‖ ≤ C₂) (c : ℂ) :
    siteMultiplier M (fun z => g₁ z + c * g₂ z) = siteMultiplier M g₁ + c • siteMultiplier M g₂ := by
  have hb : ∀ z, ‖g₁ z + c * g₂ z‖ ≤ C₁ + ‖c‖ * C₂ := fun z => (norm_add_le _ _).trans
    (add_le_add (hg₁ z) (by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hg₂ z) (norm_nonneg _)))
  ext v a
  rw [add_apply, smul_apply, mult_apply (by positivity) hb]
  change _ = (siteMultiplier M g₁ v : Site × Fin M → ℂ) a + c * (siteMultiplier M g₂ v : Site × Fin M → ℂ) a
  rw [mult_apply hC₁ hg₁, mult_apply hC₂ hg₂]
  ring

lemma norm_mult_sub_le {g₁ g₂ : Site → ℂ} {C₂ ε : ℝ} (hC₂ : 0 ≤ C₂)
    (hg₂ : ∀ z, ‖g₂ z‖ ≤ C₂) (hε : 0 < ε) (hd : ∀ z, ‖g₁ z - g₂ z‖ ≤ ε) (v : Hil M) :
    ‖siteMultiplier M g₁ v - siteMultiplier M g₂ v‖ ≤ ε * ‖v‖ := by
  set h : Site → ℂ := fun z => ((ε⁻¹ : ℝ) : ℂ) * (g₁ z - g₂ z) with hh
  have hh1 : ∀ z, ‖h z‖ ≤ 1 := by
    intro z
    rw [hh, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_of_pos hε]
    calc ε⁻¹ * ‖g₁ z - g₂ z‖ ≤ ε⁻¹ * ε := mul_le_mul_of_nonneg_left (hd z) (by positivity)
      _ = 1 := inv_mul_cancel₀ hε.ne'
  have hg : (fun z => g₂ z + (ε : ℂ) * h z) = g₁ := by
    have hε' : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
    ext z
    rw [hh]
    push_cast
    field_simp
    ring
  have key := mult_combo (M := M) hC₂ hg₂ zero_le_one hh1 (ε : ℂ)
  rw [hg] at key
  rw [key, add_apply, smul_apply, add_sub_cancel_left, norm_smul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε]
  exact mul_le_mul_of_nonneg_left (QD.Lib.DistanceMultiplier.norm_siteMultiplier_le hh1 v) hε.le

/-! ### Forms of `T` and `Υ` -/

variable {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma inner_sandwich_eq (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) {χ₁ : ℝ → ℝ}
    (hχ₁ : Continuous χ₁) {C : ℝ} (hC : ∀ θ, |χ₁ θ| ≤ C) (E₁ δ₁ τ : ℝ) (m : Hil M →L[ℂ] Hil M) (F₂ : ℝ → ℂ)
    (ψ₁ ψ₂ : Hil M) :
    ⟪ψ₁, (Φ (filterFn χ₁ E₁ δ₁) ∘L evol Φ (-τ) ∘L m ∘L evol Φ τ ∘L Φ F₂) ψ₂⟫_ℂ =
      ⟪evol Φ τ (Φ (filterFn χ₁ E₁ δ₁) ψ₁), m (evol Φ τ (Φ F₂ ψ₂))⟫_ℂ := by
  simp only [ContinuousLinearMap.comp_apply]
  have h1 : ∀ w, ⟪ψ₁, Φ (filterFn χ₁ E₁ δ₁) w⟫_ℂ = ⟪Φ (filterFn χ₁ E₁ δ₁) ψ₁, w⟫_ℂ := fun w => by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_filter hΦ hχ₁ hC E₁ δ₁]
  have h2 : ∀ φ w, ⟪φ, evol Φ (-τ) w⟫_ℂ = ⟪evol Φ τ φ, w⟫_ℂ := fun φ w => by
    rw [← ContinuousLinearMap.adjoint_inner_left, QD.Lib.CalcEvol.adjoint_evol hAlg hΦ (-τ), neg_neg]
  rw [h1, h2]

lemma inner_upsilon_eq (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus A Φ) (χ₁ χ₂ : ℝ → ℝ)
    (E δ r : ℝ) (q : R3) (t : ℝ) (ψ₁ ψ₂ : Hil M) :
    ⟪ψ₁, upsilonOp Φ χ₁ χ₂ E δ r q t ψ₂⟫_ℂ =
      (δ : ℂ)⁻¹ * ⟪evol Φ (r ^ 2 * t) (Φ (filterFn χ₁ E δ) ψ₁),
        phaseMultiplier M q r (evol Φ (r ^ 2 * t) (Φ (filterFn χ₂ E δ) ψ₂))⟫_ℂ := by
  unfold upsilonOp
  rw [smul_apply, inner_smul_right]
  congr 1
  simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_adjoint,
    ← ContinuousLinearMap.adjoint_inner_left, QD.Lib.CalcEvol.adjoint_evol hAlg hΦ (-(r ^ 2 * t)), neg_neg]

/-! ### Spectral masses on the resolvent event -/

lemma form_le_of_resGood {a b K Csupp : ℝ} {r : ℕ} {H : Mat M} (hres : ResGood a b K Csupp M r H)
    (hΦ : IsBorelCalculus (hamOp H).closure Φ) {x : Site} (hx : Site.norm x ≤ Csupp * r)
    (u : EuclideanSpace ℂ (Fin M)) (hu : ‖u‖ = 1) {c η : ℝ} (hc : c ∈ Set.Icc a b) (hη : 0 < η)
    (hηh : η ≤ Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))) :
    ‖⟪vecAt x u.ofLp, Φ (resFn ((c : ℂ) + (η : ℂ) * I)) (vecAt x u.ofLp)⟫_ℂ‖ ≤ K := by
  rw [← bilin_siteBlock]
  have h := bilin_le_matOpNorm (siteBlock M (Φ (resFn ((c : ℂ) + (η : ℂ) * I))) x x) u u
  rw [hu, mul_one, mul_one] at h
  exact h.trans (hres Φ hΦ x hx c hc η hη hηh)

lemma measure_Icc_le_of_form {ψ : Hil M}
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (hμ : ∀ g : ℝ → ℂ, Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) → ⟪ψ, Φ g ψ⟫_ℂ = ∫ s, g s ∂μ)
    {a b K η : ℝ} (hη : 0 < η) (hK : ∀ c ∈ Set.Icc a b, ‖⟪ψ, Φ (resFn ((c : ℂ) + (η : ℂ) * I)) ψ⟫_ℂ‖ ≤ K)
    {α β : ℝ} (hα : a ≤ α) (hαβ : α ≤ β) (hβ : β + 2 * η ≤ b) :
    μ (Set.Icc α β) ≤ ENNReal.ofReal (K * (β - α + 2 * η)) := by
  refine measure_Icc_le_of_lor hη hα hαβ hβ fun c hc => ?_
  have hform := hμ _ (measurable_resFn ((c : ℂ) + (η : ℂ) * I)) ⟨η⁻¹, norm_resFn_le hη⟩
  rw [← im_inner_res_eq hη hform]
  exact (Complex.im_le_norm _).trans (hK c hc)

end QD.Blocks
