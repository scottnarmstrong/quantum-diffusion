module

public import QD.Proofs.Wide.PosLaw
public import QD.Proofs.Wide.Blocks
public import QD.Proofs.Wide.Mix
public import QD.Proofs.Wide.Entry

/-!
# Proposition 22.3, Step 4: the characteristic functions of `π_t` and `Π_t` are close

proof of Proposition 22.2. `Z_H charπ_t(q) = ⟨φ_t, 𝗆_q φ_t⟩ = ∑_{k,k'} w_k* (δΥ^{kk'}) w_{k'}` (block expansion); each
block is, entrywise up to `e`, the main term `π⁻¹ e^{iq·x₀/r} ∫ χ_kχ_{k'} g Y`; the main terms sum to
`e^{iq·x₀/r} ⟨χ(H)ψ, g(H) χ(H)ψ⟩ = Z_H charΠ_t(q)` (Proposition 19.3 (a)). Hence
`|charπ_t(q) - charΠ_t(q)| ≤ Z_H⁻¹ (l+2)² e n ∑_k ‖w_k‖²`, `n` the number of orbitals of `𝖢⁺`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace QD.Wide

open QD.Lib.WindowCalc

variable {M : ℕ}

lemma support_of_tsupport {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Set.Ioo (-1) 1) : ∀ θ, χ θ ≠ 0 → θ ∈ Set.Ioo (-1) 1 :=
  fun _ h => hs (subset_tsupport _ h)

/-- **Step 4, deterministic core.** -/
theorem char_bound (hAlg : UnboundedSpectral.BorelCalculusAlgebra.Stmt)
    (hMeas : UnboundedSpectral.BorelCalculusMeasures.Stmt) {H : Mat M} (hH : IsShellSetting H)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus (hamOp H).closure Φ) {x₀ : Site} {l : ℕ}
    {χ : ℝ → ℝ} (hχ : Continuous χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {C : ℝ} (hC : ∀ θ, |χ θ| ≤ C)
    {E δ : ℝ} (hδ : 0 < δ) {ψ : Hil M}
    (hψ : ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k))))
    {Y : ℝ → Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ)
    {D DM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Measurable D) (hpsd : ∀ s, (D s).PosSemidef)
    (hDM : ∀ s ∈ Set.Icc (E - δ) (E + δ), DM s = D s) (r t : ℝ) (q : R3) (hZ : 0 < filterMass Φ χ E δ ψ)
    (hsh : ⟪Φ (filterFn χ E δ) ψ, Φ (fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)) (Φ (filterFn χ E δ) ψ)⟫_ℂ =
      ((δ / Real.pi : ℝ) : ℂ) * ∫ θ, ((‖(χ θ : ℂ)‖ ^ 2 : ℝ) : ℂ) *
        (Real.exp (-(|t| * quadForm (D (E + δ * θ)) q)) : ℂ) *
        (star (shellPoly H x₀ l E δ ψ θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ shellPoly H x₀ l E δ ψ θ)))
    (hint : ∀ k ∈ Finset.range (l + 2), ∀ k' ∈ Finset.range (l + 2), ∀ p p',
      Integrable fun s => mainCoeff χ (fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)) E δ k k' s * Y s p p')
    {e : ℝ} (he : 0 ≤ e)
    (hent : ∀ k < l + 2, ∀ k' < l + 2, ∀ p p',
      ‖QD.Lib.BlockForm.blockMat (shellBall x₀ (l + 1))
          ((δ : ℂ) • upsilonOp Φ (monomialProfile k χ) (monomialProfile k' χ) E δ r q t) p p' -
        (cexp (I * (inner ℝ q (r⁻¹ • Site.toE x₀) : ℂ)) / (Real.pi : ℂ)) *
          ∫ s, mainCoeff χ (fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ)) E δ k k' s * Y s p p'‖ ≤ e) :
    ‖charFun (positionLaw Φ χ E δ r t ψ) q - charFun (mixtureComparison Φ μ χ E δ ψ x₀ DM r t) q‖ ≤
      (filterMass Φ χ E δ ψ)⁻¹ * ((l + 2 : ℕ) ^ 2 * (e * Fintype.card (shellBall x₀ (l + 1) × Fin M) *
        ∑ k ∈ Finset.range (l + 2), ∑ p, ‖shellCoeff H x₀ l E δ ψ k p‖ ^ 2)) := by
  have hs := support_of_tsupport hsupp
  have hCb : ∃ C, ∀ θ, |χ θ| ≤ C := ⟨C, hC⟩
  set g : ℝ → ℂ := fun s => (Real.exp (-(|t| * quadForm (D s) q)) : ℂ) with hg
  set ph : ℂ := cexp (I * (inner ℝ q (r⁻¹ • Site.toE x₀) : ℂ)) / (Real.pi : ℂ) with hph
  set w := shellCoeff H x₀ l E δ ψ with hw
  have hwin : Window (E - δ) (E + δ) (filterFn χ E δ) := QD.Lib.FilterExpansion.window_filterFn hχ hsupp hδ le_rfl le_rfl
  have hπ := charFun_positionLaw χ E δ r t ψ q hZ (Φ := Φ)
  rw [form_expansion hAlg hΦ hH hδ.ne' hwin hψ r q t] at hπ
  have hmix := charFun_mix hMeas hΦ hμ hχ hCb hs hδ hZ x₀ hD hpsd hDM r t q
  have hmain := main_identity (l + 2) w Y χ g hδ ph hint
  have hpoly : ∀ θ, polyVec (l + 2) w θ = shellPoly H x₀ l E δ ψ θ := fun θ => rfl
  simp only [hpoly] at hmain
  have hV : cexp (⟪q, r⁻¹ • Site.toE x₀⟫ * I) * ⟪Φ (filterFn χ E δ) ψ, Φ g (Φ (filterFn χ E δ) ψ)⟫_ℂ =
      ∑ k ∈ Finset.range (l + 2), ∑ k' ∈ Finset.range (l + 2),
        star (w k) ⬝ᵥ ((Matrix.of fun p p' => ph * ∫ s, mainCoeff χ g E δ k k' s * Y s p p') *ᵥ w k') := by
    rw [hmain, hsh, hph]
    have hn : ∀ θ, ((‖(χ θ : ℂ)‖ ^ 2 : ℝ) : ℂ) = ((χ θ ^ 2 : ℝ) : ℂ) := fun θ => by
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [hn]
    rw [mul_comm (⟪q, r⁻¹ • Site.toE x₀⟫ : ℂ) I]
    simp only [hg]
    push_cast
    field_simp
  rw [hπ, hmix, hV, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hZ.le)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hZ.le)
  refine norm_sum_forms_sub_le (l + 2) _ _ he (fun k hk k' hk' p p' => ?_) w
  rw [Matrix.of_apply]
  exact hent k hk k' hk' p p'

end QD.Wide
