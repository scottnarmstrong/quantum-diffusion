module

public import QD.Proofs.Narrow.Fourier
public import QD.Proofs.Narrow.Swap
public import QD.Proofs.Narrow.Constant

/-!
# Proposition 21.4, Steps 1–2 with `𝒟_M`

`step12` gives the form of the filtered block as the `ω`-integral of Lemma 21.2 with `𝒟_{M,J}` and the damping
`e^{-2r²η|t - ω/(r²δ)|}`. Here the pairing is split off (`pair_fourierR`), the damping is dropped and `𝒟_{M,J}` is replaced by
`𝒟_M` (`norm_integral_damped_sub_le`); the integrability of the target's integrand comes from Lemma 21.2 at `𝒟_M` with the
pairing `1` on `ℂ¹` (dividing by the damping).
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function QD.Lib.FourierProfile
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix

namespace QD.Narrow

open QD.Lib.HeatFlowBasics (abs_heatFlow_le heatFlow_one)
open QD.Lib.FourierParseval (integral_conj_fhat_mul)

/-- The damped integrand of Lemma 21.2 with the pairing `1` on `ℂ¹`, as a product. -/
lemma integrable_damped (hInv : QD.M16Inversion.Stmt) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : D.PosSemidef) (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {r η δ : ℝ} (hr : 0 < r)
    (hη : 0 < η) (hδ : 0 < δ) (t : ℝ) (u : R3) :
    Integrable fun s : ℝ => ((Real.exp (-(2 * r ^ 2 * η * |t - s / (r ^ 2 * δ)|)) *
      heatFlow D f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s) := by
  obtain ⟨-, hR, -⟩ := hInv D hD f hf hfc r η hr hη u 1 (vecTest χ₂ fun _ => 1) (vecTest χ₁ fun _ => 1)
    (contDiff_vecTest hχ₂ _) (hasCompactSupport_vecTest hs₂ _) (contDiff_vecTest hχ₁ _) (hasCompactSupport_vecTest hs₁ _)
    1 δ t hδ
  refine hR.congr (Filter.Eventually.of_forall fun s => ?_)
  simp only
  rw [pair_fourierR]
  simp [dotProduct]

/-- The target's integrand `conj(χ̂₁) χ̂₂ u_f` with `𝒟_M` is integrable. -/
lemma integrable_target (hInv : QD.M16Inversion.Stmt) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) (D : Matrix (Fin 3) (Fin 3) ℝ)
    (hD : D.PosSemidef) (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hf1 : ∀ y, |f y| ≤ 1)
    {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ) (t : ℝ) (u : R3) :
    Integrable fun s : ℝ => star (fhat χ₁ s) * fhat χ₂ s * ((heatFlow D f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) := by
  have hI := integrable_damped hInv hχ₁ hχ₂ hs₁ hs₂ D hD f hf hfc hr one_pos hδ t u
  have he : Continuous fun s : ℝ => Real.exp (-(2 * r ^ 2 * 1 * |t - s / (r ^ 2 * δ)|)) := by fun_prop
  have hm := aestronglyMeasurable_of_mul he (fun s => (Real.exp_pos _).ne')
    (F := fun s => ((heatFlow D f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s))
    (hI.aestronglyMeasurable.congr (Filter.Eventually.of_forall fun s => by push_cast; ring))
  refine integrable_of_le_mul (fun s => norm_fhat_le' χ₁ s) (integrable_fhat hχ₂ (hasCompactSupport_of_tsupport hs₂))
    (fun s => abs_heatFlow_le D hf1 _ u) ?_
  exact hm.congr (Filter.Eventually.of_forall fun s => by ring)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- **Steps 1–2 with `𝒟_M`** (proof of Proposition 21.4): the form of the filtered block is
`(δ/2π²) ∫ conj(χ̂₁)χ̂₂ u_f^{𝒟_M} · ⟨v, T w⟩` up
to the errors of `step12` and of dropping the damping and replacing `𝒟_{M,J}` by `𝒟_M`. -/
theorem form12 (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt) (hInv : QD.M16Inversion.Stmt)
    {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {Bχ e Λ : ℝ}
    (hB₁ : ∀ x, |χ₁ x| ≤ Bχ) (hB₂ : ∀ x, |χ₂ x| ≤ Bχ) (he0 : 0 ≤ e)
    {E₀ δ η r t J ν₁ ε εD : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hr : 0 < r) (hε : 0 ≤ ε)
    (he₁ : ∀ θ, ‖phased χ₁ (r ^ 2 * t * δ) θ -
      (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ₁ (r ^ 2 * t * δ) (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (he₂ : ∀ θ, ‖phased χ₂ (r ^ 2 * t * δ) θ -
      (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ₂ (r ^ 2 * t * δ) (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (m : E →L[ℂ] E) (hm : ∀ v, ‖m v‖ ≤ ‖v‖) (φ ψ : E) (hφ : lor Φ E₀ δ φ ≤ Λ) (hψ : lor Φ E₀ δ ψ ≤ Λ)
    (DJ DM : Matrix (Fin 3) (Fin 3) ℝ) (hDJ : DJ.PosSemidef) (hDM : DM.PosSemidef) (f : R3 → ℝ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hf1 : ∀ y, |f y| ≤ 1)
    (hD : ∀ s, 0 ≤ s → ∀ u, |heatFlow DJ f s u - heatFlow DM f s u| ≤ εD)
    (u : R3) {n : ℕ} (v w : Fin n → ℂ) (Tm : Matrix (Fin n) (Fin n) ℂ)
    (h2 : 2 * r ^ 2 * δ ≤ J ^ ν₁) (hl : J ^ (-ν₁) ≤ r ^ 2 * η) (hu : r ^ 2 * η ≤ J ^ ν₁)
    (hrow : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E₀ z₁ z₂ →
      ‖⟪φ, res Φ z₂ (m (res Φ z₁ ψ))⟫_ℂ - (r : ℂ) ^ 2 * rowSolutionPair DJ r z₁ z₂ f u * (star v ⬝ᵥ (Tm *ᵥ w))‖ ≤
        r ^ 2 * ε) :
    ‖⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-(r ^ 2 * t)) ∘L m ∘L evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ -
        ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (∫ s, star (fhat χ₁ s) * fhat χ₂ s *
          ((heatFlow DM f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ)) * (star v ⬝ᵥ (Tm *ᵥ w))‖ ≤
      δ * Λ * (e * (4 * Bχ + e)) + δ / Real.pi * (δ / Real.pi * ((∫ p, |χ₁ p|) * ((∫ p, |χ₂ p|) * (r ^ 2 * ε)))) +
      δ / (2 * Real.pi ^ 2) * (‖star v ⬝ᵥ (Tm *ᵥ w)‖ * ((∫ p, |χ₁ p|) *
        (2 * r ^ 2 * η * (|t| * ∫ s, ‖fhat χ₂ s‖) + 2 * r ^ 2 * η * (r ^ 2 * δ)⁻¹ * (∫ s, |s| * ‖fhat χ₂ s‖) +
          εD * ∫ s, ‖fhat χ₂ s‖))) := by
  have hc₂ := hasCompactSupport_of_tsupport hs₂
  obtain ⟨-, h12⟩ := step12 hΦ hM hInv hχ₁ hχ₂ hs₁ hs₂ hB₁ hB₂ he0 hδ hη hr hε he₁ he₂ m hm φ ψ hφ hψ DJ hDJ f hf hfc
    u v w Tm h2 hl hu hrow
  have hℓ : 0 < r ^ 2 * δ := by positivity
  have hR : (∫ ϖ : ℝ, ((Real.exp (-(2 * r ^ 2 * η * |t - ϖ / (r ^ 2 * δ)|)) *
        heatFlow DJ f |t - ϖ / (r ^ 2 * δ)| u : ℝ) : ℂ) *
        (star (fourierR (vecTest χ₁ v) ϖ) ⬝ᵥ (Tm *ᵥ fourierR (vecTest χ₂ w) ϖ))) =
      (∫ s : ℝ, ((Real.exp (-(2 * r ^ 2 * η * |t - s / (r ^ 2 * δ)|)) *
        heatFlow DJ f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s)) *
        (star v ⬝ᵥ (Tm *ᵥ w)) := by
    rw [← integral_mul_const]
    congr 1
    funext s
    rw [pair_fourierR]
    ring
  have hG : (∫ s, star (fhat χ₁ s) * fhat χ₂ s * ((heatFlow DM f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ)) =
      ∫ s, ((heatFlow DM f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s) := by
    congr 1
    funext s
    ring
  have hGi : Integrable fun s => ((heatFlow DM f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s) :=
    (integrable_target hInv hχ₁ hχ₂ hs₁ hs₂ DM hDM f hf hfc hf1 hr hδ t u).congr
      (Filter.Eventually.of_forall fun s => by ring)
  have hsw := norm_integral_damped_sub_le (F₁ := fhat χ₁) (F₂ := fhat χ₂) (K := ∫ p, |χ₁ p|) (a := 2 * r ^ 2 * η)
    (t := t) (εD := εD) (fun s => norm_fhat_le' χ₁ s) (by positivity) hℓ
    (u₁ := fun s => heatFlow DJ f |t - s / (r ^ 2 * δ)| u) (u₂ := fun s => heatFlow DM f |t - s / (r ^ 2 * δ)| u)
    (fun s => abs_heatFlow_le DJ hf1 _ u) (fun s => hD _ (abs_nonneg _) u) (integrable_fhat hχ₂ hc₂)
    (integrable_moment_fhat hχ₂ hc₂) (integrable_damped hInv hχ₁ hχ₂ hs₁ hs₂ DJ hDJ f hf hfc hr hη hδ t u) hGi
  set k : ℂ := ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) with hk
  have hkn : ‖k‖ = δ / (2 * Real.pi ^ 2) := by
    rw [hk, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (k * ∫ ϖ : ℝ, ((Real.exp (-(2 * r ^ 2 * η * |t - ϖ / (r ^ 2 * δ)|)) *
        heatFlow DJ f |t - ϖ / (r ^ 2 * δ)| u : ℝ) : ℂ) *
        (star (fourierR (vecTest χ₁ v) ϖ) ⬝ᵥ (Tm *ᵥ fourierR (vecTest χ₂ w) ϖ))) _).trans (add_le_add h12 ?_)
  rw [hR, hG]
  generalize (∫ s : ℝ, ((Real.exp (-(2 * r ^ 2 * η * |t - s / (r ^ 2 * δ)|)) *
    heatFlow DJ f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s)) = X at hsw ⊢
  generalize (∫ s, ((heatFlow DM f |t - s / (r ^ 2 * δ)| u : ℝ) : ℂ) * (star (fhat χ₁ s) * fhat χ₂ s)) = Y at hsw ⊢
  rw [show k * (X * (star v ⬝ᵥ (Tm *ᵥ w))) - k * Y * (star v ⬝ᵥ (Tm *ᵥ w)) =
    k * ((star v ⬝ᵥ (Tm *ᵥ w)) * (X - Y)) by ring, norm_mul, norm_mul, hkn]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsw (norm_nonneg _)) (by positivity)

/-- **Step 3 in the target's form** (proof of Proposition 21.4): for `f ≡ 1` the `ω`-integral is `2π∫χ₁χ₂` (`heatFlow D 1 = 1`,
Parseval),
so `step3` is the bound. -/
theorem form3 (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁)
    (hχ₂ : ContDiff ℝ ∞ χ₂) (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {Bχ e Λ : ℝ}
    (hB₁ : ∀ x, |χ₁ x| ≤ Bχ) (hB₂ : ∀ x, |χ₂ x| ≤ Bχ) (he0 : 0 ≤ e) {E₀ δ η ε₃ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (he : ∀ θ, ‖((χ₁ θ * χ₂ θ : ℝ) : ℂ) - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ •
      ((χ₁ (θ + η / δ * u) * χ₂ (θ + η / δ * u) : ℝ) : ℂ)‖ ≤ e / (1 + θ ^ 2))
    (s : ℝ) (φ ψ : E) (hφ : lor Φ E₀ δ φ ≤ Λ) (hψ : lor Φ E₀ δ ψ ≤ Λ) (D : Matrix (Fin 3) (Fin 3) ℝ) (u : R3) (t ℓ : ℝ)
    (c : ℂ) (hres : ∀ p : ℝ, |p| ≤ 1 → ‖⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ - c‖ ≤ ε₃) :
    Integrable (fun x => star (fhat χ₁ x) * fhat χ₂ x * ((heatFlow D (fun _ => 1) |t - x / ℓ| u : ℝ) : ℂ)) ∧
    ‖⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-s) ∘L ContinuousLinearMap.id ℂ E ∘L evol Φ s ∘L
        Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ - ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * (∫ x, star (fhat χ₁ x) * fhat χ₂ x *
          ((heatFlow D (fun _ => 1) |t - x / ℓ| u : ℝ) : ℂ)) * c‖ ≤
      δ * (e * Λ) + δ / Real.pi * ((∫ θ, |χ₁ θ * χ₂ θ|) * ε₃) := by
  have hc₁ := hasCompactSupport_of_tsupport hs₁
  have hc₂ := hasCompactSupport_of_tsupport hs₂
  have hg : (fun x => star (fhat χ₁ x) * fhat χ₂ x * ((heatFlow D (fun _ => 1) |t - x / ℓ| u : ℝ) : ℂ)) =
      fun x => star (fhat χ₁ x) * fhat χ₂ x := by
    funext x
    rw [heatFlow_one, Complex.ofReal_one, mul_one]
  rw [hg]
  refine ⟨?_, ?_⟩
  · refine (integrable_fhat hχ₂ hc₂).bdd_mul (c := ∫ θ, |χ₁ θ|)
      (integrable_fhat hχ₁ hc₁).aestronglyMeasurable.star (Filter.Eventually.of_forall fun x => ?_)
    rw [norm_star]
    exact norm_fhat_le' χ₁ x
  · have h3 := step3 hΦ hM hχ₁.continuous hχ₂.continuous hs₁ hB₁ hB₂ he0 hδ hη he s φ ψ hφ hψ c hres
    rw [integral_conj_fhat_mul hχ₁ hc₁ hχ₂ hc₂]
    have e1 : ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ((2 * Real.pi * ∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c =
        ((δ / Real.pi : ℝ) : ℂ) * (((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c) := by
      have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      push_cast
      field_simp
    rw [e1]
    exact h3

end QD.Narrow
