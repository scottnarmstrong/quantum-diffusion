module

public import QD.Proofs.Narrow.Rows
public import QD.Statements.M17.M16Inversion

/-!
# Proposition 21.4, Steps 1–2 combined: the block as the `ω`-integral of Lemma 21.2

proof of Proposition 21.4. The pairing of the filtered vectors (`inner_filtered_eq`) is approximated by the pairing of
the Poisson averages (`norm_pair_sub_le`), which is the double integral of the four resolvent pairs (`pair_pav_eq`); each pair
is approximated by `r²Ψ_f c` (Proposition 18.2, as the hypothesis `hrow`), the approximated double integral is the
`(θ, θ')`-integral of Lemma 21.2 with `w₂ = χ₁v`, `w₁ = χ₂w`, `T` the block, and that lemma turns it into the
`ω`-integral `(δ/2π²) ∫ e^{-2r²η|t - ω/(r²δ)|} h_f(|t - ω/(r²δ)|) conj(χ̂₁v)ᵀ T χ̂₂w dω`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate ContDiff Matrix

namespace QD.Narrow

/-- **Comparison of iterated integrals**: the pointwise error `G₁(p')G₂(p)ε` integrates to `ε ∫G₁ ∫G₂`. -/
lemma norm_iter_sub_le {g₁ g₂ : ℝ → ℂ} {G₁ G₂ : ℝ → ℝ} (hG₁ : Integrable G₁) (hG₂ : Integrable G₂)
    {Q : ℝ → ℝ → ℂ} {Ψ : ℝ × ℝ → ℂ} {ε : ℝ}
    (hQ : ∀ p', Integrable fun p => g₂ p * Q p' p)
    (hA : Integrable fun p' => g₁ p' * ∫ p, g₂ p * Q p' p)
    (hL : Integrable (fun z : ℝ × ℝ => g₁ z.2 * g₂ z.1 * Ψ z) (volume.prod volume))
    (hpt : ∀ p p', ‖g₁ p' * g₂ p * Q p' p - g₁ p' * g₂ p * Ψ (p, p')‖ ≤ G₁ p' * G₂ p * ε) :
    ‖(∫ p', g₁ p' * ∫ p, g₂ p * Q p' p) - ∫ z, g₁ z.2 * g₂ z.1 * Ψ z ∂(volume.prod volume)‖ ≤
      (∫ p, G₁ p) * ((∫ p, G₂ p) * ε) := by
  rw [integral_prod_symm _ hL]
  have hin : ∀ᵐ p' ∂volume, ‖g₁ p' * (∫ p, g₂ p * Q p' p) - ∫ p, g₁ p' * g₂ p * Ψ (p, p')‖ ≤
      G₁ p' * ((∫ p, G₂ p) * ε) := by
    filter_upwards [hL.prod_left_ae] with p' hp'
    have h3 : g₁ p' * (∫ p, g₂ p * Q p' p) - ∫ p, g₁ p' * g₂ p * Ψ (p, p') =
        ∫ p, (g₁ p' * (g₂ p * Q p' p) - g₁ p' * g₂ p * Ψ (p, p')) := by
      rw [integral_sub ((hQ p').const_mul _) hp', integral_const_mul]
    have h : ∫ p, ‖g₁ p' * (g₂ p * Q p' p) - g₁ p' * g₂ p * Ψ (p, p')‖ ≤ ∫ p, G₁ p' * G₂ p * ε :=
      integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) ((hG₂.const_mul _).mul_const _)
        (ae_of_all _ fun p => by simpa only [mul_assoc] using hpt p p')
    rw [integral_mul_const, integral_const_mul] at h
    refine (le_of_eq (congrArg norm h3)).trans ((norm_integral_le_integral_norm _).trans ?_)
    linarith only [h]
  have hB : Integrable fun p' => ∫ p, g₁ p' * g₂ p * Ψ (p, p') := hL.integral_prod_right
  rw [← integral_sub hA hB]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono_ae (hA.sub hB).norm (hG₁.mul_const ((∫ p, G₂ p) * ε)) (hin.mono fun p' h => by simpa only [Pi.sub_apply] using h)).trans ?_
  rw [integral_mul_const]

/-- A function with closed support in `(-1, 1)` vanishes off it. -/
lemma eq_zero_of_one_le_abs {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Set.Ioo (-1) 1) {p : ℝ} (hp : 1 ≤ |p|) : χ p = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => ?_
  have h' := hs h
  rw [Set.mem_Ioo] at h'
  have : |p| < 1 := abs_lt.2 h'
  linarith only [this, hp]

lemma hasCompactSupport_of_tsupport {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Set.Ioo (-1) 1) : HasCompactSupport χ :=
  isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hs.trans Set.Ioo_subset_Icc_self)

lemma integrable_abs_of_tsupport {χ : ℝ → ℝ} (hχ : Continuous χ) (hs : tsupport χ ⊆ Set.Ioo (-1) 1) :
    Integrable fun p => |χ p| :=
  (hχ.integrable_of_hasCompactSupport (hasCompactSupport_of_tsupport hs)).abs

lemma phased_eq_zero {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Set.Ioo (-1) 1) (a : ℝ) {p : ℝ} (hp : 1 < |p|) :
    phased χ a p = 0 := by
  rw [phased, eq_zero_of_one_le_abs hs hp.le, Complex.ofReal_zero, mul_zero]

/-- The vector test `θ ↦ χ(θ)v`. -/
noncomputable def vecTest {m : ℕ} (χ : ℝ → ℝ) (v : Fin m → ℂ) (θ : ℝ) : Fin m → ℂ :=
  (χ θ : ℂ) • v

lemma contDiff_vecTest {m : ℕ} {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (v : Fin m → ℂ) : ContDiff ℝ ∞ (vecTest χ v) :=
  (Complex.ofRealCLM.contDiff.comp hχ).smul contDiff_const

lemma hasCompactSupport_vecTest {m : ℕ} {χ : ℝ → ℝ} (hs : tsupport χ ⊆ Set.Ioo (-1) 1) (v : Fin m → ℂ) :
    HasCompactSupport (vecTest χ v) := by
  have h : HasCompactSupport fun θ => (χ θ : ℂ) := (hasCompactSupport_of_tsupport hs).comp_left Complex.ofReal_zero
  exact h.smul_right

lemma pair_vecTest {m : ℕ} (χ₁ χ₂ : ℝ → ℝ) (v w : Fin m → ℂ) (T : Matrix (Fin m) (Fin m) ℂ) (θ θ' : ℝ) :
    star (vecTest χ₁ v θ') ⬝ᵥ (T *ᵥ vecTest χ₂ w θ) = (χ₁ θ' : ℂ) * (χ₂ θ : ℂ) * (star v ⬝ᵥ (T *ᵥ w)) := by
  simp only [vecTest, star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

lemma conj_phased_mul (χ χ' : ℝ → ℝ) (a θ θ' : ℝ) :
    conj (phased χ a θ') * phased χ' a θ = cexp (I * ((a * (θ' - θ) : ℝ) : ℂ)) * ((χ θ' : ℂ) * (χ' θ : ℂ)) := by
  rw [phased, phased, map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  have e : cexp (conj (-(I * ((a * θ' : ℝ) : ℂ)))) * cexp (-(I * ((a * θ : ℝ) : ℂ))) =
      cexp (I * ((a * (θ' - θ) : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  rw [← e]
  ring

variable (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt)
include hΦ hM

/-- **Steps 1–2** (proof of Proposition 21.4): the form of the filtered block is the `ω`-integral of Lemma 21.2, up to the
Poisson
error and the integrated error of the four pairs. -/
theorem step12 (hInv : QD.M16Inversion.Stmt) {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : ContDiff ℝ ∞ χ₁) (hχ₂ : ContDiff ℝ ∞ χ₂)
    (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1) (hs₂ : tsupport χ₂ ⊆ Set.Ioo (-1) 1) {Bχ e Λ : ℝ}
    (hB₁ : ∀ x, |χ₁ x| ≤ Bχ) (hB₂ : ∀ x, |χ₂ x| ≤ Bχ) (he0 : 0 ≤ e)
    {E₀ δ η r t J ν₁ ε : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hr : 0 < r) (hε : 0 ≤ ε)
    (he₁ : ∀ θ, ‖phased χ₁ (r ^ 2 * t * δ) θ -
      (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ₁ (r ^ 2 * t * δ) (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (he₂ : ∀ θ, ‖phased χ₂ (r ^ 2 * t * δ) θ -
      (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • phased χ₂ (r ^ 2 * t * δ) (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (m : E →L[ℂ] E) (hm : ∀ v, ‖m v‖ ≤ ‖v‖) (φ ψ : E) (hφ : lor Φ E₀ δ φ ≤ Λ) (hψ : lor Φ E₀ δ ψ ≤ Λ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) (hD : D.PosSemidef) (f : R3 → ℝ) (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (u : R3) {n : ℕ} (v w : Fin n → ℂ) (Tm : Matrix (Fin n) (Fin n) ℂ)
    (h2 : 2 * r ^ 2 * δ ≤ J ^ ν₁) (hl : J ^ (-ν₁) ≤ r ^ 2 * η) (hu : r ^ 2 * η ≤ J ^ ν₁)
    (hrow : ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E₀ z₁ z₂ →
      ‖⟪φ, res Φ z₂ (m (res Φ z₁ ψ))⟫_ℂ - (r : ℂ) ^ 2 * rowSolutionPair D r z₁ z₂ f u * (star v ⬝ᵥ (Tm *ᵥ w))‖ ≤
        r ^ 2 * ε) :
    Integrable (fun ϖ : ℝ => ((Real.exp (-(2 * r ^ 2 * η * |t - ϖ / (r ^ 2 * δ)|)) *
        heatFlow D f |t - ϖ / (r ^ 2 * δ)| u : ℝ) : ℂ) *
        (star (fourierR (vecTest χ₁ v) ϖ) ⬝ᵥ (Tm *ᵥ fourierR (vecTest χ₂ w) ϖ))) ∧
    ‖⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-(r ^ 2 * t)) ∘L m ∘L evol Φ (r ^ 2 * t) ∘L Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ -
        ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ ϖ : ℝ, ((Real.exp (-(2 * r ^ 2 * η * |t - ϖ / (r ^ 2 * δ)|)) *
          heatFlow D f |t - ϖ / (r ^ 2 * δ)| u : ℝ) : ℂ) *
          (star (fourierR (vecTest χ₁ v) ϖ) ⬝ᵥ (Tm *ᵥ fourierR (vecTest χ₂ w) ϖ))‖ ≤
      δ * Λ * (e * (4 * Bχ + e)) +
        δ / Real.pi * (δ / Real.pi * ((∫ p, |χ₁ p|) * ((∫ p, |χ₂ p|) * (r ^ 2 * ε)))) := by
  set a : ℝ := r ^ 2 * t * δ with ha
  set c : ℂ := star v ⬝ᵥ (Tm *ᵥ w) with hc
  set c₀ : ℂ := ((δ / Real.pi : ℝ) : ℂ) with hc₀
  have hc₀0 : c₀ ≠ 0 := by rw [hc₀]; exact_mod_cast (div_pos hδ Real.pi_pos).ne'
  have hχ₁c : Continuous χ₁ := hχ₁.continuous
  have hχ₂c : Continuous χ₂ := hχ₂.continuous
  have hk₁ : Measurable (phased χ₁ a) := (continuous_phased hχ₁c a).measurable
  have hk₂ : Measurable (phased χ₂ a) := (continuous_phased hχ₂c a).measurable
  have hkB₁ : ∀ p, ‖phased χ₁ a p‖ ≤ Bχ := fun p => (norm_phased _ _ _).trans_le (hB₁ p)
  have hkB₂ : ∀ p, ‖phased χ₂ a p‖ ≤ Bχ := fun p => (norm_phased _ _ _).trans_le (hB₂ p)
  -- the phase cancels
  have hF := inner_filtered_eq hΦ hM hχ₁c hχ₂c hB₁ hB₂ (E₀ := E₀) hδ (r ^ 2 * t) m φ ψ
  -- the Poisson approximation
  have h1 := norm_pair_sub_le hΦ hM hk₁ hk₂ hkB₁ hkB₂ (fun p hp => phased_eq_zero hs₁ a hp)
    (fun p hp => phased_eq_zero hs₂ a hp) he0 he₁ he₂ (η := η) hδ m hm φ ψ hφ hψ
  -- the double integral
  obtain ⟨hQ, hA, hE⟩ := pair_pav_eq hΦ hk₁ hk₂ hkB₁ hkB₂ (E₀ := E₀) hδ hη m φ ψ
  set Q : ℝ → ℝ → ℂ := fun p' p => ⟪φ, imRes Φ (E₀ + δ * p') η (m (imRes Φ (E₀ + δ * p) η ψ))⟫_ℂ with hQdef
  -- Lemma 21.2
  have hw₁ := contDiff_vecTest hχ₂ w
  have hw₂ := contDiff_vecTest hχ₁ v
  obtain ⟨hLi, hRi, hEq⟩ := hInv D hD f hf hfc r η hr hη u n (vecTest χ₂ w) (vecTest χ₁ v) hw₁
    (hasCompactSupport_vecTest hs₂ w) hw₂ (hasCompactSupport_vecTest hs₁ v) Tm δ t hδ
  refine ⟨hRi, ?_⟩
  set L : ℝ × ℝ → ℂ := fun p => cexp (I * ((r ^ 2 * δ * t * (p.2 - p.1) : ℝ) : ℂ)) *
    (star (vecTest χ₁ v p.2) ⬝ᵥ (Tm *ᵥ vecTest χ₂ w p.1)) *
    (psiPlus D f r η δ p.1 p.2 u + psiMinus D f r η δ p.1 p.2 u) with hL
  set Ψ : ℝ × ℝ → ℂ := fun z => ((r ^ 2 / 4 : ℝ) : ℂ) * (psiPlus D f r η δ z.1 z.2 u + psiMinus D f r η δ z.1 z.2 u) * c
  have hLΨ : ∀ z : ℝ × ℝ, conj (phased χ₁ a z.2) * phased χ₂ a z.1 * Ψ z = ((r ^ 2 / 4 : ℝ) : ℂ) * L z := by
    intro z
    simp only [Ψ, hL, conj_phased_mul, pair_vecTest, ha]
    rw [← hc]
    have e : r ^ 2 * t * δ * (z.2 - z.1) = r ^ 2 * δ * t * (z.2 - z.1) := by ring
    rw [e]
    ring
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := Measure.volume_eq_prod ℝ ℝ
  rw [hvol] at hLi hEq
  have hLΨi : Integrable (fun z : ℝ × ℝ => conj (phased χ₁ a z.2) * phased χ₂ a z.1 * Ψ z) (volume.prod volume) :=
    (hLi.const_mul ((r ^ 2 / 4 : ℝ) : ℂ)).congr (ae_of_all _ fun z => (hLΨ z).symm)
  -- the integrable `A`
  have hA' : Integrable fun p' => conj (phased χ₁ a p') * ∫ p, phased χ₂ a p * Q p' p := by
    refine (hA.const_mul c₀⁻¹).congr (ae_of_all _ fun p' => ?_)
    simp only [Q]
    rw [← hc₀]
    field_simp
  -- the pointwise error
  have hpt : ∀ p p', ‖conj (phased χ₁ a p') * phased χ₂ a p * Q p' p - conj (phased χ₁ a p') * phased χ₂ a p * Ψ (p, p')‖ ≤
      |χ₁ p'| * |χ₂ p| * (r ^ 2 * ε) := by
    intro p p'
    by_cases hp : |p| ≤ 1
    · by_cases hp' : |p'| ≤ 1
      · rw [← mul_sub, norm_mul, norm_mul, Complex.norm_conj, norm_phased, norm_phased]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact norm_inner_imRes_imRes_sub_le m φ ψ D f u c hδ.le hη h2 hl hu hrow hp hp'
      · push Not at hp'
        simp only [phased_eq_zero hs₁ a hp', map_zero, zero_mul, sub_zero, norm_zero]
        positivity
    · push Not at hp
      simp only [phased_eq_zero hs₂ a hp, mul_zero, zero_mul, sub_zero, norm_zero]
      positivity
  have hG := norm_iter_sub_le (integrable_abs_of_tsupport hχ₁c hs₁) (integrable_abs_of_tsupport hχ₂c hs₂)
    hQ hA' hLΨi hpt
  -- assembling
  have hX₂ : ⟪Φ (pav (phased χ₁ a) E₀ δ η) φ, m (Φ (pav (phased χ₂ a) E₀ δ η) ψ)⟫_ℂ =
      c₀ * (c₀ * ∫ p', conj (phased χ₁ a p') * ∫ p, phased χ₂ a p * Q p' p) := by
    rw [hE, ← hc₀, ← integral_const_mul c₀ (fun p' => conj (phased χ₁ a p') * ∫ p, phased χ₂ a p * Q p' p)]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun p' => ?_)
    simp only [Q]
    ring
  have hmain : c₀ * (c₀ * ∫ z, conj (phased χ₁ a z.2) * phased χ₂ a z.1 * Ψ z ∂(volume.prod volume)) =
      ((δ / (2 * Real.pi ^ 2) : ℝ) : ℂ) * ∫ ϖ : ℝ, ((Real.exp (-(2 * r ^ 2 * η * |t - ϖ / (r ^ 2 * δ)|)) *
          heatFlow D f |t - ϖ / (r ^ 2 * δ)| u : ℝ) : ℂ) *
          (star (fourierR (vecTest χ₁ v) ϖ) ⬝ᵥ (Tm *ᵥ fourierR (vecTest χ₂ w) ϖ)) := by
    rw [← hEq, integral_congr_ae (ae_of_all _ hLΨ), integral_const_mul, hc₀]
    push_cast
    ring
  have hF' : ⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-(r ^ 2 * t)) ∘L m ∘L evol Φ (r ^ 2 * t) ∘L
      Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ = ⟪Φ (fun x => phased χ₁ a ((x - E₀) / δ)) φ,
        m (Φ (fun x => phased χ₂ a ((x - E₀) / δ)) ψ)⟫_ℂ := by
    rw [hF]
  rw [hF', ← hmain]
  have hn : ‖c₀‖ = δ / Real.pi := by
    rw [hc₀, Complex.norm_real, Real.norm_of_nonneg (div_pos hδ Real.pi_pos).le]
  have e : ⟪Φ (fun x => phased χ₁ a ((x - E₀) / δ)) φ, m (Φ (fun x => phased χ₂ a ((x - E₀) / δ)) ψ)⟫_ℂ -
      c₀ * (c₀ * ∫ z, conj (phased χ₁ a z.2) * phased χ₂ a z.1 * Ψ z ∂(volume.prod volume)) =
      (⟪Φ (fun x => phased χ₁ a ((x - E₀) / δ)) φ, m (Φ (fun x => phased χ₂ a ((x - E₀) / δ)) ψ)⟫_ℂ -
        ⟪Φ (pav (phased χ₁ a) E₀ δ η) φ, m (Φ (pav (phased χ₂ a) E₀ δ η) ψ)⟫_ℂ) +
      c₀ * (c₀ * ((∫ p', conj (phased χ₁ a p') * ∫ p, phased χ₂ a p * Q p' p) -
        ∫ z, conj (phased χ₁ a z.2) * phased χ₂ a z.1 * Ψ z ∂(volume.prod volume))) := by
    rw [hX₂]
    ring
  rw [e]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, norm_mul, hn]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity)) (by positivity)

end QD.Narrow
