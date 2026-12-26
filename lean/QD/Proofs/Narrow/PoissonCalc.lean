module

public import QD.Proofs.Narrow.Lorentz
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Proposition 21.4, Step 1: the Poisson average as a function of the operator

Source: ("the integral is the convolution of `χ₂(θ)e^{-ir²δtθ}` with the Poisson kernel of width
`η/δ`, evaluated at `(H - E)/δ`"). For a bounded measurable `k`, the function
`K̃(λ) = π⁻¹ ∫ (1 + u²)⁻¹ k((λ - E₀)/δ + (η/δ)u) du` satisfies `⟪φ, K̃(A)ψ⟫ = (δ/π) ∫ k(p) ⟪φ, Im G(E₀ + δp + iη)ψ⟫ dp`: the kernel
`(δ/π) k(p) η/((λ - E₀ - δp)² + η²)` integrates in `p` to `K̃(λ)`, and at fixed `p` it is `Im G` (spectral Fubini,
`integral_inner_kernel`).
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

open UnboundedSpectral.BorelCalculusMeasures (bounded_inv_sub)

namespace QD.Narrow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The change of variables `p = θ₀ + cu`. -/
lemma integral_affine {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (F : ℝ → V) (θ₀ : ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ p, F p = c • ∫ u, F (θ₀ + c * u) := by
  have h1 := Measure.integral_comp_mul_left (fun y => F (θ₀ + y)) c
  have h2 : ∫ y, F (θ₀ + y) = ∫ y, F y := integral_add_left_eq_self F θ₀
  rw [h2] at h1
  rw [h1, abs_of_pos (inv_pos.2 hc), smul_smul, mul_inv_cancel₀ hc.ne', one_smul]

lemma measurable_resFn (z : ℂ) : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ :=
  (Complex.measurable_ofReal.sub_const z).inv

/-- `η/((λ - a)² + η²) = (2i)⁻¹((λ - a - iη)⁻¹ - (λ - a + iη)⁻¹)`. -/
lemma lorK_eq (a : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) :
    lorK a η s = (2 * I)⁻¹ * (((s : ℂ) - ((a : ℂ) + (η : ℂ) * I))⁻¹ - ((s : ℂ) - ((a : ℂ) - (η : ℂ) * I))⁻¹) := by
  have h1 : ((s : ℂ) - ((a : ℂ) + (η : ℂ) * I)) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith only [this, hη]
  have h2 : ((s : ℂ) - ((a : ℂ) - (η : ℂ) * I)) ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this
    linarith only [this, hη]
  have hd : ((s - a) ^ 2 + η ^ 2 : ℝ) ≠ 0 := by positivity
  have hprod : ((s : ℂ) - ((a : ℂ) + (η : ℂ) * I)) * ((s : ℂ) - ((a : ℂ) - (η : ℂ) * I)) =
      (((s - a) ^ 2 + η ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [inv_sub_inv h1 h2, hprod, lorK]
  have hI : (2 * I) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  have hd' : (((s - a) ^ 2 + η ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hd
  rw [eq_inv_mul_iff_mul_eq₀ hI]
  push_cast
  field_simp
  ring

lemma lorK_nonneg (a : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) : 0 ≤ η / ((s - a) ^ 2 + η ^ 2) := by positivity

lemma lorK_le (a : ℝ) {η : ℝ} (hη : 0 < η) (s : ℝ) : η / ((s - a) ^ 2 + η ^ 2) ≤ η⁻¹ := by
  rw [div_le_iff₀ (by positivity)]
  have : η⁻¹ * η ^ 2 = η := by field_simp
  nlinarith only [this, sq_nonneg (s - a), inv_pos.2 hη]

variable (hΦ : IsBorelCalculus A Φ)
include hΦ

/-- The calculus at the Lorentz kernel is `Im G`. -/
lemma calc_lorK (a : ℝ) {η : ℝ} (hη : 0 < η) : Φ (lorK a η) = imRes Φ a η := by
  have hp : ((a : ℂ) + (η : ℂ) * I).im ≠ 0 := by simp [hη.ne']
  have hm : ((a : ℂ) - (η : ℂ) * I).im ≠ 0 := by simp [hη.ne']
  have e : lorK a η = (2 * I)⁻¹ • ((fun s : ℝ => ((s : ℂ) - ((a : ℂ) + (η : ℂ) * I))⁻¹) -
      fun s : ℝ => ((s : ℂ) - ((a : ℂ) - (η : ℂ) * I))⁻¹) := by
    funext s
    rw [lorK_eq a hη s]
    rfl
  rw [e, calc_smul hΦ ((measurable_resFn _).sub (measurable_resFn _))
    (by obtain ⟨C, hC⟩ := bounded_inv_sub hp; obtain ⟨C', hC'⟩ := bounded_inv_sub hm
        exact ⟨C + C', fun s => (norm_sub_le _ _).trans (add_le_add (hC s) (hC' s))⟩),
    calc_sub hΦ (measurable_resFn _) (bounded_inv_sub hp) (measurable_resFn _) (bounded_inv_sub hm)]
  rfl

/-- **The Poisson average through the calculus** (proof of Proposition 21.4). -/
lemma inner_poisson {k : ℝ → ℂ} (hk : Measurable k) {B : ℝ} (hB : ∀ p, ‖k p‖ ≤ B) {E₀ δ η : ℝ} (hδ : 0 < δ)
    (hη : 0 < η) (φ ψ : E) :
    Integrable (fun p => k p * ⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ) ∧
      ⟪φ, Φ (fun s => (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u)) ψ⟫_ℂ =
        ((δ / Real.pi : ℝ) : ℂ) * ∫ p, k p * ⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hπ := Real.pi_pos
  set c : ℂ := ((δ / Real.pi : ℝ) : ℂ) with hc
  have hc0 : c ≠ 0 := by rw [hc]; exact_mod_cast (div_pos hδ hπ).ne'
  set κ : ℝ → ℝ → ℂ := fun p s => c * k p * lorK (E₀ + δ * p) η s with hκ
  -- the real Lorentz weight in `p`
  set G : ℝ → ℝ → ℝ := fun s p => δ / Real.pi * B * (η / ((s - (E₀ + δ * p)) ^ 2 + η ^ 2)) with hG
  have hGeq : ∀ s p, G s p = δ * B / (Real.pi * η) *
      (1 + ((δ / η) * p - (s - E₀) / η) ^ 2)⁻¹ := by
    intro s p
    rw [hG]
    field_simp
    ring
  have hGi : ∀ s, Integrable (G s) := by
    intro s
    have h := ((integrable_inv_one_add_sq.comp_sub_right ((s - E₀) / η)).comp_mul_left'
      (div_pos hδ hη).ne').const_mul (δ * B / (Real.pi * η))
    refine h.congr (ae_of_all _ fun p => ?_)
    rw [hGeq]
  have hGint : ∀ s, ∫ p, G s p = B := by
    intro s
    rw [integral_affine (G s) ((s - E₀) / δ) (div_pos hη hδ)]
    have e : ∀ u, G s ((s - E₀) / δ + η / δ * u) = δ / Real.pi * B * η⁻¹ * (1 + u ^ 2)⁻¹ := by
      intro u
      rw [hG]
      field_simp
      ring
    simp only [e]
    rw [integral_const_mul, integral_univ_inv_one_add_sq, smul_eq_mul]
    field_simp
  have hκb : ∀ p s, ‖κ p s‖ ≤ G s p := by
    intro p s
    rw [hκ, hG, norm_mul, norm_mul, hc, lorK, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hδ hπ).le, Real.norm_of_nonneg (lorK_nonneg _ hη s)]
    have := lorK_nonneg (E₀ + δ * p) hη s
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB p) (div_pos hδ hπ).le) this
  have hκm : Measurable (uncurry κ) := by
    have hl : Measurable fun q : ℝ × ℝ => lorK (E₀ + δ * q.1) η q.2 := by
      unfold lorK
      exact Complex.measurable_ofReal.comp (by fun_prop)
    exact (measurable_const.mul (hk.comp measurable_fst)).mul hl
  have hκC : ∀ p s, ‖κ p s‖ ≤ δ / Real.pi * B * η⁻¹ := by
    intro p s
    refine (hκb p s).trans ?_
    rw [hG]
    exact mul_le_mul_of_nonneg_left (lorK_le _ hη s) (by positivity)
  have hκi : ∀ s, Integrable fun p => κ p s := fun s =>
    (hGi s).mono' ((hκm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
      (ae_of_all _ fun p => hκb p s)
  have hκC' : ∀ s, ∫ p, ‖κ p s‖ ≤ B := fun s =>
    (integral_mono (hκi s).norm (hGi s) fun p => hκb p s).trans_eq (hGint s)
  -- the integral of the kernel in `p`
  have hint : ∀ s, ∫ p, κ p s = (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u) := by
    intro s
    rw [integral_affine (fun p => κ p s) ((s - E₀) / δ) (div_pos hη hδ), ← integral_smul, ← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    simp only [hκ, hc, lorK, Complex.real_smul]
    have e1 : s - (E₀ + δ * ((s - E₀) / δ + η / δ * u)) = -(η * u) := by field_simp; ring
    have hu : (1 + u ^ 2 : ℝ) ≠ 0 := by positivity
    have e2 : η / ((-(η * u)) ^ 2 + η ^ 2) = η⁻¹ * (1 + u ^ 2)⁻¹ := by
      rw [show (-(η * u)) ^ 2 + η ^ 2 = η ^ 2 * (1 + u ^ 2) by ring]
      field_simp
    have e3 : (η / δ) * (δ / Real.pi * (η⁻¹ * (1 + u ^ 2)⁻¹)) = Real.pi⁻¹ * (1 + u ^ 2)⁻¹ := by
      field_simp
    rw [e1, e2]
    calc ((η / δ : ℝ) : ℂ) * (((δ / Real.pi : ℝ) : ℂ) * k ((s - E₀) / δ + η / δ * u) * ((η⁻¹ * (1 + u ^ 2)⁻¹ : ℝ) : ℂ))
        = (((η / δ) * (δ / Real.pi * (η⁻¹ * (1 + u ^ 2)⁻¹)) : ℝ) : ℂ) * k ((s - E₀) / δ + η / δ * u) := by
          push_cast
          ring
      _ = _ := by
          rw [e3]
          push_cast
          ring
  -- the calculus at the kernel
  have hcalc : ∀ p, Φ (κ p) = (c * k p) • imRes Φ (E₀ + δ * p) η := by
    intro p
    have e : κ p = (c * k p) • lorK (E₀ + δ * p) η := by
      funext s
      simp [hκ, mul_assoc]
    have hlm : Measurable (lorK (E₀ + δ * p) η) := by
      unfold lorK
      exact Complex.measurable_ofReal.comp (by fun_prop)
    have hlb : ∃ C : ℝ, ∀ s, ‖lorK (E₀ + δ * p) η s‖ ≤ C := ⟨η⁻¹, fun s => by
      rw [lorK, Complex.norm_real, Real.norm_of_nonneg (lorK_nonneg _ hη s)]
      exact lorK_le _ hη s⟩
    rw [e, calc_smul hΦ hlm hlb, calc_lorK hΦ _ hη]
  obtain ⟨hI, hE⟩ := integral_inner_kernel hΦ hκm hκC hκi hκC' φ ψ
  have hform : ∀ p, ⟪φ, Φ (κ p) ψ⟫_ℂ = c * (k p * ⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ) := by
    intro p
    rw [hcalc p, FunLike.coe_smul, Pi.smul_apply, inner_smul_right, mul_assoc]
  simp only [hform] at hI hE
  refine ⟨?_, ?_⟩
  · have h := hI.const_mul c⁻¹
    refine h.congr (ae_of_all _ fun p => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hc0, one_mul]
  · rw [← funext hint, ← hE, integral_const_mul]

end QD.Narrow
