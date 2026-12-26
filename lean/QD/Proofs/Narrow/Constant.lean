module

public import QD.Proofs.Narrow.Inversion

/-!
# Proposition 21.4, Step 3: the constant test `f ≡ 1`

For `f ≡ 1` the evolutions cancel and the pairing is `⟪φ, (χ₁χ₂)((H - E)/δ)ψ⟫`. One Poisson
average of `χ₁χ₂` at width `η` costs `eδΛ` (the form bound `norm_inner_calc_sq_le`, which needs the quadratic decay of the Poisson
error), and turns the pairing into `(δ/π)∫ χ₁χ₂(p) ⟪φ, Im G(E + δp + iη)ψ⟫ dp`; on `|p| ≤ 1` the form is within `ε₃` of the
constant `c` (the boundary block, by (15.2) and the resolvent identity).
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

lemma conj_phased_mul_self (χ χ' : ℝ → ℝ) (a θ : ℝ) :
    conj (phased χ a θ) * phased χ' a θ = ((χ θ * χ' θ : ℝ) : ℂ) := by
  rw [conj_phased_mul, sub_self, mul_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
  push_cast
  ring

variable (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt)
include hΦ hM

/-- **Step 3** (proof of Proposition 21.4). -/
theorem step3 {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) (hs₁ : tsupport χ₁ ⊆ Set.Ioo (-1) 1)
    {Bχ e Λ : ℝ} (hB₁ : ∀ x, |χ₁ x| ≤ Bχ) (hB₂ : ∀ x, |χ₂ x| ≤ Bχ) (he0 : 0 ≤ e)
    {E₀ δ η ε₃ : ℝ} (hδ : 0 < δ) (hη : 0 < η)
    (he : ∀ θ, ‖((χ₁ θ * χ₂ θ : ℝ) : ℂ) - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ •
      ((χ₁ (θ + η / δ * u) * χ₂ (θ + η / δ * u) : ℝ) : ℂ)‖ ≤ e / (1 + θ ^ 2))
    (s : ℝ) (φ ψ : E) (hφ : lor Φ E₀ δ φ ≤ Λ) (hψ : lor Φ E₀ δ ψ ≤ Λ) (c : ℂ)
    (hres : ∀ p : ℝ, |p| ≤ 1 → ‖⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ - c‖ ≤ ε₃) :
    ‖⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-s) ∘L ContinuousLinearMap.id ℂ E ∘L evol Φ s ∘L
        Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ - ((δ / Real.pi : ℝ) : ℂ) * (((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c)‖ ≤
      δ * (e * Λ) + δ / Real.pi * ((∫ θ, |χ₁ θ * χ₂ θ|) * ε₃) := by
  set k : ℝ → ℂ := fun θ => ((χ₁ θ * χ₂ θ : ℝ) : ℂ) with hk
  have hkc : Continuous k := Complex.continuous_ofReal.comp (hχ₁.mul hχ₂)
  have hkm : Measurable k := hkc.measurable
  have hkB : ∀ p, ‖k p‖ ≤ Bχ * Bχ := fun p => by
    rw [hk, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB₁ p) (hB₂ p) (abs_nonneg _) ((abs_nonneg _).trans (hB₁ p))
  have hΛ : 0 ≤ Λ := (lor_nonneg hΦ hM hδ φ).trans hφ
  -- the phases cancel and the pairing is a form of `k((A - E₀)/δ)`
  have hF := inner_filtered_eq hΦ hM hχ₁ hχ₂ hB₁ hB₂ (E₀ := E₀) hδ s (ContinuousLinearMap.id ℂ E) φ ψ
  set K₁ : ℝ → ℂ := fun x => phased χ₁ (s * δ) ((x - E₀) / δ) with hK₁
  set K₂ : ℝ → ℂ := fun x => phased χ₂ (s * δ) ((x - E₀) / δ) with hK₂
  have hK₁m : Measurable K₁ := ((continuous_phased hχ₁ _).comp (by fun_prop)).measurable
  have hK₂m : Measurable K₂ := ((continuous_phased hχ₂ _).comp (by fun_prop)).measurable
  have hK₁b : ∃ C : ℝ, ∀ x, ‖K₁ x‖ ≤ C := ⟨Bχ, fun x => (norm_phased _ _ _).trans_le (hB₁ _)⟩
  have hK₂b : ∃ C : ℝ, ∀ x, ‖K₂ x‖ ≤ C := ⟨Bχ, fun x => (norm_phased _ _ _).trans_le (hB₂ _)⟩
  have hprod : ⟪Φ K₁ φ, ContinuousLinearMap.id ℂ E (Φ K₂ ψ)⟫_ℂ = ⟪φ, Φ (fun x => k ((x - E₀) / δ)) ψ⟫_ℂ := by
    rw [ContinuousLinearMap.id_apply, ← ContinuousLinearMap.adjoint_inner_right]
    have h := adjoint_calc_comp hΦ hM hK₁m hK₁b hK₂m hK₂b
    have h' : (fun x => conj (K₁ x) * K₂ x) = fun x => k ((x - E₀) / δ) := by
      funext x
      rw [hK₁, hK₂, conj_phased_mul_self]
    rw [h'] at h
    rw [← h]
    rfl
  rw [hF, hprod]
  -- the Poisson split
  have hkm' : Measurable fun x => k ((x - E₀) / δ) := hkm.comp (by fun_prop)
  have hkb' : ∃ C : ℝ, ∀ x, ‖k ((x - E₀) / δ)‖ ≤ C := ⟨Bχ * Bχ, fun x => hkB _⟩
  have hsplit := calc_sub hΦ hkm' hkb' (measurable_pav hkm E₀ δ η) ⟨Bχ * Bχ, norm_pav_le hkB E₀ δ η⟩
  have hdiff : ⟪φ, Φ (fun x => k ((x - E₀) / δ)) ψ⟫_ℂ =
      ⟪φ, Φ ((fun x => k ((x - E₀) / δ)) - pav k E₀ δ η) ψ⟫_ℂ + ⟪φ, Φ (pav k E₀ δ η) ψ⟫_ℂ := by
    rw [hsplit, sub_apply, inner_sub_right]
    ring
  -- the Poisson error
  have h1 : ‖⟪φ, Φ ((fun x => k ((x - E₀) / δ)) - pav k E₀ δ η) ψ⟫_ℂ‖ ≤ δ * (e * Λ) := by
    have hb : ∀ x, ‖((fun x => k ((x - E₀) / δ)) - pav k E₀ δ η) x‖ ≤ e * (1 + ((x - E₀) / δ) ^ 2)⁻¹ := by
      intro x
      have h := he ((x - E₀) / δ)
      rw [div_eq_mul_inv] at h
      exact h
    have h := norm_inner_calc_sq_le hΦ hM (hkm'.sub (measurable_pav hkm E₀ δ η)) he0 hδ hb φ ψ
    have hl := mul_le_mul hφ hψ (lor_nonneg hΦ hM hδ ψ) hΛ
    have h2 : ‖⟪φ, Φ ((fun x => k ((x - E₀) / δ)) - pav k E₀ δ η) ψ⟫_ℂ‖ ^ 2 ≤ (δ * (e * Λ)) ^ 2 := by
      refine h.trans ?_
      have : (δ * (e * Λ)) ^ 2 = e ^ 2 * δ ^ 2 * (Λ * Λ) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hl (by positivity)
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  -- the averaged form
  obtain ⟨hint, hP⟩ := inner_poisson hΦ hkm hkB (E₀ := E₀) hδ hη φ ψ
  have hpav : Φ (pav k E₀ δ η) = Φ (fun s => (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u)) :=
    rfl
  have hkint : Integrable k :=
    hkc.integrable_of_hasCompactSupport ((hasCompactSupport_of_tsupport hs₁).mul_right.comp_left Complex.ofReal_zero)
  have hint2 : (∫ p, k p * ⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ) - ((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c =
      ∫ p, k p * (⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ - c) := by
    have hkc' : ((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c = ∫ p, k p * c := by
      rw [integral_mul_const]
      congr 1
      exact integral_ofReal.symm
    rw [hkc', ← integral_sub hint (hkint.mul_const c)]
    congr 1
    funext p
    ring
  have h3 : ‖∫ p, k p * (⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ - c)‖ ≤ (∫ θ, |χ₁ θ * χ₂ θ|) * ε₃ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hkint.norm.mul_const ε₃ |>.congr
      (ae_of_all _ fun p => by simp only [hk, Complex.norm_real, Real.norm_eq_abs])) (ae_of_all _ fun p => ?_)
    change ‖k p * (⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ - c)‖ ≤ |χ₁ p * χ₂ p| * ε₃
    have hkp : ‖k p‖ = |χ₁ p * χ₂ p| := by rw [hk, Complex.norm_real, Real.norm_eq_abs]
    rw [norm_mul, hkp]
    by_cases hp : |p| ≤ 1
    · exact mul_le_mul_of_nonneg_left (hres p hp) (abs_nonneg _)
    · push Not at hp
      rw [eq_zero_of_one_le_abs hs₁ hp.le, zero_mul, abs_zero, zero_mul, zero_mul]
  rw [hdiff, hpav, hP]
  have e2 : ⟪φ, Φ ((fun x => k ((x - E₀) / δ)) - pav k E₀ δ η) ψ⟫_ℂ +
      ((δ / Real.pi : ℝ) : ℂ) * (∫ p, k p * ⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ) -
      ((δ / Real.pi : ℝ) : ℂ) * (((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c) =
      ⟪φ, Φ ((fun x => k ((x - E₀) / δ)) - pav k E₀ δ η) ψ⟫_ℂ +
      ((δ / Real.pi : ℝ) : ℂ) * ((∫ p, k p * ⟪φ, imRes Φ (E₀ + δ * p) η ψ⟫_ℂ) -
        ((∫ θ, χ₁ θ * χ₂ θ : ℝ) : ℂ) * c) := by ring
  rw [e2, hint2]
  refine (norm_add_le _ _).trans (add_le_add h1 ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_pos hδ Real.pi_pos).le]
  exact mul_le_mul_of_nonneg_left h3 (div_pos hδ Real.pi_pos).le

end QD.Narrow
