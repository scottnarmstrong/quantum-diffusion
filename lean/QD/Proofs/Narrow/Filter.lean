module

public import QD.Proofs.Narrow.Pairing
public import QD.Defs.Observables.Position

/-!
# Proposition 21.4: the filtered operator as a pairing of two filtered vectors

proof of Proposition 21.4 ("The scalar phase cancels from the pairing"). With `F_i(λ) = χ_i((λ - E₀)/δ)` and `s = r²t`,
`⟪φ, F₁(A) e^{isA} m e^{-isA} F₂(A) ψ⟫ = ⟪K₁(A)φ, m K₂(A)ψ⟫` for `K_i(λ) = k_i((λ - E₀)/δ)`, `k_i(θ) = e^{-isδθ}χ_i(θ)`: the
factors `e^{∓isE₀}` cancel.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

open QD.Lib.CalcAdjoint (adjoint_calc)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The phased test `k(θ) = e^{-iaθ}χ(θ)`, with `a = r²δt`. -/
noncomputable def phased (χ : ℝ → ℝ) (a : ℝ) (θ : ℝ) : ℂ :=
  cexp (-(I * ((a * θ : ℝ) : ℂ))) * (χ θ : ℂ)

lemma norm_cexp_neg_I_mul (x : ℝ) : ‖cexp (-(I * (x : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

lemma norm_phased (χ : ℝ → ℝ) (a θ : ℝ) : ‖phased χ a θ‖ = |χ θ| := by
  rw [phased, norm_mul, norm_cexp_neg_I_mul, one_mul, Complex.norm_real, Real.norm_eq_abs]

lemma continuous_phased {χ : ℝ → ℝ} (hχ : Continuous χ) (a : ℝ) : Continuous (phased χ a) := by
  unfold phased
  fun_prop

lemma measurable_filterFn {χ : ℝ → ℝ} (hχ : Continuous χ) (E₀ δ : ℝ) : Measurable (filterFn χ E₀ δ) := by
  unfold filterFn
  exact Complex.measurable_ofReal.comp (hχ.measurable.comp (by fun_prop))

lemma measurable_evolFn (s : ℝ) : Measurable fun x : ℝ => cexp (-(I * (s : ℂ) * (x : ℂ))) := by
  fun_prop

lemma norm_evolFn (s x : ℝ) : ‖cexp (-(I * (s : ℂ) * (x : ℂ)))‖ = 1 := by
  rw [Complex.norm_exp]
  simp

variable (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt)
include hΦ hM

/-- **The phase cancels** (proof of Proposition 21.4). -/
lemma inner_filtered_eq {χ₁ χ₂ : ℝ → ℝ} (hχ₁ : Continuous χ₁) (hχ₂ : Continuous χ₂) {B : ℝ}
    (hB₁ : ∀ x, |χ₁ x| ≤ B) (hB₂ : ∀ x, |χ₂ x| ≤ B) {E₀ δ : ℝ} (hδ : 0 < δ) (s : ℝ) (m : E →L[ℂ] E) (φ ψ : E) :
    ⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-s) ∘L m ∘L evol Φ s ∘L Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ =
      ⟪Φ (fun x => phased χ₁ (s * δ) ((x - E₀) / δ)) φ, m (Φ (fun x => phased χ₂ (s * δ) ((x - E₀) / δ)) ψ)⟫_ℂ := by
  set c : ℂ := cexp (-(I * (s : ℂ) * (E₀ : ℂ))) with hc
  have hcc : conj c * c = 1 := by
    rw [hc, ← Complex.exp_conj, ← Complex.exp_add]
    simp
  set K₁ : ℝ → ℂ := fun x => phased χ₁ (s * δ) ((x - E₀) / δ)
  set K₂ : ℝ → ℂ := fun x => phased χ₂ (s * δ) ((x - E₀) / δ)
  have hFm : ∀ {χ : ℝ → ℝ}, Continuous χ → Measurable fun x => phased χ (s * δ) ((x - E₀) / δ) := fun hχ =>
    (continuous_phased hχ _).measurable.comp (by fun_prop)
  have hFb : ∀ {χ : ℝ → ℝ}, (∀ x, |χ x| ≤ B) → ∃ C : ℝ, ∀ x, ‖phased χ (s * δ) ((x - E₀) / δ)‖ ≤ C :=
    fun hb => ⟨B, fun x => (norm_phased _ _ _).trans_le (hb _)⟩
  have hfb : ∀ {χ : ℝ → ℝ}, (∀ x, |χ x| ≤ B) → ∃ C : ℝ, ∀ x, ‖filterFn χ E₀ δ x‖ ≤ C := fun hb =>
    ⟨B, fun x => by rw [filterFn, Complex.norm_real, Real.norm_eq_abs]; exact hb _⟩
  have heb : ∀ s' : ℝ, ∃ C : ℝ, ∀ x : ℝ, ‖cexp (-(I * (s' : ℂ) * (x : ℂ)))‖ ≤ C := fun s' =>
    ⟨1, fun x => (norm_evolFn s' x).le⟩
  have hphase : ∀ (χ : ℝ → ℝ) (x : ℝ),
      cexp (-(I * (s : ℂ) * (x : ℂ))) * filterFn χ E₀ δ x = c * phased χ (s * δ) ((x - E₀) / δ) := by
    intro χ x
    have hδ' : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
    rw [hc, phased, filterFn, ← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    field_simp
    ring
  -- the right factor
  have hR : evol Φ s (Φ (filterFn χ₂ E₀ δ) ψ) = c • Φ K₂ ψ := by
    have h := calc_mul hΦ hM (measurable_evolFn s) (heb s) (measurable_filterFn hχ₂ E₀ δ) (hfb hB₂)
    have e : (fun x : ℝ => cexp (-(I * (s : ℂ) * (x : ℂ)))) * filterFn χ₂ E₀ δ = c • K₂ := by
      funext x
      exact hphase χ₂ x
    rw [e, calc_smul hΦ (hFm hχ₂) (hFb hB₂)] at h
    change (Φ (fun x : ℝ => cexp (-(I * (s : ℂ) * (x : ℂ)))) ∘L Φ (filterFn χ₂ E₀ δ)) ψ = _
    rw [← h]
    rfl
  -- the left factor
  have hL : Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-s) = ContinuousLinearMap.adjoint (c • Φ K₁) := by
    have h := calc_mul hΦ hM (measurable_filterFn hχ₁ E₀ δ) (hfb hB₁) (measurable_evolFn (-s)) (heb (-s))
    have hcK : Measurable (c • K₁) := (hFm hχ₁).const_smul c
    have hcKb : ∃ C : ℝ, ∀ x, ‖(c • K₁) x‖ ≤ C := bdd_smul c (hFb hB₁)
    have e : filterFn χ₁ E₀ δ * (fun x : ℝ => cexp (-(I * ((-s : ℝ) : ℂ) * (x : ℂ)))) =
        fun x => conj ((c • K₁) x) := by
      funext x
      have k := congrArg conj (hphase χ₁ x)
      simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      rw [← k, map_mul, ← Complex.exp_conj, filterFn, Complex.conj_ofReal, mul_comm]
      congr 2
      simp
    rw [e, ← adjoint_calc hΦ hcK hcKb, calc_smul hΦ (hFm hχ₁) (hFb hB₁)] at h
    exact h.symm
  calc ⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-s) ∘L m ∘L evol Φ s ∘L Φ (filterFn χ₂ E₀ δ)) ψ⟫_ℂ
      = ⟪φ, (Φ (filterFn χ₁ E₀ δ) ∘L evol Φ (-s)) (m (evol Φ s (Φ (filterFn χ₂ E₀ δ) ψ)))⟫_ℂ := rfl
    _ = ⟪c • Φ K₁ φ, m (c • Φ K₂ ψ)⟫_ℂ := by
        rw [hL, hR, ContinuousLinearMap.adjoint_inner_right]
        rfl
    _ = (conj c * c) * ⟪Φ K₁ φ, m (Φ K₂ ψ)⟫_ℂ := by
        rw [map_smul, inner_smul_left, inner_smul_right]
        ring
    _ = ⟪Φ K₁ φ, m (Φ K₂ ψ)⟫_ℂ := by rw [hcc, one_mul]

end QD.Narrow
