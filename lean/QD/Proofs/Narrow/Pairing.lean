module

public import QD.Proofs.Narrow.PoissonCalc

/-!
# Proposition 21.4, Step 1: the pairing of the two filtered vectors and its Poisson approximation

proof of Proposition 21.4. For bounded `k₁, k₂` vanishing outside `[-1, 1]`, let `K_i(λ) = k_i((λ - E₀)/δ)` and `K̃_i` the
Poisson average of width `η/δ` (`pav`). With an operator `m` of norm at most one:
* `norm_pair_sub_le`: `|⟪K₁(A)φ, m K₂(A)ψ⟫ - ⟪K̃₁(A)φ, m K̃₂(A)ψ⟫| ≤ δΛe(4B + e)` when `|k_i - P k_i| ≤ e/(1 + θ²)`, `|k_i| ≤ B` and
  the Lorentz weights of `φ, ψ` are at most `Λ`;
* `pair_pav_eq`: `⟪K̃₁(A)φ, m K̃₂(A)ψ⟫ = (δ/π) ∫ conj k₁(p') (δ/π) ∫ k₂(p) ⟪φ, Im G(z_{p'}) m Im G(z_p) ψ⟫ dp dp'`, with
  `z_p = E₀ + δp + iη`, and the integrability of both integrands.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

open QD.Lib.CalcAdjoint (adjoint_calc)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The Poisson average of width `η/δ` of `k` at `θ = (s - E₀)/δ`. -/
noncomputable def pav (k : ℝ → ℂ) (E₀ δ η : ℝ) (s : ℝ) : ℂ :=
  (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u)

lemma measurable_pav {k : ℝ → ℂ} (hk : Measurable k) (E₀ δ η : ℝ) : Measurable (pav k E₀ δ η) := by
  have h : Measurable (uncurry fun (u s : ℝ) => (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u)) :=
    ((measurable_fst.pow_const 2).const_add 1).inv.smul
      (hk.comp (((measurable_snd.sub_const E₀).div_const δ).add (measurable_fst.const_mul _)))
  unfold pav
  exact (measurable_integral_kernel h).const_smul (Real.pi⁻¹ : ℝ)

lemma norm_pav_le {k : ℝ → ℂ} {B : ℝ} (hB : ∀ p, ‖k p‖ ≤ B) (E₀ δ η s : ℝ) : ‖pav k E₀ δ η s‖ ≤ B := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hπ := Real.pi_pos
  rw [pav, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hπ.le)]
  have h : ‖∫ u : ℝ, (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u)‖ ≤ ∫ u : ℝ, (1 + u ^ 2)⁻¹ * B := by
    refine norm_integral_le_of_norm_le (integrable_inv_one_add_sq.mul_const B) (ae_of_all _ fun u => ?_)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hB _) (by positivity)
  rw [integral_mul_const, integral_univ_inv_one_add_sq] at h
  calc Real.pi⁻¹ * ‖∫ u : ℝ, (1 + u ^ 2)⁻¹ • k ((s - E₀) / δ + η / δ * u)‖ ≤ Real.pi⁻¹ * (Real.pi * B) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.2 hπ.le)
    _ = B := by field_simp

lemma conj_pav (k : ℝ → ℂ) (E₀ δ η s : ℝ) : conj (pav k E₀ δ η s) = pav (fun p => conj (k p)) E₀ δ η s := by
  unfold pav
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

variable (hΦ : IsBorelCalculus A Φ) (hM : BorelCalculusMeasures.Stmt)
include hΦ hM

/-- **The vector bound for a test supported in `[-1, 1]`**: `‖K(A)ψ‖² ≤ 2B²δΛ`. -/
lemma norm_calc_window_sq_le {k : ℝ → ℂ} (hk : Measurable k) {B : ℝ} (hB : ∀ p, ‖k p‖ ≤ B)
    (hsupp : ∀ p, 1 < |p| → k p = 0) {E₀ δ : ℝ} (hδ : 0 < δ) (ψ : E) :
    ‖Φ (fun s => k ((s - E₀) / δ)) ψ‖ ^ 2 ≤ 2 * B ^ 2 * δ * lor Φ E₀ δ ψ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine norm_calc_sq_le hΦ hM (hk.comp (by fun_prop)) ⟨B, fun s => hB _⟩ hδ (fun s => ?_) ψ
  set θ := (s - E₀) / δ
  change ‖k θ‖ ^ 2 ≤ _
  by_cases h : 1 < |θ|
  · rw [hsupp θ h, norm_zero]
    have : 0 ≤ 2 * B ^ 2 * (1 + θ ^ 2)⁻¹ := by positivity
    simpa using this
  · push Not at h
    have hθ : θ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [h, abs_nonneg θ]
    rw [le_mul_inv_iff₀ (by positivity)]
    have k1 := pow_le_pow_left₀ (norm_nonneg _) (hB θ) 2
    nlinarith only [k1, hθ, sq_nonneg ‖k θ‖]

/-- The vector error of the Poisson average: `‖K(A)ψ - K̃(A)ψ‖² ≤ e²δΛ`. -/
lemma norm_calc_sub_pav_sq_le {k : ℝ → ℂ} (hk : Measurable k) {B : ℝ} (hB : ∀ p, ‖k p‖ ≤ B) {e E₀ δ η : ℝ}
    (hδ : 0 < δ) (he : ∀ θ, ‖k θ - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (ψ : E) :
    ‖Φ (fun s => k ((s - E₀) / δ)) ψ - Φ (pav k E₀ δ η) ψ‖ ^ 2 ≤ e ^ 2 * δ * lor Φ E₀ δ ψ := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine norm_sq_calc_sub_le hM hΦ (hk.comp (by fun_prop)) ⟨B, fun s => hB _⟩ (measurable_pav hk E₀ δ η)
    ⟨B, norm_pav_le hB E₀ δ η⟩ hδ (fun s => ?_) ψ
  set θ := (s - E₀) / δ
  have h1 : 1 ≤ 1 + θ ^ 2 := by nlinarith only [sq_nonneg θ]
  have h := he θ
  have hpav : pav k E₀ δ η s = (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k (θ + η / δ * u) := rfl
  rw [hpav]
  calc ‖k θ - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k (θ + η / δ * u)‖ ^ 2 ≤ (e / (1 + θ ^ 2)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = e ^ 2 * (1 + θ ^ 2)⁻¹ * (1 + θ ^ 2)⁻¹ := by field_simp
    _ ≤ e ^ 2 * (1 + θ ^ 2)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ h1) (by positivity)
    _ = e ^ 2 * (1 + θ ^ 2)⁻¹ := mul_one _

omit [CompleteSpace E] hΦ hM in
lemma le_mul_sqrt_of_sq_le {x c D : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (h : x ^ 2 ≤ c ^ 2 * D) : x ≤ c * √D := by
  have hD : c ^ 2 * D = (c * √D) ^ 2 ∨ D < 0 := by
    by_cases hD : 0 ≤ D
    · left
      rw [mul_pow, Real.sq_sqrt hD]
    · right
      exact lt_of_not_ge hD
  rcases hD with hD | hD
  · rw [hD] at h
    exact (pow_le_pow_iff_left₀ hx (by positivity) two_ne_zero).1 h
  · have : c ^ 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c) hD.le
    have hx0 : x = 0 := by nlinarith only [h, this, sq_nonneg x, hx]
    rw [hx0]
    positivity

/-- **The error of the Poisson approximation in the pairing** (proof of Proposition 21.4). -/
lemma norm_pair_sub_le {k₁ k₂ : ℝ → ℂ} (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) {B e Λ E₀ δ η : ℝ}
    (hB₁ : ∀ p, ‖k₁ p‖ ≤ B) (hB₂ : ∀ p, ‖k₂ p‖ ≤ B) (hs₁ : ∀ p, 1 < |p| → k₁ p = 0)
    (hs₂ : ∀ p, 1 < |p| → k₂ p = 0) (he0 : 0 ≤ e)
    (he₁ : ∀ θ, ‖k₁ θ - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k₁ (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (he₂ : ∀ θ, ‖k₂ θ - (Real.pi⁻¹ : ℝ) • ∫ u : ℝ, (1 + u ^ 2)⁻¹ • k₂ (θ + η / δ * u)‖ ≤ e / (1 + θ ^ 2))
    (hδ : 0 < δ) (m : E →L[ℂ] E) (hm : ∀ v, ‖m v‖ ≤ ‖v‖) (φ ψ : E) (hφ : lor Φ E₀ δ φ ≤ Λ)
    (hψ : lor Φ E₀ δ ψ ≤ Λ) :
    ‖⟪Φ (fun s => k₁ ((s - E₀) / δ)) φ, m (Φ (fun s => k₂ ((s - E₀) / δ)) ψ)⟫_ℂ -
      ⟪Φ (pav k₁ E₀ δ η) φ, m (Φ (pav k₂ E₀ δ η) ψ)⟫_ℂ‖ ≤ δ * Λ * (e * (4 * B + e)) := by
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB₁ 0)
  have hΛ : 0 ≤ Λ := (lor_nonneg hΦ hM hδ φ).trans hφ
  set a := Φ (fun s => k₁ ((s - E₀) / δ)) φ
  set a' := Φ (pav k₁ E₀ δ η) φ
  set b := Φ (fun s => k₂ ((s - E₀) / δ)) ψ
  set b' := Φ (pav k₂ E₀ δ η) ψ
  set S := √(δ * Λ) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hSS : S * S = δ * Λ := Real.mul_self_sqrt (mul_nonneg hδ.le hΛ)
  have hlφ := lor_nonneg hΦ hM hδ φ (E₀ := E₀)
  have hlψ := lor_nonneg hΦ hM hδ ψ (E₀ := E₀)
  have ha : ‖a - a'‖ ≤ e * S := by
    refine le_mul_sqrt_of_sq_le (norm_nonneg _) he0 ?_
    refine (norm_calc_sub_pav_sq_le hΦ hM hk₁ hB₁ hδ he₁ φ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ hδ.le) (sq_nonneg e)
  have hb : ‖b - b'‖ ≤ e * S := by
    refine le_mul_sqrt_of_sq_le (norm_nonneg _) he0 ?_
    refine (norm_calc_sub_pav_sq_le hΦ hM hk₂ hB₂ hδ he₂ ψ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ hδ.le) (sq_nonneg e)
  have hbn : ‖b‖ ≤ 2 * B * S := by
    refine le_mul_sqrt_of_sq_le (norm_nonneg _) (by positivity) ?_
    refine (norm_calc_window_sq_le hΦ hM hk₂ hB₂ hs₂ hδ ψ).trans ?_
    have h1 : 2 * B ^ 2 * δ * lor Φ E₀ δ ψ ≤ 2 * B ^ 2 * (δ * Λ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hψ hδ.le) (by positivity)
    nlinarith only [h1, mul_nonneg hδ.le hΛ, sq_nonneg B]
  have han : ‖a‖ ≤ 2 * B * S := by
    refine le_mul_sqrt_of_sq_le (norm_nonneg _) (by positivity) ?_
    refine (norm_calc_window_sq_le hΦ hM hk₁ hB₁ hs₁ hδ φ).trans ?_
    have h1 : 2 * B ^ 2 * δ * lor Φ E₀ δ φ ≤ 2 * B ^ 2 * (δ * Λ) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hφ hδ.le) (by positivity)
    nlinarith only [h1, mul_nonneg hδ.le hΛ, sq_nonneg B]
  have ha' : ‖a'‖ ≤ (2 * B + e) * S := by
    have h := norm_le_norm_add_norm_sub' a' a
    have h2 : ‖a' - a‖ = ‖a - a'‖ := norm_sub_rev _ _
    nlinarith only [h, h2, ha, han]
  have e1 : ⟪a, m b⟫_ℂ - ⟪a', m b'⟫_ℂ = ⟪a - a', m b⟫_ℂ + ⟪a', m (b - b')⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right]
    ring
  have i1 : ‖⟪a - a', m b⟫_ℂ‖ ≤ e * S * (2 * B * S) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul ha ((hm b).trans hbn) (norm_nonneg _) (by positivity))
  have i2 : ‖⟪a', m (b - b')⟫_ℂ‖ ≤ (2 * B + e) * S * (e * S) :=
    (norm_inner_le_norm _ _).trans (mul_le_mul ha' ((hm _).trans hb) (norm_nonneg _) (by positivity))
  rw [e1]
  refine (norm_add_le _ _).trans ((add_le_add i1 i2).trans_eq ?_)
  have : e * S * (2 * B * S) + (2 * B + e) * S * (e * S) = (S * S) * (e * (4 * B + e)) := by ring
  rw [this, hSS]

omit hM in
/-- **The Poisson averages paired** (proof of Proposition 21.4): the double integral of the
four-resolvent forms. -/
lemma pair_pav_eq {k₁ k₂ : ℝ → ℂ} (hk₁ : Measurable k₁) (hk₂ : Measurable k₂) {B E₀ δ η : ℝ}
    (hB₁ : ∀ p, ‖k₁ p‖ ≤ B) (hB₂ : ∀ p, ‖k₂ p‖ ≤ B) (hδ : 0 < δ) (hη : 0 < η) (m : E →L[ℂ] E) (φ ψ : E) :
    (∀ p', Integrable fun p =>
      k₂ p * ⟪φ, imRes Φ (E₀ + δ * p') η (m (imRes Φ (E₀ + δ * p) η ψ))⟫_ℂ) ∧
    Integrable (fun p' => conj (k₁ p') * (((δ / Real.pi : ℝ) : ℂ) *
      ∫ p, k₂ p * ⟪φ, imRes Φ (E₀ + δ * p') η (m (imRes Φ (E₀ + δ * p) η ψ))⟫_ℂ)) ∧
    ⟪Φ (pav k₁ E₀ δ η) φ, m (Φ (pav k₂ E₀ δ η) ψ)⟫_ℂ =
      ((δ / Real.pi : ℝ) : ℂ) * ∫ p', conj (k₁ p') * (((δ / Real.pi : ℝ) : ℂ) *
        ∫ p, k₂ p * ⟪φ, imRes Φ (E₀ + δ * p') η (m (imRes Φ (E₀ + δ * p) η ψ))⟫_ℂ) := by
  set φ' : ℝ → E := fun p' => ContinuousLinearMap.adjoint m (ContinuousLinearMap.adjoint (imRes Φ (E₀ + δ * p') η) φ)
  have hφ' : ∀ p' (v : E), ⟪φ' p', v⟫_ℂ = ⟪φ, imRes Φ (E₀ + δ * p') η (m v)⟫_ℂ := fun p' v => by
    simp only [φ', ContinuousLinearMap.adjoint_inner_left]
  have hin : ∀ p', Integrable (fun p => k₂ p * ⟪φ' p', imRes Φ (E₀ + δ * p) η ψ⟫_ℂ) ∧
      ⟪φ' p', Φ (pav k₂ E₀ δ η) ψ⟫_ℂ =
        ((δ / Real.pi : ℝ) : ℂ) * ∫ p, k₂ p * ⟪φ' p', imRes Φ (E₀ + δ * p) η ψ⟫_ℂ := fun p' =>
    inner_poisson hΦ hk₂ hB₂ hδ hη (φ' p') ψ
  simp only [hφ'] at hin
  have hk₁c : Measurable fun p => conj (k₁ p) := Complex.continuous_conj.measurable.comp hk₁
  have hB₁c : ∀ p, ‖conj (k₁ p)‖ ≤ B := fun p => by rw [Complex.norm_conj]; exact hB₁ p
  obtain ⟨hI, hE⟩ := inner_poisson hΦ hk₁c hB₁c (E₀ := E₀) hδ hη φ (m (Φ (pav k₂ E₀ δ η) ψ))
  have key : ∀ p', ⟪φ, imRes Φ (E₀ + δ * p') η (m (Φ (pav k₂ E₀ δ η) ψ))⟫_ℂ =
      ((δ / Real.pi : ℝ) : ℂ) * ∫ p, k₂ p * ⟪φ, imRes Φ (E₀ + δ * p') η (m (imRes Φ (E₀ + δ * p) η ψ))⟫_ℂ :=
    fun p' => (hin p').2
  simp only [key] at hI hE
  have hadj : ContinuousLinearMap.adjoint (Φ (pav k₁ E₀ δ η)) = Φ (pav (fun p => conj (k₁ p)) E₀ δ η) := by
    rw [adjoint_calc hΦ (measurable_pav hk₁ E₀ δ η) ⟨B, norm_pav_le hB₁ E₀ δ η⟩]
    congr 1
    funext s
    exact conj_pav k₁ E₀ δ η s
  refine ⟨fun p' => (hin p').1, hI, ?_⟩
  rw [← ContinuousLinearMap.adjoint_inner_right, hadj]
  exact hE

end QD.Narrow
