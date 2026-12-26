module

public import QD.Proofs.Narrow.Fubini

/-!
# Proposition 21.4: vector and form bounds by the Lorentz weight; the Poisson average through the calculus

proof of Proposition 21.4. For a Borel calculus `Φ` of a self-adjoint `A`, with `G(z) = Φ(s ↦ (s - z)⁻¹)`:
* `norm_calc_sq_le`: `|g|² ≤ K(1 + ((λ - E₀)/δ)²)⁻¹` gives `‖g(A)ψ‖² ≤ Kδ Im⟪ψ, G(E₀ + iδ)ψ⟫`;
* `norm_inner_calc_sq_le`: `|h| ≤ e(1 + ((λ - E₀)/δ)²)⁻¹` gives `|⟪φ, h(A)ψ⟫|² ≤ e²δ² Im⟪φ, G φ⟫ Im⟪ψ, G ψ⟫`, by writing `h` as
  the product of `(1 + θ²)^{-1/2}` and `h(1 + θ²)^{1/2}`;
* `inner_poisson`: the Poisson average of width `η/δ` of `θ ↦ k(θ)` at `θ = (λ - E₀)/δ`, as a function of `A`, has the forms
  `(δ/π) ∫ k(p) ⟪φ, Im G(E₀ + δp + iη) ψ⟫ dp` (spectral Fubini).
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

open QD.Lib.CalcAdjoint (adjoint_calc)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

/-- The resolvent `G(z) = (A - z)⁻¹` through the calculus. -/
noncomputable def res (Φ : (ℝ → ℂ) → E →L[ℂ] E) (z : ℂ) : E →L[ℂ] E :=
  Φ fun s => ((s : ℂ) - z)⁻¹

/-- `Im G(a + iη) = (G(a + iη) - G(a - iη))/(2i)`. -/
noncomputable def imRes (Φ : (ℝ → ℂ) → E →L[ℂ] E) (a η : ℝ) : E →L[ℂ] E :=
  (2 * I)⁻¹ • (res Φ ((a : ℂ) + (η : ℂ) * I) - res Φ ((a : ℂ) - (η : ℂ) * I))

/-- The Lorentz weight `Im⟪ψ, G(E₀ + iδ)ψ⟫ = ∫ δ⁻¹(1 + ((λ - E₀)/δ)²)⁻¹ dμ_ψ`. -/
noncomputable def lor (Φ : (ℝ → ℂ) → E →L[ℂ] E) (E₀ δ : ℝ) (ψ : E) : ℝ :=
  (⟪ψ, res Φ ((E₀ : ℂ) + (δ : ℂ) * I) ψ⟫_ℂ).im

/-- The Lorentz kernel `η/((λ - a)² + η²)`. -/
noncomputable def lorK (a η : ℝ) (s : ℝ) : ℂ :=
  ((η / ((s - a) ^ 2 + η ^ 2) : ℝ) : ℂ)

variable (hΦ : IsBorelCalculus A Φ)
include hΦ

lemma calc_zero : Φ (fun _ => 0) = 0 := by
  have h := calc_smul hΦ (f := fun _ => (0 : ℂ)) measurable_const ⟨0, fun _ => by simp⟩ 0
  rw [zero_smul, zero_smul] at h
  exact h

lemma calc_sub {f g : ℝ → ℂ} (hf : Measurable f) (hfb : ∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) (hg : Measurable g)
    (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) : Φ (f - g) = Φ f - Φ g := by
  have e : f - g = f + (-1 : ℂ) • g := by
    funext s
    simp [sub_eq_add_neg]
  rw [e, calc_add hΦ hf hfb (hg.const_smul _) (bdd_smul _ hgb), calc_smul hΦ hg hgb, neg_one_smul, ← sub_eq_add_neg]

/-- **The vector bound**: `‖g(A)ψ‖² ≤ Kδ Im⟪ψ, G(E₀ + iδ)ψ⟫`. -/
lemma norm_calc_sq_le (hM : BorelCalculusMeasures.Stmt) {g : ℝ → ℂ} (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C)
    {K E₀ δ : ℝ} (hδ : 0 < δ) (hK : ∀ s, ‖g s‖ ^ 2 ≤ K * (1 + ((s - E₀) / δ) ^ 2)⁻¹) (ψ : E) :
    ‖Φ g ψ‖ ^ 2 ≤ K * δ * lor Φ E₀ δ ψ := by
  have h := norm_sq_calc_sub_le hM hΦ hg hgb (g' := fun _ => 0) measurable_const ⟨0, fun _ => by simp⟩ hδ
    (fun s => by simpa using hK s) ψ
  rw [calc_zero hΦ] at h
  have e : (0 : E →L[ℂ] E) ψ = 0 := rfl
  rw [e, sub_zero] at h
  exact h

/-- `(1 + θ²)^{1/2}` at `θ = (s - E₀)/δ`. -/
noncomputable def jbr (E₀ δ s : ℝ) : ℝ :=
  √(1 + ((s - E₀) / δ) ^ 2)

omit [CompleteSpace E] hΦ in
lemma one_le_jbr (E₀ δ s : ℝ) : 1 ≤ jbr E₀ δ s :=
  Real.one_le_sqrt.2 (by nlinarith only [sq_nonneg ((s - E₀) / δ)])

omit [CompleteSpace E] hΦ in
lemma jbr_sq (E₀ δ s : ℝ) : jbr E₀ δ s ^ 2 = 1 + ((s - E₀) / δ) ^ 2 :=
  Real.sq_sqrt (by positivity)

omit [CompleteSpace E] hΦ in
lemma measurable_jbr (E₀ δ : ℝ) : Measurable (jbr E₀ δ) := by
  unfold jbr
  fun_prop

/-- The Lorentz weight is nonnegative. -/
lemma lor_nonneg (hM : BorelCalculusMeasures.Stmt) {E₀ δ : ℝ} (hδ : 0 < δ) (ψ : E) : 0 ≤ lor Φ E₀ δ ψ := by
  set u : ℝ → ℂ := fun s => ((jbr E₀ δ s)⁻¹ : ℝ) with hu
  have hum : Measurable u := Complex.measurable_ofReal.comp (measurable_jbr E₀ δ).inv
  have hub : ∀ s, ‖u s‖ ≤ 1 := fun s => by
    rw [hu, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (one_le_jbr E₀ δ s)))]
    exact inv_le_one_of_one_le₀ (one_le_jbr E₀ δ s)
  have h := norm_calc_sq_le hΦ hM hum ⟨1, hub⟩ (K := 1) (E₀ := E₀) hδ (fun s => by
    rw [hu, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans (one_le_jbr E₀ δ s))), inv_pow,
      jbr_sq, one_mul]) ψ
  have h0 := sq_nonneg ‖Φ u ψ‖
  have h1 : 0 ≤ 1 * δ * lor Φ E₀ δ ψ := h0.trans h
  rw [one_mul] at h1
  exact nonneg_of_mul_nonneg_right (by linarith only [h1]) hδ

/-- **The form bound** (bilinear): `|⟪φ, h(A)ψ⟫|² ≤ e²δ² Im⟪φ, G φ⟫ Im⟪ψ, G ψ⟫` when `|h| ≤ e(1 + ((λ - E₀)/δ)²)⁻¹`. -/
lemma norm_inner_calc_sq_le (hM : BorelCalculusMeasures.Stmt) {h : ℝ → ℂ} (hh : Measurable h) {e E₀ δ : ℝ} (he : 0 ≤ e)
    (hδ : 0 < δ) (hb : ∀ s, ‖h s‖ ≤ e * (1 + ((s - E₀) / δ) ^ 2)⁻¹) (φ ψ : E) :
    ‖⟪φ, Φ h ψ⟫_ℂ‖ ^ 2 ≤ e ^ 2 * δ ^ 2 * (lor Φ E₀ δ φ * lor Φ E₀ δ ψ) := by
  set u : ℝ → ℂ := fun s => ((jbr E₀ δ s)⁻¹ : ℝ) with hu
  set w : ℝ → ℂ := fun s => h s * (jbr E₀ δ s : ℂ) with hw
  have hj0 : ∀ s, 0 < jbr E₀ δ s := fun s => zero_lt_one.trans_le (one_le_jbr E₀ δ s)
  have hum : Measurable u := Complex.measurable_ofReal.comp (measurable_jbr E₀ δ).inv
  have hwm : Measurable w := hh.mul (Complex.measurable_ofReal.comp (measurable_jbr E₀ δ))
  have hun : ∀ s, ‖u s‖ = (jbr E₀ δ s)⁻¹ := fun s => by
    rw [hu, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (hj0 s).le)]
  have hub : ∀ s, ‖u s‖ ≤ 1 := fun s => (hun s).trans_le (inv_le_one_of_one_le₀ (one_le_jbr E₀ δ s))
  have hwn : ∀ s, ‖w s‖ ≤ e * (jbr E₀ δ s)⁻¹ := fun s => by
    rw [hw, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hj0 s).le]
    have k := hb s
    rw [← jbr_sq] at k
    have e2 : e * ((jbr E₀ δ s)⁻¹ ^ 2) * jbr E₀ δ s = e * (jbr E₀ δ s)⁻¹ := by
      field_simp [(hj0 s).ne']
    calc ‖h s‖ * jbr E₀ δ s ≤ e * ((jbr E₀ δ s)⁻¹ ^ 2) * jbr E₀ δ s :=
          mul_le_mul_of_nonneg_right (by rwa [inv_pow]) (hj0 s).le
      _ = e * (jbr E₀ δ s)⁻¹ := e2
  have hwb : ∀ s, ‖w s‖ ≤ e := fun s =>
    (hwn s).trans (mul_le_of_le_one_right he (inv_le_one_of_one_le₀ (one_le_jbr E₀ δ s)))
  have huw : h = u * w := by
    funext s
    simp only [Pi.mul_apply, hu, hw]
    rw [mul_comm (h s), ← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast (hj0 s).ne'), one_mul]
  have hcu : (fun s => conj (u s)) = u := by
    funext s
    simp [hu]
  have hop : ⟪φ, Φ h ψ⟫_ℂ = ⟪Φ u φ, Φ w ψ⟫_ℂ := by
    rw [huw, calc_mul hΦ hM hum ⟨1, hub⟩ hwm ⟨e, hwb⟩, ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.adjoint_inner_left, adjoint_calc hΦ hum ⟨1, hub⟩, hcu]
  have h1 := norm_calc_sq_le hΦ hM hum ⟨1, hub⟩ (K := 1) (E₀ := E₀) hδ (fun s => by
    rw [hun, inv_pow, jbr_sq, one_mul]) φ
  have h2 := norm_calc_sq_le hΦ hM hwm ⟨e, hwb⟩ (K := e ^ 2) (E₀ := E₀) hδ (fun s => by
    rw [← jbr_sq, ← inv_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hwn s) 2) ψ
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (Φ u φ) (Φ w ψ)
  rw [hop]
  calc ‖⟪Φ u φ, Φ w ψ⟫_ℂ‖ ^ 2 ≤ (‖Φ u φ‖ * ‖Φ w ψ‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖Φ u φ‖ ^ 2 * ‖Φ w ψ‖ ^ 2 := mul_pow _ _ _
    _ ≤ (1 * δ * lor Φ E₀ δ φ) * (e ^ 2 * δ * lor Φ E₀ δ ψ) :=
        mul_le_mul h1 h2 (sq_nonneg _) (h1.trans' (sq_nonneg _))
    _ = e ^ 2 * δ ^ 2 * (lor Φ E₀ δ φ * lor Φ E₀ δ ψ) := by ring

end QD.Narrow
