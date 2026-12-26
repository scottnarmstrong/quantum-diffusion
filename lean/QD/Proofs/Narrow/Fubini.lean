module

public import QD.Proofs.Narrow.Calculus
public import QD.Lib.FormPolar
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Proposition 21.4, Step 1: spectral Fubini and the vector error of an approximation

proof of Proposition 21.4. The Poisson-smoothed filter is an integral over `θ` of imaginary parts of resolvents;
its calculus is the `θ`-integral of their calculi, tested against any two vectors (Fubini against the spectral measure of one
vector, then polarization). An approximation `g̃` of `g` with `|g - g̃|² ≤ K (1 + ((λ - E)/δ)²)⁻¹` gives
`‖g(A)ψ - g̃(A)ψ‖² ≤ K δ Im⟪ψ, (A - E - iδ)⁻¹ψ⟫`.
-/

@[expose] public section

open MeasureTheory Complex UnboundedSpectral Function
open scoped InnerProductSpace ComplexConjugate

namespace QD.Narrow

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →ₗ.[ℂ] E}
  {Φ : (ℝ → ℂ) → E →L[ℂ] E}

variable {k : ℝ → ℝ → ℂ} {C C' : ℝ}

/-- The `p`-integral of a jointly measurable kernel is measurable in `u`. -/
lemma measurable_integral_kernel (hk : Measurable (uncurry k)) : Measurable fun u => ∫ p, k p u :=
  (hk.stronglyMeasurable.integral_prod_left (μ := volume)).measurable

/-- A kernel bounded by `C`, with `∫ ‖k p u‖ dp ≤ C'`, is integrable on `volume × μ` for a finite `μ`. -/
lemma integrable_kernel (hk : Measurable (uncurry k)) (hint : ∀ u, Integrable fun p => k p u)
    (hC' : ∀ u, ∫ p, ‖k p u‖ ≤ C') (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (uncurry k) (volume.prod μ) := by
  rw [integrable_prod_iff' hk.aestronglyMeasurable]
  refine ⟨Filter.Eventually.of_forall hint, Integrable.of_bound ?_ C' (Filter.Eventually.of_forall fun u => ?_)⟩
  · exact (hk.norm.stronglyMeasurable.integral_prod_left' (μ := volume)).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact hC' u

section Kernel

variable (hΦ : IsBorelCalculus A Φ) (hk : Measurable (uncurry k)) (hC : ∀ p u, ‖k p u‖ ≤ C)
  (hint : ∀ u, Integrable fun p => k p u) (hC' : ∀ u, ∫ p, ‖k p u‖ ≤ C')
include hΦ hk hC hint hC'

/-- Spectral Fubini on the diagonal. -/
lemma integral_form_kernel (v : E) :
    Integrable (fun p => ⟪v, Φ (k p) v⟫_ℂ) ∧ ∫ p, ⟪v, Φ (k p) v⟫_ℂ = ⟪v, Φ (fun u => ∫ p, k p u) v⟫_ℂ := by
  obtain ⟨μ, hμ, hcalc⟩ := hΦ.2 v
  have : IsFiniteMeasure μ := hμ.1
  have hprod := integrable_kernel hk hint hC' μ
  have e : (fun p => ⟪v, Φ (k p) v⟫_ℂ) = fun p => ∫ u, k p u ∂μ :=
    funext fun p => hcalc (k p) (hk.comp measurable_prodMk_left) ⟨C, hC p⟩
  rw [e, hcalc _ (measurable_integral_kernel hk)
    ⟨C', fun u => (norm_integral_le_integral_norm _).trans (hC' u)⟩]
  exact ⟨hprod.integral_prod_left, integral_integral_swap hprod⟩

/-- **Spectral Fubini**: `∫ ⟪x, k_p(A) y⟫ dp = ⟪x, (∫ k_p dp)(A) y⟫`. -/
lemma integral_inner_kernel (x y : E) :
    Integrable (fun p => ⟪x, Φ (k p) y⟫_ℂ) ∧ ∫ p, ⟪x, Φ (k p) y⟫_ℂ = ⟪x, Φ (fun u => ∫ p, k p u) y⟫_ℂ := by
  have hd := integral_form_kernel hΦ hk hC hint hC'
  have e : (fun p => ⟪x, Φ (k p) y⟫_ℂ) = fun p =>
      (⟪x + y, Φ (k p) (x + y)⟫_ℂ - ⟪x - y, Φ (k p) (x - y)⟫_ℂ - I * ⟪x + I • y, Φ (k p) (x + I • y)⟫_ℂ +
        I * ⟪x - I • y, Φ (k p) (x - I • y)⟫_ℂ) / 4 :=
    funext fun p => QD.Lib.FormPolar.inner_eq_polar _ x y
  have i1 := ((((hd (x + y)).1.sub (hd (x - y)).1).sub ((hd (x + I • y)).1.const_mul I)).add
    ((hd (x - I • y)).1.const_mul I)).div_const 4
  refine ⟨e ▸ i1, ?_⟩
  rw [e, integral_div,
    integral_add (by exact ((hd (x + y)).1.sub (hd (x - y)).1).sub ((hd (x + I • y)).1.const_mul I))
    (by exact (hd (x - I • y)).1.const_mul I), integral_sub (by exact (hd (x + y)).1.sub (hd (x - y)).1)
    (by exact (hd (x + I • y)).1.const_mul I), integral_sub (hd (x + y)).1 (hd (x - y)).1, integral_const_mul,
    integral_const_mul, (hd _).2, (hd _).2, (hd _).2, (hd _).2]
  exact (QD.Lib.FormPolar.inner_eq_polar _ x y).symm

end Kernel

/-- `Im (s - (E₀ + iδ))⁻¹ = δ⁻¹ (1 + ((s - E₀)/δ)²)⁻¹`. -/
lemma im_inv_sub (s E₀ : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    (((s : ℂ) - ((E₀ : ℂ) + (δ : ℂ) * I))⁻¹).im = δ⁻¹ * (1 + ((s - E₀) / δ) ^ 2)⁻¹ := by
  rw [Complex.inv_im, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
    add_zero, zero_add, mul_one, zero_sub, neg_neg, neg_mul_neg]
  have hq : (s - E₀) * (s - E₀) + δ * δ ≠ 0 := ne_of_gt (by nlinarith only [mul_self_nonneg (s - E₀), mul_pos hδ hδ])
  rw [div_eq_iff hq, div_pow, one_add_div (by positivity), inv_div, mul_div_assoc']
  have h2 : δ ^ 2 + (s - E₀) ^ 2 = (s - E₀) * (s - E₀) + δ * δ := by ring
  rw [h2, div_mul_cancel₀ _ hq, sq, ← mul_assoc, inv_mul_cancel₀ hδ.ne', one_mul]

/-- **The vector error of an approximation** (proof of Proposition 21.4): if
`|g - g̃|² ≤ K (1 + ((λ - E₀)/δ)²)⁻¹` then
`‖g(A)ψ - g̃(A)ψ‖² ≤ K δ Im⟪ψ, (A - E₀ - iδ)⁻¹ψ⟫`. -/
lemma norm_sq_calc_sub_le (hM : BorelCalculusMeasures.Stmt) (hΦ : IsBorelCalculus A Φ) {g g' : ℝ → ℂ}
    (hg : Measurable g) (hgb : ∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) (hg' : Measurable g') (hgb' : ∃ C : ℝ, ∀ s, ‖g' s‖ ≤ C)
    {K E₀ δ : ℝ} (hδ : 0 < δ) (hK : ∀ s, ‖g s - g' s‖ ^ 2 ≤ K * (1 + ((s - E₀) / δ) ^ 2)⁻¹) (ψ : E) :
    ‖Φ g ψ - Φ g' ψ‖ ^ 2 ≤ K * δ * (⟪ψ, Φ (fun s => ((s : ℂ) - ((E₀ : ℂ) + (δ : ℂ) * I))⁻¹) ψ⟫_ℂ).im := by
  obtain ⟨μ, hμ, hcalc⟩ := hΦ.2 ψ
  have : IsFiniteMeasure μ := hμ.1
  set d : ℝ → ℂ := g + (-1 : ℂ) • g' with hd
  have hdm : Measurable d := hg.add (hg'.const_smul _)
  have hdb : ∃ C : ℝ, ∀ s, ‖d s‖ ≤ C := bdd_add hgb (bdd_smul _ hgb')
  have hgd : g = g' + d := by rw [hd]; funext s; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have e1 : Φ g ψ - Φ g' ψ = Φ d ψ := by
    rw [hgd, calc_add hΦ hg' hgb' hdm hdb, add_apply, add_sub_cancel_left]
  have hr : Measurable fun s : ℝ => ((s : ℂ) - ((E₀ : ℂ) + (δ : ℂ) * I))⁻¹ :=
    (Complex.measurable_ofReal.sub_const _).inv
  have hrb : ∃ C : ℝ, ∀ s : ℝ, ‖((s : ℂ) - ((E₀ : ℂ) + (δ : ℂ) * I))⁻¹‖ ≤ C := by
    refine ⟨δ⁻¹, fun s => ?_⟩
    rw [norm_inv]
    refine inv_anti₀ hδ ?_
    have k := Complex.abs_im_le_norm ((s : ℂ) - ((E₀ : ℂ) + (δ : ℂ) * I))
    simp only [Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_re, Complex.I_im] at k
    simpa [abs_of_pos hδ] using k
  have him := integral_im (integrable_of_bdd μ hr hrb)
  simp only [RCLike.im_to_complex] at him
  rw [e1, ((hM E A Φ hΦ).2.2.2 d hdm hdb ψ μ hμ).2.1, hcalc _ hr hrb, ← him]
  have hw : Continuous fun s : ℝ => (1 + ((s - E₀) / δ) ^ 2)⁻¹ :=
    Continuous.inv₀ (by fun_prop) fun s => by positivity
  have hwi : Integrable (fun s : ℝ => K * (1 + ((s - E₀) / δ) ^ 2)⁻¹) μ := by
    refine Integrable.of_bound (by fun_prop) (|K|) (ae_of_all _ fun s => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    refine mul_le_of_le_one_right (abs_nonneg K) (inv_le_one_of_one_le₀ ?_)
    linarith only [sq_nonneg ((s - E₀) / δ)]
  have hdi : Integrable (fun s => ‖d s‖ ^ 2) μ := by
    obtain ⟨C, hC⟩ := hdb
    refine Integrable.of_bound (by fun_prop) (C ^ 2) (ae_of_all _ fun s => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hC s) 2
  refine (integral_mono hdi hwi fun s => ?_).trans_eq ?_
  · have k := hK s
    have e2 : d s = g s - g' s := by rw [hd]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [e2]
    exact k
  · rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun s => ?_)
    simp only
    rw [im_inv_sub s E₀ hδ, ← mul_assoc, mul_assoc K δ, mul_inv_cancel₀ hδ.ne', mul_one]

end QD.Narrow
