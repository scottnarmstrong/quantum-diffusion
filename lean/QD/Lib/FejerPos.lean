module

public import QD.Defs.M8.Weight
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Library: the Fejér average of a positive semidefinite matrix is positive semidefinite (§13.3)

`Ψ̂ = ∫ ρ(u) 𝒮_u^* Ψ 𝒮_u du` with the probability density `ρ = QD.M8.fejerDensity ≥ 0`: the pairing of `Ψ̂` is the average
of the pairings at the rotated vectors (`dot_fejerAverage`), so `Ψ ⪰ 0` gives `Ψ̂ ⪰ 0` (`posSemidef_fejerAverage`); and the
weight `Ψ` of (13.11) is positive semidefinite (`posSemidef_weightMatrix`).

 New: `isHermitian_fejerAverage_of`, `posSemidef_fejerAverage`, `posSemidef_weightMatrix`. For
Lemma 13.8 (proof of Lemma 13.6, 360: `Ψ_Q ⪰ Id`, so the parts of the inserted correction are Hermitian and small).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate
open MeasureTheory Complex

namespace QD.Lib.FejerPos

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The one-dimensional density -/

/-- The one-dimensional density `π⁻¹ (sin t / t)²`. -/
noncomputable def wt (t : ℝ) : ℝ :=
  Real.pi⁻¹ * (Real.sin t / t) ^ 2

lemma integrable_sinc_sq : Integrable fun x : ℝ => Real.sinc x ^ 2 := by
  refine (integrable_inv_one_add_sq.const_mul 2).mono' (Real.continuous_sinc.pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h1 : Real.sinc x ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (Real.abs_sinc_le_one x)
  have h2 : Real.sinc x ^ 2 * x ^ 2 ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [Real.sinc_of_ne_zero hx, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hx)]
      exact Real.sin_sq_le_one x
  linear_combination h1 + h2

lemma wt_ae : wt =ᵐ[volume] fun t => Real.pi⁻¹ * Real.sinc t ^ 2 := by
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with t ht
  rw [wt, Real.sinc_of_ne_zero ht]

lemma integrable_wt : Integrable wt :=
  (integrable_sinc_sq.const_mul _).congr wt_ae.symm

lemma wt_nonneg (t : ℝ) : 0 ≤ wt t :=
  mul_nonneg (inv_nonneg.2 Real.pi_pos.le) (sq_nonneg _)

/-! ### The density on `ℝ³` and the rotations -/

/-- The vector `𝒮_u f`. -/
noncomputable def rot (hTilde : ℝ) (u : Fin 3 → ℝ) (f : Λ × Fin M → ℂ) : Λ × Fin M → ℂ :=
  fun q => M8.fejerPhase hTilde u q.1.1 * f q

lemma norm_fejerPhase (hTilde : ℝ) (u : Fin 3 → ℝ) (x : Fin 3 → ℤ) : ‖M8.fejerPhase hTilde u x‖ = 1 := by
  rw [M8.fejerPhase, mul_comm, norm_exp_ofReal_mul_I]

lemma continuous_fejerPhase (hTilde : ℝ) (x : Fin 3 → ℤ) : Continuous fun u => M8.fejerPhase hTilde u x := by
  unfold M8.fejerPhase
  fun_prop

lemma fejerDensity_eq (u : Fin 3 → ℝ) : M8.fejerDensity u = ∏ i, wt (u i) := by
  simp only [M8.fejerDensity, wt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]

lemma integrable_fejerDensity : Integrable M8.fejerDensity := by
  rw [show M8.fejerDensity = fun u => ∏ i, wt (u i) from funext fejerDensity_eq]
  exact Integrable.fintype_prod (f := fun _ : Fin 3 => wt) fun _ => integrable_wt

lemma fejerDensity_nonneg (u : Fin 3 → ℝ) : 0 ≤ M8.fejerDensity u := by
  rw [fejerDensity_eq]
  exact Finset.prod_nonneg fun i _ => wt_nonneg _

lemma integrable_density_mul {g : (Fin 3 → ℝ) → ℂ} (hg : Continuous g) (B : ℝ) (hB : ∀ u, ‖g u‖ ≤ B) :
    Integrable fun u => (M8.fejerDensity u : ℂ) * g u :=
  integrable_fejerDensity.ofReal.mul_bdd hg.aestronglyMeasurable (Filter.Eventually.of_forall hB)

/-- The pairing of the average is the average of the pairings. -/
lemma dot_fejerAverage (hTilde : ℝ) (Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (f g : Λ × Fin M → ℂ) :
    star f ⬝ᵥ (M8.fejerAverage hTilde Ψ *ᵥ g) =
      ∫ u, (M8.fejerDensity u : ℂ) * (star (rot hTilde u f) ⬝ᵥ (Ψ *ᵥ rot hTilde u g)) := by
  set F : (Λ × Fin M) → (Λ × Fin M) → (Fin 3 → ℝ) → ℂ := fun p q u => (M8.fejerDensity u : ℂ) *
    (conj (M8.fejerPhase hTilde u p.1.1) * Ψ p q * M8.fejerPhase hTilde u q.1.1) with hF
  have hFi : ∀ p q, Integrable (F p q) := by
    intro p q
    refine integrable_density_mul (((continuous_fejerPhase hTilde _).star.mul continuous_const).mul
      (continuous_fejerPhase hTilde _)) ‖Ψ p q‖ fun u => ?_
    rw [norm_mul, norm_mul, RCLike.norm_conj, norm_fejerPhase, norm_fejerPhase, one_mul, mul_one]
  have e : ∀ u, (M8.fejerDensity u : ℂ) * (star (rot hTilde u f) ⬝ᵥ (Ψ *ᵥ rot hTilde u g)) =
      ∑ p, ∑ q, star (f p) * g q * F p q u := by
    intro u
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    simp only [hF, rot, Pi.star_apply, star_mul', RCLike.star_def]
    ring
  simp_rw [e]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => (hFi p q).const_mul _]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun q _ => (hFi p q).const_mul _]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [integral_const_mul]
  change star (f p) * ((∫ u, F p q u) * g q) = _
  ring

/-! ### Positivity -/

/-- The average of a Hermitian matrix is Hermitian. -/
lemma isHermitian_fejerAverage_of (hTilde : ℝ) {Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨ : Ψ.IsHermitian) :
    (M8.fejerAverage hTilde Ψ).IsHermitian := by
  ext p q
  rw [Matrix.conjTranspose_apply, M8.fejerAverage, Matrix.of_apply, Matrix.of_apply, RCLike.star_def, ← integral_conj]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [map_mul, conj_ofReal, RCLike.conj_conj]
  rw [show conj (Ψ q p) = Ψ p q from hΨ.apply p q]
  ring

/-- **`Ψ ⪰ 0` gives `Ψ̂ ⪰ 0`.** -/
lemma posSemidef_fejerAverage (hTilde : ℝ) {Ψ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hΨ : Ψ.PosSemidef) :
    (M8.fejerAverage hTilde Ψ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_fejerAverage_of hTilde hΨ.isHermitian) fun v => ?_
  rw [dot_fejerAverage]
  have e : ∀ u, (M8.fejerDensity u : ℂ) * (star (rot hTilde u v) ⬝ᵥ (Ψ *ᵥ rot hTilde u v)) =
      ((M8.fejerDensity u * (star (rot hTilde u v) ⬝ᵥ (Ψ *ᵥ rot hTilde u v)).re : ℝ) : ℂ) := by
    intro u
    have h := hΨ.dotProduct_mulVec_nonneg (rot hTilde u v)
    rw [ofReal_mul, ← Complex.eq_re_of_ofReal_le (r := 0) (by rwa [ofReal_zero])]
  simp_rw [e]
  rw [integral_complex_ofReal]
  exact Complex.zero_le_real.2 (integral_nonneg fun u => mul_nonneg (fejerDensity_nonneg u)
    (Complex.nonneg_iff.1 (hΨ.dotProduct_mulVec_nonneg _)).1)

/-- The weight `Ψ` of (13.11) is positive semidefinite. -/
lemma posSemidef_weightMatrix (P : Finset ℕ) (K : Finset (Fin 3 → ℕ)) (ℓin : ℝ) (γ : ℕ → ℝ) {h : ℕ → ℝ}
    (hh : ∀ j ∈ P, 0 ≤ h j) (G : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    (M8.weightMatrix P K ℓin γ h G).PosSemidef := by
  unfold M8.weightMatrix
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.one.smul ?_) (Matrix.posSemidef_sum _ fun j hj =>
    Matrix.posSemidef_sum _ fun k _ => Matrix.PosSemidef.smul ?_ ?_)
  · exact Complex.zero_le_real.2 (by positivity)
  · exact (Matrix.posSemidef_conjTranspose_mul_self _).add (Matrix.posSemidef_self_mul_conjTranspose _)
  · exact Complex.zero_le_real.2 (Real.rpow_nonneg (hh j hj) _)

end QD.Lib.FejerPos
