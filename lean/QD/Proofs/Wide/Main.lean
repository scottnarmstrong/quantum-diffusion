module

public import QD.Defs.M16.Spread
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Proposition 22.3: the main term of the block expansion

proof of Proposition 22.2: summing the main terms `π⁻¹ e^{iq·x₀/r} ∫ χ_k χ_{k'}((s-E)/δ) g(s) Y(s) ds` of Proposition 21.1
against the coefficients `w_k` gives `π⁻¹ e^{iq·x₀/r} δ ∫ χ(θ)² g(E + δθ) P(θ)* Y(E + δθ) P(θ) dθ`, `P(θ) = ∑_k θ^k w_k`
(the change of variables `s = E + δθ`); Proposition 19.3 (a) identifies the last integral.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Matrix

namespace QD.Wide

/-- The coefficient `χ_k χ_{k'}((s - E)/δ) g(s)` of the main term. -/
noncomputable def mainCoeff (χ : ℝ → ℝ) (g : ℝ → ℂ) (E δ : ℝ) (k k' : ℕ) (s : ℝ) : ℂ :=
  ((monomialProfile k χ ((s - E) / δ) * monomialProfile k' χ ((s - E) / δ) : ℝ) : ℂ) * g s

/-- The polynomial `P(θ) = ∑_{k < L} θ^k w_k`. -/
noncomputable def polyVec {ι : Type*} (L : ℕ) (w : ℕ → ι → ℂ) (θ : ℝ) : ι → ℂ :=
  ∑ k ∈ Finset.range L, ((θ : ℂ) ^ k) • w k

lemma main_pointwise {ι : Type*} [Fintype ι] (L : ℕ) (w : ℕ → ι → ℂ) (Y : Matrix ι ι ℂ) (χ : ℝ → ℝ) (g : ℂ)
    (θ : ℝ) :
    ∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L,
        ((monomialProfile k χ θ * monomialProfile k' χ θ : ℝ) : ℂ) * g * (star (w k) ⬝ᵥ (Y *ᵥ w k')) =
      ((χ θ ^ 2 : ℝ) : ℂ) * g * (star (polyVec L w θ) ⬝ᵥ (Y *ᵥ polyVec L w θ)) := by
  simp only [polyVec, star_sum, star_smul, Matrix.mulVec_sum, Matrix.mulVec_smul, sum_dotProduct, dotProduct_sum,
    smul_dotProduct, dotProduct_smul, Finset.mul_sum, monomialProfile, smul_eq_mul, star_pow, Complex.star_def,
    Complex.conj_ofReal]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => ?_
  push_cast
  ring

/-- The form of a matrix of integrals is the integral of the forms. -/
lemma form_integral {ι : Type*} [Fintype ι] (u v : ι → ℂ) (c : ℝ → ℂ) (Y : ℝ → Matrix ι ι ℂ) (ph : ℂ)
    (hint : ∀ p p', Integrable fun s => c s * Y s p p') :
    star u ⬝ᵥ ((Matrix.of fun p p' => ph * ∫ s, c s * Y s p p') *ᵥ v) =
      ph * ∫ s, c s * (star u ⬝ᵥ (Y s *ᵥ v)) := by
  have hY : ∀ s, c s * (star u ⬝ᵥ (Y s *ᵥ v)) = ∑ p, ∑ p', star (u p) * (c s * Y s p p') * v p' := fun s => by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  simp only [hY]
  rw [integral_finsetSum _ fun p _ => integrable_finsetSum _ fun p' _ => ((hint p p').const_mul _).mul_const _,
    Finset.mul_sum]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_finsetSum _ fun p' _ => ((hint p p').const_mul _).mul_const _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p' _ => ?_
  rw [integral_mul_const, integral_const_mul]
  ring

lemma integrable_form {ι : Type*} [Fintype ι] (u v : ι → ℂ) (c : ℝ → ℂ) (Y : ℝ → Matrix ι ι ℂ)
    (hint : ∀ p p', Integrable fun s => c s * Y s p p') :
    Integrable fun s => c s * (star u ⬝ᵥ (Y s *ᵥ v)) := by
  have hY : (fun s => c s * (star u ⬝ᵥ (Y s *ᵥ v))) = fun s => ∑ p, ∑ p', star (u p) * (c s * Y s p p') * v p' := by
    funext s
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
    ring
  rw [hY]
  exact integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun p' _ => ((hint p p').const_mul _).mul_const _

/-- **The main term identity** (change of variables `s = E + δθ`). -/
lemma main_identity {ι : Type*} [Fintype ι] (L : ℕ) (w : ℕ → ι → ℂ) (Y : ℝ → Matrix ι ι ℂ) (χ : ℝ → ℝ) (g : ℝ → ℂ)
    {E δ : ℝ} (hδ : 0 < δ) (ph : ℂ)
    (hint : ∀ k ∈ Finset.range L, ∀ k' ∈ Finset.range L, ∀ p p',
      Integrable fun s => mainCoeff χ g E δ k k' s * Y s p p') :
    ∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L,
        star (w k) ⬝ᵥ ((Matrix.of fun p p' => ph * ∫ s, mainCoeff χ g E δ k k' s * Y s p p') *ᵥ w k') =
      ph * (δ : ℂ) * ∫ θ, ((χ θ ^ 2 : ℝ) : ℂ) * g (E + δ * θ) *
        (star (polyVec L w θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ polyVec L w θ)) := by
  rw [Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun k' hk' =>
    form_integral (w k) (w k') _ Y ph (hint k hk k' hk')]
  simp only [← Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L,
      ∫ s, mainCoeff χ g E δ k k' s * (star (w k) ⬝ᵥ (Y s *ᵥ w k')) =
        ∫ s, ∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L,
          mainCoeff χ g E δ k k' s * (star (w k) ⬝ᵥ (Y s *ᵥ w k')) := by
    rw [integral_finsetSum _ fun k hk => integrable_finsetSum _ fun k' hk' =>
      integrable_form (w k) (w k') _ Y (hint k hk k' hk')]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [integral_finsetSum _ fun k' hk' => integrable_form (w k) (w k') _ Y (hint k hk k' hk')]
  rw [hsum]
  rw [mul_assoc]
  congr 1
  set F : ℝ → ℂ := fun s => ∑ k ∈ Finset.range L, ∑ k' ∈ Finset.range L,
    mainCoeff χ g E δ k k' s * (star (w k) ⬝ᵥ (Y s *ᵥ w k')) with hF
  have hcv : ∫ θ, F (E + δ * θ) = (δ⁻¹ : ℝ) • ∫ s, F s := by
    have h2 : ∫ θ, F (E + δ * θ) = ∫ θ, F (δ * θ + E) := by simp only [add_comm]
    rw [h2, Measure.integral_comp_mul_left (fun y => F (y + E)) δ, integral_add_right_eq_self F E, abs_of_pos (inv_pos.2 hδ)]
  have hpt : ∀ θ, F (E + δ * θ) = ((χ θ ^ 2 : ℝ) : ℂ) * g (E + δ * θ) *
      (star (polyVec L w θ) ⬝ᵥ (Y (E + δ * θ) *ᵥ polyVec L w θ)) := fun θ => by
    have hθ : (E + δ * θ - E) / δ = θ := by field_simp; ring
    rw [hF]
    simp only [mainCoeff, hθ]
    exact main_pointwise L w (Y (E + δ * θ)) χ (g (E + δ * θ)) θ
  rw [← integral_congr_ae (Filter.Eventually.of_forall hpt), hcv, Complex.real_smul, ← mul_assoc,
    ← Complex.ofReal_mul, mul_inv_cancel₀ hδ.ne', Complex.ofReal_one, one_mul]

end QD.Wide
