module

public import QD.Proofs.Blocks.Core1
public import QD.Proofs.Blocks.Chain
public import QD.Proofs.Blocks.Step3

/-!
# Proposition 21.1, the deterministic core: integrating step 2

The step-2 bound at each energy, multiplied by `F₁F₂(λ)` and integrated, gives the
bound `hS` of `chain_bound`; the main term is the conclusion's integral `Q = e^{iq·x/r} ∫ u*g(λ)v dλ`.
-/

@[expose] public section

open MeasureTheory Complex QD.Lib.DiagonalResolvent UnboundedSpectral
open scoped InnerProductSpace ComplexConjugate Matrix RealInnerProductSpace

namespace QD.Blocks

variable {M : ℕ} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

/-- The integrated comparison: `|∫F P - ∫F R| ≤ C e (β - α)` when `F` lives on `[α, β]`, `|F| ≤ C` and `|P - R| ≤ e` where
`F ≠ 0`. -/
lemma norm_integral_sub_le {F P R : ℝ → ℂ} {α β C e : ℝ} (hFP : Integrable fun s => F s * P s)
    (hFR : Integrable fun s => F s * R s) (hF0 : ∀ s ∉ Set.Icc α β, F s = 0) (hFb : ∀ s, ‖F s‖ ≤ C)
    (hPR : ∀ s, F s ≠ 0 → ‖P s - R s‖ ≤ e) (he : 0 ≤ e) (hC : 0 ≤ C) (hαβ : α ≤ β) :
    ‖(∫ s, F s * P s) - ∫ s, F s * R s‖ ≤ C * e * (β - α) := by
  rw [← integral_sub hFP hFR]
  have hg : Integrable ((Set.Icc α β).indicator fun _ => C * e) :=
    (continuous_const.integrableOn_Icc (μ := volume)).integrable_indicator measurableSet_Icc
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun s => ?_)).trans ?_
  · rw [← mul_sub]
    by_cases hs : s ∈ Set.Icc α β
    · rw [Set.indicator_of_mem hs, norm_mul]
      by_cases h0 : F s = 0
      · rw [h0, norm_zero, zero_mul]; positivity
      · exact mul_le_mul (hFb s) (hPR s h0) (norm_nonneg _) hC
    · rw [hF0 s hs, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => by positivity) s
  · rw [integral_indicator_const _ measurableSet_Icc, Real.volume_real_Icc_of_le hαβ, smul_eq_mul]
    linarith

/-- The main term: `F(λ) c s_F e^{iq·u - |t|q·Dq} Z(λ)` is `c s_F e^{iq·u}` times the form of the conclusion's integrand. -/
lemma main_term_eq (χ₁ χ₂ : ℝ → ℝ) (E δ c : ℝ) (D : Matrix (Fin 3) (Fin 3) ℝ) (q : R3) (t : ℝ) (ux : R3)
    (G : Matrix (Fin M) (Fin M) ℂ) (u v : Fin M → ℂ) (s : ℝ) :
    ((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) : ℝ) : ℂ) *
        ((c : ℂ) * (sF : ℂ) * eChar D q t ux * (star u ⬝ᵥ (G *ᵥ v))) =
      (c : ℂ) * (sF : ℂ) * cexp (I * (inner ℝ q ux : ℂ)) *
        (star u ⬝ᵥ ((((χ₁ ((s - E) / δ) * χ₂ ((s - E) / δ) * Real.exp (-(|t| * quadForm D q)) : ℝ) : ℂ) • G) *ᵥ
          v)) := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [eChar, sub_eq_add_neg, Complex.exp_add]
  push_cast
  ring

/-- Integrability of a form of an entrywise integrable matrix function. -/
lemma integrable_form {g : ℝ → Matrix (Fin M) (Fin M) ℂ} (hg : ∀ o o', Integrable fun s => g s o o')
    (u v : Fin M → ℂ) : Integrable fun s => star u ⬝ᵥ (g s *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact integrable_finsetSum _ fun o _ => integrable_finsetSum _ fun o' _ => ((hg o o').mul_const _).const_mul _

end QD.Blocks
