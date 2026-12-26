module

public import QD.Defs.M17.Filters
public import QD.Defs.Observables.Examples

/-!
# Examples for the definitions of `QD.Defs.M17` (§21)

* For calculus of the zero operator, `F_t = F(0) · id`.
* A window admissible for two profiles supported in `[-1, 1]` (`r = 1`, `β = 0`, `δ = 1`, `I⁰ = [-1, 1]`).
* The heat flow at time `0` is `f(u)` (the Gaussian is `δ_0`); the heat flow of a constant is the constant.
* Weak: `Ψ_0^± = 0` (oscillatory integrals; only the zero test is computed).
-/

@[expose] public section

open MeasureTheory Complex

namespace QD.M17Examples

open QD.ObservablesExamples

example (M : ℕ) (F : ℝ → ℂ) (r t : ℝ) (v : Hil M) : filterEvolution (zeroCalc M) F r t v = F 0 • v := by
  simp [filterEvolution, evol, zeroCalc]

example (χ₁ χ₂ : ℝ → ℝ) (h₁ : tsupport χ₁ ⊆ Set.Icc (-1) 1) (h₂ : tsupport χ₂ ⊆ Set.Icc (-1) 1) :
    IsBlocksAdmissible (Set.Icc (-1) 1) 0 1 χ₁ χ₂ 0 1 := by
  refine ⟨by simp, le_rfl, fun θ hθ => ?_⟩
  rcases hθ with hθ | hθ
  · simpa using h₁ hθ
  · simpa using h₂ hθ

/-- At time `0` the heat flow is the identity. -/
example (D : Matrix (Fin 3) (Fin 3) ℝ) (f : R3 → ℝ) (u : R3) : heatFlow D f 0 u = f u := by
  have h : gaussianLaw (0 : R3) ((2 * (0 : ℝ)) • D) = Measure.dirac 0 := by
    simp only [mul_zero, zero_smul]
    exact gaussianLaw_zero 0
  rw [heatFlow, h, integral_dirac, sub_zero]

/-- The heat flow of a constant is the constant. -/
example (D : Matrix (Fin 3) (Fin 3) ℝ) (s c : ℝ) (u : R3) : heatFlow D (fun _ => c) s u = c := by
  simp [heatFlow, gaussianLaw]

example (D : Matrix (Fin 3) (Fin 3) ℝ) (r η δ θ θ' : ℝ) (u : R3) :
    psiPlus D (fun _ => 0) r η δ θ θ' u = 0 ∧ psiMinus D (fun _ => 0) r η δ θ θ' u = 0 := by
  simp [psiPlus, psiMinus, rowSolution, fourierR3]

end QD.M17Examples
