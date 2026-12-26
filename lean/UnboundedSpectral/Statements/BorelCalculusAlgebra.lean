module

public import UnboundedSpectral.Defs.Calculus
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The Borel functional calculus is a norm-decreasing unital *-homomorphism
-/

@[expose] public section

namespace UnboundedSpectral.BorelCalculusAlgebra

/-- **Algebraic properties of the Borel functional calculus** (Reed–Simon I, Theorem VIII.5; Theorem VII.2 for the bounded
case): on bounded Borel functions, `f ↦ f(A)` is linear, multiplicative, unital, *-preserving and
`‖f(A)‖ ≤ sup |f|`.

Clause map (textbook clause; Lean form; difference and reason), for `Φ` with `IsBorelCalculus A Φ` and bounded Borel
`f, g : ℝ → ℂ` (`Measurable` and `∃ C, ∀ s, ‖· s‖ ≤ C`, the hypotheses under which `IsBorelCalculus` constrains `Φ`):
* "`1(A) = Id`": `Φ 1 = 1`.
* "linear": `Φ (f + g) = Φ f + Φ g` and `Φ (c • f) = c • Φ f` for `c : ℂ`.
* "multiplicative": `Φ (f * g) = Φ f * Φ g` (pointwise product; product of operators = composition).
* "*-preserving, `f̄(A) = f(A)*`": `Φ (fun s => starRingEnd ℂ (f s)) = ContinuousLinearMap.adjoint (Φ f)`.
* "`‖f(A)‖ ≤ ‖f‖_∞`" (the paper's form is a sup bound): `∀ C, (∀ s, ‖f s‖ ≤ C) → ‖Φ f‖ ≤ C`. The textbook bound is by the
  supremum over the spectrum (or the essential supremum); the sup over `ℝ` is the form used and is weaker, so it is implied.

Uses: §4, proof of Theorem 1 (`F₀(H)ψ = ψ` for `ψ` in the range of `1_I(H)`: `F₀ 1_I = 1_I` and multiplicativity)
("operators of norm at most one") ("at most `‖F₀‖_∞ = 1`") (`F F₀ = F`) (`e^{-isH} e^{iaH} =
e^{-i(s-a)H}`); proof of Lemma 15.6 (polarization uses linearity); proof of Proposition 20.2, proof of Lemma 20.5 (commutation of `F₀(H)` with the
evolution, adjunction). the main statements' clause (ii) (`ψ ∈ range Φ(1_I)`) and Theorem 3
(`φ_t = e^{-ir²tH} χ((H-E)/δ) ψ`). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    Φ 1 = 1 ∧
    ∀ f g : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) → Measurable g → (∃ C : ℝ, ∀ s, ‖g s‖ ≤ C) →
      Φ (f + g) = Φ f + Φ g ∧
      (∀ c : ℂ, Φ (c • f) = c • Φ f) ∧
      Φ (f * g) = Φ f * Φ g ∧
      Φ (fun s => starRingEnd ℂ (f s)) = ContinuousLinearMap.adjoint (Φ f) ∧
      ∀ C : ℝ, (∀ s, ‖f s‖ ≤ C) → ‖Φ f‖ ≤ C

end UnboundedSpectral.BorelCalculusAlgebra
