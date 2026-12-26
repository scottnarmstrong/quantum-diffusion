module

public import UnboundedSpectral.Defs.Calculus

/-!
# Existence of the Borel functional calculus of a self-adjoint operator
-/

@[expose] public section

namespace UnboundedSpectral.BorelCalculusExists

/-- **The spectral theorem, functional-calculus form** (Reed–Simon I, Theorem VIII.5): a self-adjoint operator `A` has a
bounded Borel functional calculus `f ↦ f(A)`.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` self-adjoint": `IsSelfAdjoint A`, carrier `E : Type` as in `SpectralMeasureExists`.
* "there is a map `f ↦ f(A)` from the bounded Borel functions to the bounded operators with `⟪ψ, f(A)ψ⟫ = ∫ f dμ_ψ`":
  `∃ Φ : (ℝ → ℂ) → E →L[ℂ] E, IsBorelCalculus A Φ`. The values of `Φ` at unbounded or non-measurable `f` are unconstrained
  (`IsBorelCalculus` reads only bounded Borel `f`), as in the textbook, whose calculus is defined on bounded Borel functions
  only. The *-homomorphism properties, the norm bound, the convergence theorem, the resolvent and the projections are
  consequences of the characterizing property, stated in `BorelCalculusAlgebra`, `BorelCalculusConvergence`,
  `BorelCalculusMeasures`, `UnitaryGroup`, `BorelCalculusFourier`; uniqueness in `BorelCalculusUnique`.

Uses: the statements `QD.Main.Stmt`, `QD.RandomLocal.Stmt` read every function of the closure through
`∀ Φ, IsBorelCalculus (hamOp (H w)).closure Φ → …`; this statement makes that quantifier non-vacuous on the event where the
closure is self-adjoint. Paper: §1 ("the evolution `e^{-itH}` is defined"), §1.1 (`1_B(H)`), Theorem 1
(`1_I(H)`) (`F(H)`), §1.2 (`χ((H - E)/δ)`); proof of Theorem 1; Lemma 15.6 and its proof. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E),
    IsSelfAdjoint A → ∃ Φ : (ℝ → ℂ) → E →L[ℂ] E, IsBorelCalculus A Φ

end UnboundedSpectral.BorelCalculusExists
