module

public import UnboundedSpectral.Defs.Calculus

/-!
# Bounded boundary values of `Im⟪ψ, G ψ⟫` on a total set give purely absolutely continuous spectrum
-/

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace UnboundedSpectral.PurelyACOfBoundedResolvent

/-- **The a.c. criterion by bounded boundary values** (Reed–Simon IV, Theorem XIII.19, the case `p = ∞` of its
`sup_η ∫ |Im F(x + iη)|^p dx < ∞` hypothesis): if for every `ψ` in a total set `sup_{E ∈ [a,b], 0 < η ≤ 1} Im⟪ψ, (A - E - iη)⁻¹ψ⟫ < ∞`, then the
spectrum of `A` in `[a, b]` is purely absolutely continuous.

Clause map (textbook clause; Lean form; difference and reason):
* "`A` self-adjoint with calculus `Φ`, resolvent `G`": `IsBorelCalculus A Φ`, `IsResolventFamily A G`.
* "`S` total": `Dense (Submodule.span ℂ S : Set E)`.
* "the boundary values are bounded on `I`": `∀ ψ ∈ S, ∃ C, ∀ x ∈ Icc a b, ∀ η ∈ Ioc 0 1, (⟪ψ, G (x + ηi) ψ⟫).im ≤ C`. Only an
  upper bound is needed (the imaginary part is nonnegative, `SelfAdjointResolvent`). The paper has more (the limits exist
  uniformly and are continuous); this is the weakest hypothesis of the classical criterion with `p = ∞`, and the closed
  interval is covered (an atom at `x` would force `η Im⟪ψ, G(x + iη)ψ⟫ ≥ μ_ψ{x} > 0`).
* "purely absolutely continuous in `I`": `IsPurelyACOn Φ (Icc a b)`.

Uses: the a.c. half of clause (i) (Theorem 1 ): on the event of
Proposition 15.2/Proposition 3.4, every block `G_xy(E + iη)` is bounded for `E ∈ I'`, `0 < η ≤ J^{-12}` (Lemma 15.5, proof of Proposition 15.2),
hence for `S` the site orbitals this statement gives `IsPurelyACOn Φ (Icc a b)` directly, without the density formula.
It is the alternative to the route `StieltjesInversion` + `PurelyACCriterion` that the paper's text takes; either closes
the conjunct of the main statements. Also the textbook criterion the task requests ("boundary values bounded on `I` ⇒ purely a.c. in
`I`"). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    ∀ G : ℂ → E →L[ℂ] E, IsResolventFamily A G →
    ∀ S : Set E, Dense (Submodule.span ℂ S : Set E) → ∀ a b : ℝ,
      (∀ ψ ∈ S, ∃ C : ℝ, ∀ x ∈ Icc a b, ∀ η ∈ Ioc (0 : ℝ) 1,
        (⟪ψ, G ((x : ℂ) + (η : ℂ) * Complex.I) ψ⟫_ℂ).im ≤ C) →
      IsPurelyACOn Φ (Icc a b)

end UnboundedSpectral.PurelyACOfBoundedResolvent
