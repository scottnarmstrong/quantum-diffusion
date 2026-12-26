module

public import UnboundedSpectral.Defs.Calculus

/-!
# Uniqueness of the Borel functional calculus on bounded Borel functions
-/

@[expose] public section

namespace UnboundedSpectral.BorelCalculusUnique

/-- **Uniqueness of the Borel functional calculus** (Reed–Simon I, Theorem VIII.5, "uniquely determined"): two Borel
calculi of the same operator agree on every bounded Borel function, and `T = f(A)` in the sense of `IsFunctionOf` exactly
when `T = Φ f`.

Clause map (textbook clause; Lean form; difference and reason):
* "`f(A)` is uniquely determined for bounded Borel `f`": `IsBorelCalculus A Φ → IsBorelCalculus A Ψ → Measurable f →
  (∃ C, ∀ s, ‖f s‖ ≤ C) → Φ f = Ψ f`. Nothing is claimed at unbounded or non-measurable `f`, where `IsBorelCalculus` leaves
  `Φ` free.
* "`T = f(A)`" (the one-function predicate of `Defs/Calculus`): `IsFunctionOf A f T ↔ T = Φ f`, for bounded Borel `f`. With
  `f = B.indicator 1` this is `IsSpectralProjection A B P ↔ P = Φ (B.indicator 1)` (by unfolding), and it identifies the
  `IsFunctionOf`/`IsSpectralProjection` objects with the calculus used by the main statements.

Why stated: the main statements quantify over every calculus (`∀ Φ, IsBorelCalculus … Φ → …`); uniqueness makes the paper's
single
object `F(H)` and the Lean `Φ F` the same thing, and lets a proof that constructs one calculus conclude for all of them.
Uses: every `F(H)` of Theorem 1, Theorem 3, §4, Lemma 15.6 and its proof.

About 60 lines. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) →
      (∀ Ψ : (ℝ → ℂ) → E →L[ℂ] E, IsBorelCalculus A Ψ → Ψ f = Φ f) ∧
      ∀ T : E →L[ℂ] E, IsFunctionOf A f T ↔ T = Φ f

end UnboundedSpectral.BorelCalculusUnique
