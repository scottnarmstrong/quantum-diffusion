module

public import UnboundedSpectral.Defs.Calculus
public import Mathlib.Algebra.Star.StarProjection

/-!
# The Borel calculus, the resolvent, spectral projections and spectral measures
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace UnboundedSpectral.BorelCalculusMeasures

/-- **The calculus at the resolvent, at indicators, and its spectral measures** (Reed–Simon I, Theorem VIII.5 and
Section VIII.3; Section VII.2 for `μ_{f(A)ψ} = |f|² μ_ψ` and `μ_ψ(B) = ⟪ψ, 1_B(A)ψ⟫ = ‖1_B(A)ψ‖²`).

Clause map (textbook clause; Lean form; difference and reason), for `Φ` with `IsBorelCalculus A Φ`:
* "`f(A)` for `f(s) = (s - z)⁻¹` is the resolvent": `∀ z, z.im ≠ 0 → IsResolvent A z (Φ fun s => ((s : ℂ) - z)⁻¹)`. This is
  the compatibility of the calculus with the closed operator `A` itself (the paper's `G(z) = (H - z)⁻¹`).
* "`1_B(A)` is an orthogonal projection" for Borel `B`: `IsStarProjection (Φ (B.indicator 1))` (idempotent and
  self-adjoint).
* "`μ_ψ(B) := ‖1_B(A)ψ‖²` is the spectral measure" (the paper's definition, §1.1): `IsSpectralMeasureOfCalculus Φ ψ μ ↔
  IsSpectralMeasure A ψ
  μ`. This identifies the measure the main statements quantify over (`IsSpectralMeasureOfCalculus`) with the
  resolvent-characterized one (`IsSpectralMeasure`) that the Stieltjes statements read.
* for bounded Borel `f` and every spectral measure `μ` of `ψ` (not only the one `IsBorelCalculus` provides):
  "`⟪ψ, f(A)ψ⟫ = ∫ f dμ_ψ`": `⟪ψ, Φ f ψ⟫_ℂ = ∫ s, f s ∂μ`;
  "`‖f(A)ψ‖² = ∫ |f|² dμ_ψ`": `‖Φ f ψ‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ`;
  "`μ_{f(A)ψ} = |f|² μ_ψ`": `IsSpectralMeasure A (Φ f ψ) (μ.withDensity fun s => ENNReal.ofReal (‖f s‖ ^ 2))`.

Uses: §1.1 (definition of `μ_ψ`), §3.3 (`G(z) = (H - z)⁻¹`);
proof of Theorem 1 (`‖1_N(H)ψ‖² = μ_ψ(N)`) (`μ_{F₀(H)u} = F₀² μ_u`) (`φ = F(H)ψ` lies in the range of
`1_I(H)`: projection property and multiplicativity); proof of Lemma 15.6 ("the spectral theorem gives `π⁻¹⟨ψ, Im G(E + iη)ψ⟩ =
∫ P_η(E - λ) μ_ψ(dλ)`": resolvent clause and the first identity) (spectral projection of a null set);
proof of Proposition 20.2 (`‖U_λ - W_λ‖² = ∫ … μ_ψ(du)`); proof of Proposition 21.4. -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    (∀ z : ℂ, z.im ≠ 0 → IsResolvent A z (Φ fun s : ℝ => ((s : ℂ) - z)⁻¹)) ∧
    (∀ B : Set ℝ, MeasurableSet B → IsStarProjection (Φ (B.indicator 1))) ∧
    (∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasureOfCalculus Φ ψ μ ↔ IsSpectralMeasure A ψ μ) ∧
    ∀ f : ℝ → ℂ, Measurable f → (∃ C : ℝ, ∀ s, ‖f s‖ ≤ C) →
      ∀ (ψ : E) (μ : Measure ℝ), IsSpectralMeasure A ψ μ →
        ⟪ψ, Φ f ψ⟫_ℂ = ∫ s, f s ∂μ ∧
        ‖Φ f ψ‖ ^ 2 = ∫ s, ‖f s‖ ^ 2 ∂μ ∧
        IsSpectralMeasure A (Φ f ψ) (μ.withDensity fun s => ENNReal.ofReal (‖f s‖ ^ 2))

end UnboundedSpectral.BorelCalculusMeasures
