module

public import QD.Defs.M2.Localization

/-!
# Claim `PolyinverseClaim` (polynomial approximation of a bounded inverse): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.PolyinverseClaim

/-- **Claim `PolyinverseClaim`**, proof of Lemma 13.8 (also proof of Lemma 14.10).

"For a matrix `Y₀` bounded together with its inverse, the polynomial `c ∑_{m=0}^{m'-1} (1 - cY₀^*Y₀)^m Y₀^*` approximates the inverse
with error `Ce^{-cm'}` for small fixed `c > 0`, by the spectral theorem. Applying it to a sufficiently close band approximation adds
at most a constant times the approximation error, by the resolvent identity for the inverses."

Clause map (paper clause; Lean form; difference and reason):

* "bounded together with its inverse": `IsUnit Y₀`, `‖Y₀‖ + ‖Y₀⁻¹‖ ≤ C₁`; the constants `c = β₀`, the rate `c'` and `C` depend
  only on `C₁` (`∀ C₁, ∃ β₀ c' C ε₀`). Any finite index type.
* "approximates the inverse with error `Ce^{-cm'}`": `‖Y₀⁻¹ - polyInverse β₀ m' Y₀‖ ≤ C e^{-c'm'}` for `m' ≥ 1`.
* "Applying it to a sufficiently close band approximation adds at most a constant times the approximation error": for `Y_b` with
  `‖Y₀ - Y_b‖ ≤ ε ≤ ε₀`, `‖Y₀⁻¹ - polyInverse β₀ m' Y_b‖ ≤ C(ε + e^{-c'm'})`. (The width statement of Lemma 6.14 is not part of
  this claim; ranges are tracked separately at the proof of Lemma 13.8.)

Uses: Lemma 13.8 (step 1), `p.M9.*` (proof of Lemma 14.10). Near-duplicate of the second clause of Lemma 6.14.

Not vacuous: `Y₀ = 1`.

Words of the proof: spectral theorem for `Y₀^*Y₀`; geometric series; resolvent identity. -/
def Stmt : Prop :=
  ∀ C₁ : ℝ, 0 < C₁ → ∃ β₀ c' C ε₀ : ℝ, 0 < β₀ ∧ 0 < c' ∧ 0 < C ∧ 0 < ε₀ ∧
  ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (Y₀ Yb : Matrix σ σ ℂ) (m' : ℕ), 1 ≤ m' →
    IsUnit Y₀ → matOpNorm Y₀ + matOpNorm Y₀⁻¹ ≤ C₁ →
    matOpNorm (Y₀⁻¹ - polyInverse (β₀ : ℂ) m' Y₀) ≤ C * Real.exp (-(c' * m')) ∧
    (matOpNorm (Y₀ - Yb) ≤ ε₀ →
      matOpNorm (Y₀⁻¹ - polyInverse (β₀ : ℂ) m' Yb) ≤ C * (matOpNorm (Y₀ - Yb) + Real.exp (-(c' * m'))))

end QD.PolyinverseClaim
