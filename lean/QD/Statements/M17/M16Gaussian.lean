module

public import QD.Defs.Observables.Laws
public import QD.Defs.Model.Semicircle

/-!
# Lemma 21.3 (Comparison of Gaussian laws): the exact statement
-/

@[expose] public section

open MeasureTheory

namespace QD.M16Gaussian

/-- **Lemma 21.3**.

Clause map (paper clause; Lean form; difference and reason):

* "Let `Σ, Σ'` be symmetric matrices with eigenvalues in a fixed compact subinterval of `(0,∞)`": `∀ lo hi, 0 < lo → lo ≤ hi`,
  then `Σ.IsSymm ∧ IsLoewnerBetween lo hi Σ` (for a symmetric matrix, `lo Id ⪯ Σ ⪯ hi Id` is "eigenvalues in `[lo, hi]`"), and
  the same for `Σ'`. The constant `C` is chosen after `lo, hi` and before `Σ, Σ', u, f`.
* "For every `u ≥ 0` and every Borel function `f` with `‖f‖_∞ ≤ 1`, `|∫ f d(N(0,2uΣ) - N(0,2uΣ'))| ≤ C‖Σ - Σ'‖`" (21.3):
  `f : R3 → ℝ` measurable with `|f x| ≤ 1`, and `|∫ f dN(0,2uΣ) - ∫ f dN(0,2uΣ')| ≤ C · matOpNorm (Σ - Σ')`. `N(0, S)` is
  `QD.gaussianLaw 0 S` (at `u = 0` both are `δ₀`). Real `f` (the users integrate real tests and bounded-Lipschitz functions).
  The integrals are of bounded measurable functions against probability measures, so they are not junk.
* "The two laws can be coupled with root mean square distance at most `C√u‖Σ - Σ'‖`": a measure `π` on `R3 × R3` with marginals
  `N(0,2uΣ)` and `N(0,2uΣ')`, with `‖x - y‖²` integrable (added, the integral would be `0` otherwise) and
  `∫ ‖x - y‖² dπ ≤ (C √u ‖Σ - Σ'‖)²`. The same `C` for both clauses.

Lean names: `S₁ = Σ`, `S₂ = Σ'` (`Σ` is a reserved token). Not vacuous: `Σ = Σ' = lo · Id`.

Uses: Proposition 21.4 (replacing `𝒟_{M,J}(E)` by `𝒟_M(E)` inside `u_f`, the first clause with `f` the test composed with a
translation), Proposition 3.8 (`d_BL(ν, Π_t) ≤ C_M√T δ^ϑ` through the coupling, the second clause).

Words of the paper's proof: dilation by `u^{-1/2}`; derivative of the Gaussian density along the segment; the square root is
Lipschitz by `√Σ - √Σ' = ∫₀^∞ e^{-u√Σ}(Σ - Σ')e^{-u√Σ'} du`. -/
def Stmt : Prop :=
  ∀ lo hi : ℝ, 0 < lo → lo ≤ hi →
  ∃ C : ℝ, ∀ S₁ S₂ : Matrix (Fin 3) (Fin 3) ℝ, S₁.IsSymm → IsLoewnerBetween lo hi S₁ → S₂.IsSymm → IsLoewnerBetween lo hi S₂ →
    ∀ u : ℝ, 0 ≤ u →
      (∀ f : R3 → ℝ, Measurable f → (∀ x, |f x| ≤ 1) →
        |∫ x, f x ∂gaussianLaw 0 ((2 * u) • S₁) - ∫ x, f x ∂gaussianLaw 0 ((2 * u) • S₂)| ≤ C * matOpNorm (S₁ - S₂)) ∧
      ∃ π : Measure (R3 × R3), π.map Prod.fst = gaussianLaw 0 ((2 * u) • S₁) ∧
        π.map Prod.snd = gaussianLaw 0 ((2 * u) • S₂) ∧
        Integrable (fun p : R3 × R3 => ‖p.1 - p.2‖ ^ 2) π ∧
        ∫ p, ‖p.1 - p.2‖ ^ 2 ∂π ≤ (C * Real.sqrt u * matOpNorm (S₁ - S₂)) ^ 2

end QD.M16Gaussian
