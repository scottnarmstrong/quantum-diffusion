module

public import UnboundedSpectral.Defs.Calculus

/-!
# Bounded pointwise convergence of symbols gives strong convergence of the operators
-/

@[expose] public section

open Filter Topology

namespace UnboundedSpectral.BorelCalculusConvergence

/-- **Continuity of the Borel calculus under bounded pointwise convergence** (Reed–Simon I, Theorem VIII.5): if
`f_n → g` pointwise with `sup_n ‖f_n‖_∞ < ∞`, then `f_n(A) ψ → g(A) ψ` for every `ψ`.

Clause map (textbook clause; Lean form; difference and reason):
* "`f_n` Borel, uniformly bounded": `(∀ n, Measurable (f n))` and `∀ n s, ‖f n s‖ ≤ C`.
* "`f_n(s) → g(s)` for every `s`": `∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))`. The limit `g` is then Borel and bounded
  by `C`, so `Φ g` is constrained by `IsBorelCalculus`; no hypothesis on `g` is needed.
* "`f_n(A) → g(A)` strongly": `∀ ψ, Tendsto (fun n => Φ (f n) ψ) atTop (𝓝 (Φ g ψ))`. Sequences, as in the textbook;
  every use is along a sequence.

Uses: proof of Theorem 1 ("hence `1_N(H) = 0` by density" uses only linearity and continuity; the identification
`‖1_N(H)ψ‖² = μ_ψ(N)` is in `BorelCalculusMeasures`) (the Fourier representation, through
`BorelCalculusFourier`, whose proof uses this); proof of Lemma 15.6 (from continuous test functions to bounded Borel `F` in
(15.11)); proofs of `BorelCalculusAlgebra` (monotone class). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    ∀ (f : ℕ → ℝ → ℂ) (g : ℝ → ℂ) (C : ℝ), (∀ n, Measurable (f n)) → (∀ n s, ‖f n s‖ ≤ C) →
      (∀ s, Tendsto (fun n => f n s) atTop (𝓝 (g s))) →
      ∀ ψ : E, Tendsto (fun n => Φ (f n) ψ) atTop (𝓝 (Φ g ψ))

end UnboundedSpectral.BorelCalculusConvergence
