module

public import UnboundedSpectral.Defs.Calculus

/-!
# Superposition of the unitary group: `(∫ g(a) e^{-ia·} da)(A) = ∫ g(a) e^{-iaA} da`
-/

@[expose] public section

open MeasureTheory

namespace UnboundedSpectral.BorelCalculusFourier

/-- **The calculus commutes with integrals of the unitary group** (Reed–Simon I, Theorem VIII.5 with Fubini; the form in which
Fourier transforms of symbols are used): for integrable `g : ℝ → ℂ` and
`F(s) = ∫ g(a) e^{-ias} da`, `F(A)ψ = ∫ g(a) e^{-iaA}ψ da` (Bochner integral in `E`).

Clause map (textbook clause; Lean form; difference and reason), for `Φ` with `IsBorelCalculus A Φ`:
* "`g ∈ L¹(ℝ)`": `Integrable g`. Then `F` is continuous and bounded by `‖g‖₁`, so `Φ F` is constrained by
  `IsBorelCalculus`; no further hypothesis.
* "`F(A)ψ = ∫ g(a) e^{-iaA}ψ da`": `Φ (fun s => ∫ a, g a * Complex.exp (-(Complex.I * a * s))) ψ =
  ∫ a, g a • Φ (fun s => Complex.exp (-(Complex.I * a * s))) ψ`. The group is written as `QD.evol Φ a` writes it. The
  paper's normalization `F(E) = (2π)⁻¹ ∫ F̂(a) e^{iaE} da` is the case `g a = (2π)⁻¹ F̂(-a)`, a change of variables left to
  the consumer together with Fourier inversion (Mathlib `Continuous.fourierInv_fourier_eq`).

Uses: proof of Theorem 1 ("the spectral theorem gives `e^{-isH}φ = (2π)⁻¹ ∫ F̂(a) e^{-i(s-a)H} F₀(H)ψ da`"),
applied to the vector `e^{-isH} F₀(H)ψ` and combined with `BorelCalculusAlgebra` (`F F₀ = F`, group law); also
proof of Lemma 20.4, proof of Proposition 22.2 (Plancherel in time, the same identity).

Strong measurability of `a ↦ U(a)ψ` from continuity (`UnitaryGroup`). -/
def Stmt : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] (A : E →ₗ.[ℂ] E)
    (Φ : (ℝ → ℂ) → E →L[ℂ] E), IsBorelCalculus A Φ →
    ∀ g : ℝ → ℂ, Integrable g → ∀ ψ : E,
      Φ (fun s => ∫ a, g a * Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ)))) ψ =
        ∫ a, g a • Φ (fun s => Complex.exp (-(Complex.I * (a : ℂ) * (s : ℂ)))) ψ

end UnboundedSpectral.BorelCalculusFourier
