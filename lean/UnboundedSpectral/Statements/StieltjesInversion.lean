module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Stieltjes inversion on a compact interval: uniform boundary values give a continuous density
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace UnboundedSpectral.StieltjesInversion

/-- **Stieltjes inversion with uniform boundary values** (Stieltjes–Perron inversion; e.g. Teschl, *Mathematical Methods in
Quantum Mechanics*, Chapter 3; the scalar form of Stone's formula, Reed–Simon I, Theorem VII.13): for a finite Borel
measure `μ` on `ℝ` with Stieltjes transform `S(z) = ∫ (s - z)⁻¹ dμ(s)`, if `π⁻¹ Im S(x + iη) → f(x)` as `η ↓ 0` uniformly
for `x ∈ [a, b]`, then on `[a, b]` the measure is `f(x) dx`, with `f` continuous and nonnegative there.

Clause map (textbook clause; Lean form; difference and reason):
* "`μ` finite Borel measure on `ℝ`": `∀ (μ : Measure ℝ) [IsFiniteMeasure μ]`.
* "`π⁻¹ Im S(x + iη) → f(x)` uniformly on `[a, b]` as `η ↓ 0`": `TendstoUniformlyOn (fun η x => (∫ s, ((s : ℂ) - (x + η i))⁻¹
  ∂μ).im / π) f (𝓝[>] 0) (Icc a
  b)`. The integrand is literally that of `IsSpectralMeasure` and of `stieltjes`. The paper's hypothesis is exactly uniform convergence on a compact interval (proof of Lemma 15.6: "all blocks
  converge uniformly on `I'`"; Proposition 3.4: "exists uniformly in `E ∈ I`").
* "`μ = f(x) dx` on `[a, b]`": `μ.restrict (Icc a b) = (volume.restrict (Icc a b)).withDensity (fun x => ENNReal.ofReal (f
  x))`. The closed interval is included: the endpoints carry no atom, since `μ{x} ≤ η Im S(x + iη) → 0` under the uniform
  bound. (The paper identifies the measure on the interior of `I'` and then on `I ⊂ int I'`; the closed form here is stronger
  and covers both.)
* "with continuous density" (Lemma 15.6, proof of Theorem 1): `ContinuousOn f (Icc a b)`; and `0 ≤ f` on `[a, b]`.

Uses: proof of Lemma 15.6 (first assertion), hence Proposition 3.4(ii)
 and (4.2); with `IsSpectralMeasure` (which gives
`S(z) = ⟪ψ, (A - z)⁻¹ψ⟫`) it reads "`μ_ψ(dE) = π⁻¹ Im⟪ψ, G(E + i0)ψ⟫ dE` on `I`". Polarized operator form: `StoneFormula`.
Smallest case: `μ = 0` gives `f = 0`; `μ = δ₀` with `0 ∉ [a, b]` gives `f = 0` (`Im S(x + iη) = η/(x² + η²)`). -/
def Stmt : Prop :=
  ∀ (μ : Measure ℝ) [IsFiniteMeasure μ] (a b : ℝ) (f : ℝ → ℝ),
    TendstoUniformlyOn
        (fun (η : ℝ) (x : ℝ) => (∫ s, ((s : ℂ) - ((x : ℂ) + (η : ℂ) * Complex.I))⁻¹ ∂μ).im / Real.pi) f
        (𝓝[>] 0) (Icc a b) →
      ContinuousOn f (Icc a b) ∧ (∀ x ∈ Icc a b, 0 ≤ f x) ∧
        μ.restrict (Icc a b) = (volume.restrict (Icc a b)).withDensity fun x => ENNReal.ofReal (f x)

end UnboundedSpectral.StieltjesInversion
