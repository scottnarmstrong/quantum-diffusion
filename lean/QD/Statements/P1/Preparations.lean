module

public import QD.Defs.Setting.Diffusion
public import QD.Defs.Model.Hamiltonian
public import QD.Defs.M16.Spread
public import QD.Defs.Observables.Position
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 3.8 (Filtered local preparations): the exact statement

With
§1.2 (local preparations, (1.5), (1.6), `d_BL`).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Preparations

/-- **Proposition 3.8**.

Clause map (paper clause; Lean form; difference and reason):
* Standing assumptions of §3.4: (C1)–(C3) and (H), as in `QD.Evolution.Stmt` (probability space, `Φ` a.s. a Borel
  calculus of the closure of `H w`).
* "Let `I, χ, l` be as in Theorem 3": `I = Set.Icc a b`, `-2 < a ≤ b < 2`; `χ : ℝ → ℝ` real, smooth,
  `tsupport χ ⊆ Ioo (-1) 1`, `χ ≠ 0`; `l : ℕ` (as in `QD.RandomLocal.Stmt`).
* "and let `δ_0 ∈ (0,1]` satisfy `I + [-3δ_0, 3δ_0] ⊂ (-2,2)`": `0 < δ₀ ≤ 1`, `-2 < a - 3δ₀`, `b + 3δ₀ < 2`.
* "There are `c, C, M_0 ∈ (0,∞)`, depending only on these data and the law of `c`, and constants `C_M`" (§1.5):
  `∃ c C M₀, 0 < c ∧ 0 < C`, then `∃ CM : ℕ → ℝ`, all after `μc, I, χ, l, δ₀`.
* "for every `M ≥ M_0` and every large integer `r`": `∀ M ≥ M₀, ∃ r₀ : ℕ, ∀ r ≥ r₀`, before the probability space.
* "with probability at least `1 - C_M r^{-3}`": the outer measure of the failure set is `≤ C_M r^{-3}`.
* "For all `E ∈ I`, `δ ∈ [r^{-2}, δ_0]`, `|x_0| ≤ r`, `|t| ≤ 1` and all local preparations `ψ` of radius `l` about `x_0`":
  inside the event (`QD.IsLocalPreparation M l x₀ ψ`).
* "we have `Z_H > 0`": `0 < QD.filterMass (Φ w) χ E δ ψ` (`Z_H` of (1.5)).
* "`∫ |x|⁴ π_t(dx) ≤ C_M`": the lower integral of `‖x‖⁴` (`ℝ≥0∞`-valued, so no integrability side condition) against
  `π_t = QD.positionLaw (Φ w) χ E δ r t ψ` (1.6) is `≤ C_M`.
* "`d_BL(π_t, Z_H⁻¹ ∫_ℝ N(x_0/r, 2|t|𝒟_M(λ)) χ²((λ-E)/δ) μ_ψ(dλ)) ≤ C/√(r²δ) + C_M r^{-c}`": for every `μ` with
  `IsSpectralMeasureOfCalculus (Φ w) ψ μ` (`μ_ψ`), the mixture is D2's `QD.mixtureComparison (Φ w) μ χ E δ ψ x₀ D r t`, which
  integrates over `E + δ[-1,1]` instead of `ℝ`: the same measure, since `χ²((λ-E)/δ)` vanishes off `E + δ(-1,1)` (R6).
* "Here `𝒟_M` is defined by (3.4) on the interval `I + [-δ_0, δ_0]`": every `D` with `IsDiffusionMatrix P Φ λ (D λ)`
  for `λ ∈ [a - δ₀, b + δ₀]` (characterization; no interval enters it, which is §3.5; unique, `QD.DMIndepClaim.Stmt`;
  it exists for `M` above the threshold of Proposition 3.6 on that interval).

Uses: Theorem 3 (Borel–Cantelli over integers `n`, the second estimate and the first for second
moments), Theorem 1, Theorem 2 (on `I'` with `χ = θ`, `l = 0` and `δ_0`, the first estimate at the energies `E_k`
with width `δ_0`).

Not vacuous: constant conductances, `I = {0}`, `δ₀ = 1/2`, any nonzero bump `χ`, `l = 0`. -/
def Stmt : Prop :=
  ∀ (μc : Measure Cond) (cstar : ℝ) (R : ℕ), IsAdmissibleLaw μc cstar R →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Ioo (-1) 1 → χ ≠ 0 →
  ∀ l : ℕ, ∀ δ₀ : ℝ, 0 < δ₀ → δ₀ ≤ 1 → -2 < a - 3 * δ₀ → b + 3 * δ₀ < 2 →
  ∃ c C M₀ : ℝ, 0 < c ∧ 0 < C ∧ ∃ CM : ℕ → ℝ, ∀ M : ℕ, M₀ ≤ M → ∃ r₀ : ℕ, ∀ r : ℕ, r₀ ≤ r →
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
    P.map cf = μc → IsConditionalHamiltonian M P cf H →
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
    ∀ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, (∀ s ∈ Set.Icc (a - δ₀) (b + δ₀), IsDiffusionMatrix P Φ s (D s)) →
      P {w | ¬ ∀ E ∈ Set.Icc a b, ∀ δ ∈ Set.Icc ((r : ℝ) ^ 2)⁻¹ δ₀, ∀ x₀ : Site, Site.norm x₀ ≤ r →
          ∀ t : ℝ, |t| ≤ 1 → ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
            0 < filterMass (Φ w) χ E δ ψ ∧
            ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw (Φ w) χ E δ r t ψ) ≤ ENNReal.ofReal (CM M) ∧
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus (Φ w) ψ μ →
              dBL (positionLaw (Φ w) χ E δ r t ψ) (mixtureComparison (Φ w) μ χ E δ ψ x₀ D r t) ≤
                C / Real.sqrt ((r : ℝ) ^ 2 * δ) + CM M * (r : ℝ) ^ (-c)} ≤
        ENNReal.ofReal (CM M * (r : ℝ) ^ (-3 : ℝ))

end QD.Preparations
