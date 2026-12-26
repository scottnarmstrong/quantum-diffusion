module

public import QD.Defs.M12.Packets
public import QD.Defs.M12.Coefficients

/-!
# Lemma 17.4: the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff

namespace QD.M12Recovery

/-- **Lemma 17.4** (definitions §17.3; proof Lemma 17.4, §17.4).

Clause map (paper clause; Lean form; difference and reason):

* Data: `c_*`, the interval `I` through `v_0 = min_I v_* ∈ (0, 1]` (the only way `I` enters; the statement is for
  every `v₀ ∈ (0,1]`, which contains every `I`), and "a real smooth function `f_0` supported in the unit ball with `‖f_0‖_{L²} =
  1`": `ContDiff ℝ ∞ f₀`, `tsupport f₀ ⊆ closedBall 0 1`, `∫ f₀² = 1`.
* "There exist `R ≥ 1` and `C < ∞` depending only on `c_*`, `I` and `f_0`": `∃ R C` after `c_*, v₀, f₀`.
* "for every `v_* ∈ [v_0, 1]` and both pairs satisfying (17.13)": `QD.InCoeffRange c_* ρ a` and the same for `(ρ', a')`.
* (17.21) `|ρ-ρ'| + ‖a-a'‖ ≤ C‖Φ_{R,v_*}(ρ,a) - Φ_{R,v_*}(ρ',a')‖_∞`: the sup norm over the seven frequencies
  `QD.packetFrequency` of `QD.packetAverage`, `‖·‖ = matOpNorm`. Added: the integrands of the seven averages are integrable (no
  junk integral).

Satisfiable: e.g. `f₀` a normalized smooth bump; `(ρ, a) = (1, ¼Id)` is in the range for `c_* ≤ 1/12`.

Uses: Proposition 17.2 (comparison of two lengths and two energies through the packets), Proposition 3.6.

Words of the paper's proof: the reciprocal symbol is a quadratic polynomial; its values on `𝒦` determine it; compactness of
(17.13) and continuity in `R`; the averages converge to the values as `R → ∞`; injectivity and a quantitative inverse. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ v₀ : ℝ, 0 < v₀ → v₀ ≤ 1 →
  ∀ f₀ : EuclideanSpace ℝ (Fin 3) → ℝ, ContDiff ℝ ∞ f₀ → tsupport f₀ ⊆ Metric.closedBall 0 1 → ∫ x, f₀ x ^ 2 = 1 →
  ∃ R C : ℝ, 1 ≤ R ∧
  ∀ v : ℝ, v₀ ≤ v → v ≤ 1 →
  ∀ (ρ ρ' : ℝ) (a a' : Matrix (Fin 3) (Fin 3) ℝ), InCoeffRange cstar ρ a → InCoeffRange cstar ρ' a' →
    (∀ k : Fin 7, Integrable (fun ξ' => responseSymbol v ρ a (packetFrequency k + R⁻¹ • ξ') *
        ‖fourierR3 (fun x => (f₀ x : ℂ)) ξ'‖ ^ 2)) ∧
    |ρ - ρ'| + matOpNorm (a - a') ≤
      C * ⨆ k : Fin 7, |packetAverage v f₀ R ρ a (packetFrequency k) - packetAverage v f₀ R ρ' a' (packetFrequency k)|

end QD.M12Recovery
