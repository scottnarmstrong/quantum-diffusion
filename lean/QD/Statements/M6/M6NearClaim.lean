module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Directions
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Walk

/-!
# Text claim `M6NearClaim` (the near interval; (10.37)): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal ComplexOrder

namespace QD.M6NearClaim

/-- **Text claim `M6NearClaim`**, §10.5.

The near interval of a pair of sites `(x, y)` is the set of times at which `QD.M6.IsFarTime C_pr q η x y s` fails, i.e.
`C_pr q² h(s) > |x-y|_∞` (§10.2), with `h(s) = heightLength (1 - s) η`, `0 ≤ η ≤ 1`, `s ≥ 0` (so `h ≥ 1/√2`), `f = f_h` of order `q`.

Clause map (paper clause; Lean form; difference and reason):

* "On the near interval `h ≥ c_q(1 + |x-y|_∞)` and `f` is comparable to `(1 + |x-y|_∞)⁻¹` with constants depending on `q`": at every near
  time `s ∈ [0, 1]` with `1 - s + η > 0`: `c_q(1+ℓ) ≤ h(s)` and `c_q(1+ℓ)⁻¹ ≤ f_{h(s)}(x,y) ≤ (1+ℓ)⁻¹`.
* "Thus, using `ds = 2h^{-3}dh`, `∫_near (h/f + h^{3/2}/√f) ds ≤ C_q`" ((10.37)): the integral over the near times in `[0, s₁]` for
  every `s₁ ≤ 1` with `1 - s₁ + η > 0`, a set integral (Lebesgue measure) with integrability added (rule 3). "`C_q` depends only on the
  order in addition to the stated dependence of `C`": `c_q, C_q` after `C_pr, q` only.

Satisfiable and not vacuous: `x = y`.

Uses: Lemma 10.9, Lemma 10.10 (the integrated drift on the near interval).

Words of the paper: `(1 + ℓ/(C_pr qh))^{-q} ≥ (1 + q)^{-q}` for `ℓ < C_pr q²h`; `ds = 2h^{-3}dh`; `∫_{h ≥ c_q(1+ℓ)} (h^{-2}(1+ℓ) +
h^{-3/2}(1+ℓ)^{1/2}) dh ≤ C_q`. -/
def Stmt : Prop :=
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ q : ℝ, 1 ≤ q → ∃ cq Cq : ℝ, 0 < cq ∧ 0 < Cq ∧
  ∀ (η : ℝ) (x y : Fin 3 → ℤ), 0 ≤ η → η ≤ 1 →
    let ℓ : ℝ := supDist x y
    let F : ℝ → ℝ := fun s =>
      heightLength (1 - s) η / M6.sqProfile Cpr q (heightLength (1 - s) η) x y +
        heightLength (1 - s) η ^ (3 / 2 : ℝ) / √(M6.sqProfile Cpr q (heightLength (1 - s) η) x y)
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < 1 - s + η → ¬ M6.IsFarTime Cpr q η x y s →
      cq * (1 + ℓ) ≤ heightLength (1 - s) η ∧ cq / (1 + ℓ) ≤ M6.sqProfile Cpr q (heightLength (1 - s) η) x y ∧
      M6.sqProfile Cpr q (heightLength (1 - s) η) x y ≤ 1 / (1 + ℓ)) ∧
    ∀ s₁ : ℝ, s₁ ≤ 1 → 0 < 1 - s₁ + η →
      let N : Set ℝ := {s | 0 ≤ s ∧ s ≤ s₁ ∧ ¬ M6.IsFarTime Cpr q η x y s}
      IntegrableOn F N ∧ ∫ s in N, F s ≤ Cq

end QD.M6NearClaim
