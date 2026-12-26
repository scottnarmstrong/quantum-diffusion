module

public import QD.Defs.M2.Directions

/-!
# A Brownian family for a filtration is Brownian for its right-continuous regularization
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.BrownianRightCont

/-- **Brownian motion stays Brownian for `ℱ_{t+}`.** If `W` is a Brownian family for `ℱ`, it is one for `ℱ₊ = ℱ.rightCont`,
`ℱ_{t+} = ⋂_{u > t} ℱ_u`: the increments after `t` are independent of `ℱ_{t+}` (and `W` is still adapted).

Source: Karatzas–Shreve, Prop. 2.7.7 and Thm. 2.7.9 (the augmented filtration is right-continuous and `W` is Brownian for it);
Revuz–Yor, Ch. III, Prop. (2.10). Proof idea: `W_{t+u} - W_t = lim_{ε↓0} (W_{t+u} - W_{t+ε})` almost surely by continuity, and each
`W_{t+u} - W_{t+ε}` is independent of `ℱ_{t+ε} ⊇ ℱ_{t+}`.

Clause map (textbook clause; Lean form; difference and reason):
* "`W` Brownian for `(ℱ_t)`": `IsBrownianFamily P ℱ W` (any index type; the paper's lattice family).
* "`W` Brownian for `(ℱ_{t+})`": `IsBrownianFamily P ℱ.rightCont W` (Mathlib's `Filtration.rightCont`). No completion: the
  statement is about `ℱ₊` itself.

Uses: Definition 8.10 ("Testing for strict violations at rational times … gives a stopping time in the right-continuous
filtration"): the exit time is a stopping time for `ℱ₊` only, and the Itô-calculus statements (`ItoFormula`,
`SupermartingaleMaximal`, `ItoIntegralExists`) are then applied with the filtration `ℱ₊`, which this statement makes legitimate.
The same for the stopping times of §10.2 and §13.2. -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (κ : Type) (W : κ → ℝ≥0 → Ω → ℝ),
    IsBrownianFamily P ℱ W → IsBrownianFamily P ℱ.rightCont W

end QD.BrownianRightCont
