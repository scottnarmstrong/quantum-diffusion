module

public import QD.Defs.M2.Directions

/-!
# Claim `AugmentBrownian` (a Brownian family stays Brownian for the null-augmented filtration): the exact statement

A general probability fact, of the same kind as `QD.BrownianRightCont`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.AugmentBrownian

/-- **Claim `AugmentBrownian`.** If `W` is a Brownian family for `ℱ`, then for the filtration `ℱᴺ` augmented by the
`P`-null measurable sets, `ℱᴺ_t = ℱ_t ⊔ σ{N ∈ mΩ : P N = 0}`:
1. every family `W'` that is `ℱᴺ`-adapted and almost surely equal to `W` (jointly in the index and the time) is a Brownian
   family for `ℱᴺ`;
2. in particular, `W` with its paths set to zero on one measurable `P`-null set `N` is a Brownian family for `ℱᴺ`.

Not a claim of the paper: measure-theoretic bookkeeping that the proof of Proposition 13.2 (§13.2) needs to pass
from `M8LawClaim`'s triple `(ℱ', Ŵ, Ḣ)` (`M8.IsLawDrift`, where `Ŵ` has continuous paths only almost surely and `Ḣ` is only
adapted) to the regularized triple that `M8CorrectionRuleClaim` assumes: `ℱ'' = ℱ'ᴺ`, `Ŵ'' = 1_{Nᶜ} Ŵ` with every path continuous
(clause 2, with `N` containing the discontinuity set), so that the clause `IsBrownianFamily P' ℱ'' Ŵ''` of `M8.IsLawDrift` holds.
Source: Karatzas–Shreve, Prop. 2.7.7 (Brownian motion stays Brownian for the augmented filtration); Revuz–Yor, Ch. III, §2.

Clause map (textbook clause; Lean form; difference and reason):
* "`W` Brownian for `(ℱ_t)`": `IsBrownianFamily P ℱ W`, any index type `κ` (the users' index is `LatticeDirection M`). No
  countability is needed: the almost sure equality in (1) is assumed jointly in `i` and `t`.
* "the augmented filtration": any filtration `ℱN` with `ℱN t = ℱ t ⊔ generateFrom {N | MeasurableSet[mΩ] N ∧ P N = 0}` for every
  `t` (characterized, not chosen; such a filtration exists since the right side is monotone in `t` and below `mΩ`). This is the
  augmentation by the null sets of `mΩ`, not the completion of `mΩ`: `ℱN` stays a filtration of `mΩ`, as `M8.IsLawDrift` needs.
* (1) "a modification on a null set, adapted to the augmentation": `∀ i t, Measurable[ℱN t] (W' i t)` and
  `∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω`; conclusion `IsBrownianFamily P ℱN W'`.
* (2) "zero the paths on a null set": for `MeasurableSet[mΩ] N` and `P N = 0`,
  `IsBrownianFamily P ℱN (fun i t => Nᶜ.indicator (W i t))` (`W i t ω` off `N`, `0` on `N`).

Uses: the proof of Proposition 13.2 (§13.2), to supply `M8CorrectionRuleClaim`'s regularized triple (note 6).

`IsBrownianReal` and `iIndepFun` pass to an a.s. equal family
(`ae`-congruence of the laws and of independence). (2) `N ∈ ℱN 0 ≤ ℱN t` makes the zeroed family adapted, and it equals `W` off
`N`; apply (1). -/
def Stmt : Prop :=
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ ℱN : Filtration ℝ≥0 mΩ) (κ : Type) (W : κ → ℝ≥0 → Ω → ℝ),
    IsBrownianFamily P ℱ W →
    (∀ t, ℱN t = ℱ t ⊔ MeasurableSpace.generateFrom {N : Set Ω | MeasurableSet[mΩ] N ∧ P N = 0}) →
    (∀ W' : κ → ℝ≥0 → Ω → ℝ, (∀ i t, Measurable[ℱN t] (W' i t)) → (∀ᵐ ω ∂P, ∀ i t, W' i t ω = W i t ω) →
        IsBrownianFamily P ℱN W') ∧
      ∀ N : Set Ω, MeasurableSet[mΩ] N → P N = 0 →
        IsBrownianFamily P ℱN (fun i t => Nᶜ.indicator (W i t))

end QD.AugmentBrownian
