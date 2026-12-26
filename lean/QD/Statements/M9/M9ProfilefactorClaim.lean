module

public import QD.Defs.Setting.Inputs

/-!
# Claim `M9ProfilefactorClaim` (comparison of profile weights): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M9ProfilefactorClaim

/-- **Claim `M9ProfilefactorClaim`**, §14.3: "For a required profile with scale `b_q h`, an available order
`q₁ ≥ q` with scale `b'h` introduces the fixed factor `max(1, b'/b_q)^{q/2}` in front of `J_-^{25}`, by comparison of the two
weights."

Clause map: the weights of the profile (`QD.profile`, §3.1) at distance `d ≥ 0`: `(1 + d)^{-1/2}(1 + d/(b'h))^{-q₁/2} ≤
max(1, b'/b_q)^{q/2} (1 + d)^{-1/2}(1 + d/(b_q h))^{-q/2}` for `b_q, b', h > 0`, `0 ≤ q ≤ q₁`; with the profile's scales
`b_q = C_pr q`, `b' = C_pr q₁` this is `QD.profile C_pr q₁ h ≤ max(1, q₁/q)^{q/2} QD.profile C_pr q h` (second conjunct). The factor
`J_-^{25}` multiplies both sides. Not vacuous: all numbers allowed. Uses: Lemma 14.4, Lemma 14.17, Lemma 14.18. -/
def Stmt : Prop :=
  (∀ bq b' h q q₁ d : ℝ, 0 < bq → 0 < b' → 0 < h → 0 ≤ q → q ≤ q₁ → 0 ≤ d →
    (1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / (b' * h)) ^ (-(q₁ / 2)) ≤
      max 1 (b' / bq) ^ (q / 2) * ((1 + d) ^ (-(1 / 2 : ℝ)) * (1 + d / (bq * h)) ^ (-(q / 2)))) ∧
  ∀ Cpr q q₁ h : ℝ, 0 < Cpr → 0 < q → q ≤ q₁ → 0 < h → ∀ x y : Fin 3 → ℤ,
    profile Cpr q₁ h x y ≤ max 1 (q₁ / q) ^ (q / 2) * profile Cpr q h x y

end QD.M9ProfilefactorClaim
