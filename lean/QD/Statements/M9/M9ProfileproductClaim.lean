module

public import QD.Defs.Setting.Inputs

/-!
# Claim `M9ProfileproductClaim` (product of profiles): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M9ProfileproductClaim

/-- **Claim `M9ProfileproductClaim`** ((14.31)), proof of Lemma 14.17: "The longer of the two distances
gives `p_J(x,u)p_J(u,y) ≤ Cp_J(x,y)(p_J(x,u) + p_J(u,y))`."

Clause map: for every profile constant `C_pr > 0` and order `q ≥ 0` (used at `q_mid`) there is `C`, uniform in `J > 0` and the
sites. Not vacuous. Uses: Lemma 14.17, Lemma 14.19. Words: `|x - y| ≤ 2 max(|x - u|, |u - y|)` and monotonicity. -/
def Stmt : Prop :=
  ∀ Cpr q : ℝ, 0 < Cpr → 0 ≤ q →
  ∃ C : ℝ, ∀ J : ℝ, 0 < J → ∀ x u y : Fin 3 → ℤ,
    profile Cpr q J x u * profile Cpr q J u y ≤ C * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y)

end QD.M9ProfileproductClaim
