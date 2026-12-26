module

public import QD.Statements.M9.M9UsesClaim
public import QD.Lib.BoundaryLevels
public import QD.Lib.GoodInitialSigned
public import QD.Lib.RpowEventually

/-!
# Claim `M9UsesClaim`: good data give the initial estimate at `J_j` with error `M^{-0.40}`

§14.17: "By (G5) the initial distance on it is at most `CM^{-0.41} ≤ M^{-0.40}` and the displacement
errors are at most `1/5 < 1/4`." The two powers `C_G M^{-0.41}` and `C_G M^{-0.43}` of (G5) are below `M^{-0.40}` for large `M`;
the rest is `QD.Lib.GoodInitialSigned.initialEstimateUpper_of_goodClauses_signed`.
-/

public section

open Filter

namespace QD.M9UsesClaim

theorem proof : QD.M9UsesClaim.Stmt := by
  intro Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk I hν hB
  have hpow : ∀ e : ℝ, 0.40 < e → ∀ᶠ M : ℕ in atTop, CG * (M : ℝ) ^ (-e) ≤ (M : ℝ) ^ (-0.40 : ℝ) := fun e he => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (QD.Lib.RpowEventually.eventually_const_mul_rpow_lt_mul_rpow CG (a := -e) (b := -0.40) (ε := 1)
        (by linarith only [he]) one_pos)] with M hM
    rw [one_mul] at hM
    exact hM.le
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    ((hpow Numbers.formBoundExp (by norm_num [Numbers.formBoundExp])).and
      (hpow Numbers.sameSignExp (by norm_num [Numbers.sameSignExp])))
  refine ⟨M₀, fun M hM j c Λ n E 𝒢 Z _ => ?_⟩
  intro S J aerr eerr H g gZ hH hr _ _ hsol hG
  exact QD.Lib.GoodInitialSigned.initialEstimateUpper_of_goodClauses_signed hH hr hsol hG
    ((QD.Lib.BoundaryLevels.lengthJ_mono hB.le).2 j) hν (hM₀ M hM).1 (hM₀ M hM).2

end QD.M9UsesClaim
