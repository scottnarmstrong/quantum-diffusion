module

public import QD.Statements.Exist.ExistLag
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Proof of `ExistLag` (§18.5)

`B^{-j} = (B⁻¹)^j` tends to zero because `B > 1`, so some `j ≥ 1` satisfies the lag condition. The least such `j` is the lag
index, and two least elements coincide.
-/

public section

namespace QD.ExistLag

/-- **`ExistLag`**: the lag index `j₀` exists and is unique. -/
theorem proof : Stmt := by
  classical
  intro B β hB hβ l
  have hex : ∃ j : ℕ, 1 ≤ j ∧ lagCond B β l j := by
    have hc : (0 : ℝ) < 1 + 3 * ((l : ℝ) + 2) ^ 3 := by positivity
    have hB1 : B⁻¹ < 1 := inv_lt_one_of_one_lt₀ hB
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos (div_pos hβ (by norm_num : (0 : ℝ) < 10 ^ 5)) hc) hB1
    refine ⟨n + 1, Nat.succ_pos n, ?_⟩
    unfold lagCond
    rw [Real.rpow_neg (zero_lt_one.trans hB).le, Real.rpow_natCast, ← inv_pow, ← lt_div_iff₀ hc]
    exact (pow_le_pow_of_le_one (inv_nonneg.2 (zero_lt_one.trans hB).le) hB1.le n.le_succ).trans_lt hn
  have hfind : IsLagIndex B β l (Nat.find hex) :=
    ⟨(Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hlt hcond => Nat.find_min hex hlt ⟨hj, hcond⟩⟩
  refine ⟨Nat.find hex, hfind, fun k hk => le_antisymm ?_ (Nat.find_min' hex ⟨hk.1, hk.2.1⟩)⟩
  exact not_lt.1 fun hlt => hk.2.2 _ hfind.1 hlt hfind.2.1

end QD.ExistLag
