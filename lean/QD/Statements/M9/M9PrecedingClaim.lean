module

public import QD.Defs.M9.Parameters

/-!
# Claim `M9PrecedingClaim` (the preceding level `J_-`): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M9PrecedingClaim

/-- **Claim `M9PrecedingClaim`**, §14.3: "When testing at a length `ℓ ≤ Θ` on a side
`ℓ ≤ n' ≤ ℓ^{B²/b₃}`. For `ℓ ≥ J₀^{b₃}` take the largest level `J_- ≤ ℓ^{1/b₃}`. Then `ℓ^{1/(b₃B)} < J_- ≤ ℓ^{1/b₃}`,
`J_-^{90} ≤ n' ≤ J_-^{B³}`. This is an earlier level since `J^{1/B}` exceeds every fixed power of `Θ`, uniformly for
`log J ≥ BM^{0.9}`."

Clause map: `M ≥ 1`, `B > 1`, `b₃ ≥ 90` (true for (14.3), `b₃ > 2.6·10^{20}`); for `ℓ ≥ J₀^{b₃}`: there is exactly one
`j` with `QD.IsLargestLevelBelow M B (ℓ^{1/b₃}) j` (existence and uniqueness), and for it
`ℓ^{1/(b₃B)} < J_j ≤ ℓ^{1/b₃}` and every `n'` with `ℓ ≤ n' ≤ ℓ^{B²/b₃}` has `J_j^{90} ≤ n' ≤ J_j^{B³}`. "earlier level": for
every `C_cnt > 0` there is `M₀` such that for `M ≥ M₀`, a level `k ≥ 1` and `ℓ ≤ Θ = C_cnt log J_k`, the index `j < k`.
Not vacuous: `ℓ = J₀^{b₃}` gives `j = 0`. Uses: Lemma 14.4, Lemma 14.5, Lemma 14.8. Words: `log J_i = B^iM^{0.9}`. -/
def Stmt : Prop :=
  ∀ (M : ℕ) (B b₃ : ℝ), 1 ≤ M → 1 < B → 90 ≤ b₃ →
  (∀ ℓ : ℝ, lengthJ M B 0 ^ b₃ ≤ ℓ →
    (∃! j : ℕ, IsLargestLevelBelow M B (ℓ ^ (1 / b₃)) j) ∧
    ∀ j : ℕ, IsLargestLevelBelow M B (ℓ ^ (1 / b₃)) j →
      ℓ ^ (1 / (b₃ * B)) < lengthJ M B j ∧ lengthJ M B j ≤ ℓ ^ (1 / b₃) ∧
      ∀ n' : ℝ, ℓ ≤ n' → n' ≤ ℓ ^ (B ^ 2 / b₃) → lengthJ M B j ^ (90 : ℝ) ≤ n' ∧ n' ≤ lengthJ M B j ^ (B ^ 3)) ∧
  ∀ Ccnt : ℝ, 0 < Ccnt → ∃ M₀ : ℕ, ∀ M' : ℕ, M₀ ≤ M' → ∀ k : ℕ, 1 ≤ k →
    ∀ ℓ : ℝ, lengthJ M' B 0 ^ b₃ ≤ ℓ → ℓ ≤ countTheta Ccnt (lengthJ M' B k) →
    ∀ j : ℕ, IsLargestLevelBelow M' B (ℓ ^ (1 / b₃)) j → j < k

end QD.M9PrecedingClaim
