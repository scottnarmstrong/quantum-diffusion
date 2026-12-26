module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Monotone.Basic

/-!
# Lemma 14.8, Step 1: the chain of lengths

"Start at the first level `J_- ≥ Θ^{b₀}` if `Θ^{b₀} > J₀`. Otherwise start at `Θ^{b₀}`, followed by `J₀` if strictly larger.
Continue through successive levels up to `J_{j-1}`. … There are `O(1 + log Θ)` steps."

In logarithms: `log J_i = m B^i` (`m = M^{0.9}`) and `x = b₀ log Θ`. `IsChain m B x j K lam` says that `lam k` (`k < K`) are
the logarithms of the successive `J_-`: every step is either a level step from `J_i`, `i < j` (followed by `J_{i+1}`, or by
the final cube when `i + 1 = j`), or the first step from `Θ^{b₀} < J₀`, followed by `J₀`. `exists_chain` builds it. (Here
`Θ^{b₀} = J₀` counts as the level `J₀`.) The number of steps is at most `j + 1`.
-/

@[expose] public section

namespace QD.M9Transport

/-- The logarithms `lam k` of the lengths `J_-` of the chain, `k < K`. -/
def IsChain (m B x : ℝ) (j K : ℕ) (lam : ℕ → ℝ) : Prop :=
  1 ≤ K ∧ K ≤ j + 1 ∧ (∀ k < K, x ≤ lam k) ∧ lam 0 ≤ B * x ∧
  ∀ k < K, (∃ i < j, lam k = m * B ^ i ∧ (k + 1 < K → lam (k + 1) = m * B ^ (i + 1)) ∧ (k + 1 = K → i + 1 = j)) ∨
    (k = 0 ∧ lam 0 = x ∧ x < m ∧ 1 < K ∧ lam 1 = m)

/-- The chain when `Θ^{b₀} < J₀`: the first step from `Θ^{b₀}`, then all levels `J₀, …, J_{j-1}`. -/
lemma isChain_of_lt {m B x : ℝ} {j : ℕ} (hj : 1 ≤ j) (hB : 1 ≤ B) (hx : 0 ≤ x) (hxm : x < m) :
    IsChain m B x j (j + 1) (fun k => if k = 0 then x else m * B ^ (k - 1)) := by
  have hm : 0 < m := hx.trans_lt hxm
  refine ⟨by omega, le_rfl, fun k _ => ?_, ?_, fun k hk => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · simp only [Nat.pos_iff_ne_zero.1 hk0, ite_false]
      exact hxm.le.trans (le_mul_of_one_le_right hm.le (one_le_pow₀ hB))
  · simp only [ite_true]
    exact le_mul_of_one_le_left hx hB
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · right
      simp only [ite_true, Nat.one_ne_zero, ite_false, Nat.sub_self, pow_zero, mul_one]
      exact ⟨trivial, trivial, hxm, by omega, trivial⟩
    · left
      refine ⟨k - 1, by omega, by simp [Nat.pos_iff_ne_zero.1 hk0], fun _ => ?_, fun h => by omega⟩
      simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      congr 2
      omega

/-- The chain when `Θ^{b₀} ≥ J₀`: the levels from the first `J_{i₀} ≥ Θ^{b₀}` up to `J_{j-1}`. -/
lemma exists_chain_of_le {m B x : ℝ} {j : ℕ} (hj : 1 ≤ j) (hB : 1 ≤ B) (hm : 0 < m) (hmx : m ≤ x)
    (hxj : x ≤ m * B ^ (j - 1)) : ∃ K lam, IsChain m B x j K lam := by
  classical
  have hex : ∃ i, x ≤ m * B ^ i := ⟨j - 1, hxj⟩
  set i₀ := Nat.find hex with hi₀
  have hi₀j : i₀ ≤ j - 1 := Nat.find_min' hex hxj
  have hxi₀ : x ≤ m * B ^ i₀ := Nat.find_spec hex
  refine ⟨j - i₀, fun k => m * B ^ (i₀ + k), ⟨by omega, by omega, fun k _ => ?_, ?_, fun k hk => Or.inl ?_⟩⟩
  · exact hxi₀.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (by omega)) hm.le)
  · simp only [add_zero]
    rcases Nat.eq_zero_or_pos i₀ with h0 | h0
    · rw [h0, pow_zero, mul_one]
      exact hmx.trans (le_mul_of_one_le_left (hm.le.trans hmx) hB)
    · have hlt : ¬ x ≤ m * B ^ (i₀ - 1) := Nat.find_min hex (by omega)
      push Not at hlt
      have e : m * B ^ i₀ = B * (m * B ^ (i₀ - 1)) := by
        rw [← mul_assoc, mul_comm B m, mul_assoc, ← pow_succ']
        congr 2
        omega
      rw [e]
      exact mul_le_mul_of_nonneg_left hlt.le (by linarith)
  · refine ⟨i₀ + k, by omega, rfl, fun _ => by rw [add_assoc], fun h => by omega⟩

/-- **The chain exists** below `j` as soon as `x ≤ log J_{j-1}`. -/
theorem exists_chain {m B x : ℝ} {j : ℕ} (hj : 1 ≤ j) (hB : 1 ≤ B) (hm : 0 < m) (hx : 0 ≤ x)
    (hxj : x ≤ m * B ^ (j - 1)) : ∃ K lam, IsChain m B x j K lam := by
  rcases lt_or_ge x m with h | h
  · exact ⟨_, _, isChain_of_lt hj hB hx h⟩
  · exact exists_chain_of_le hj hB hm h hxj

end QD.M9Transport
