module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Gluing the stretches: the inhomogeneous term of Grönwall (proof of Lemma 13.9)

"Apply Gronwall's inequality to the integral form of (13.23) in the maximum norm after division by `Im g_{s₀}`, including the
jumps in the inhomogeneous term."

Deterministic part. The times `c₀ ≤ c₁ ≤ … ≤ c_k` cut `[c₀, c_k]` into stretches. If on each stretch the right values satisfy
`|Δ_t - Δ_{c_i} - ∫_{c_i}^t AΔ| ≤ e_i w` for `c_i ≤ t < c_{i+1}`, and at its end (left limit and jump together)
`|Δ_{c_{i+1}} - Δ_{c_i} - ∫_{c_i}^{c_{i+1}} AΔ| ≤ (e_i + j_i)w`, and `|Δ_{c₀}| ≤ dw`, then the inhomogeneous term
`F_t = Δ_t - ∫_{c₀}^t AΔ` of `row_gronwall` satisfies `|F_t| ≤ (d + ∑ᵢ(e_i + j_i))w` on `[c₀, c_k]` (`glue_bound`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Tail

variable {σ : Type*} [Fintype σ]

lemma mono_of_succ {c : ℕ → ℝ} {k : ℕ} (hc : ∀ i < k, c i ≤ c (i + 1)) {i i' : ℕ} (hii : i ≤ i') (hi' : i' ≤ k) :
    c i ≤ c i' := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (Nat.le_of_succ_le hi')).trans (hc m hi')

end QD.M8Tail
