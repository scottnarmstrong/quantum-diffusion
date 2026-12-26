module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk

/-!
# Text claim `M1NormsClaim` ((5.31) and the inverse energy): the exact statement

Source: §5.5.
-/

@[expose] public section

open scoped Matrix

namespace QD.M1NormsClaim

/-- **Text claim `M1NormsClaim`**, §5.5.

Setting: a box `Λ = box lo hi` with every side `≤ n` (`n` the largest side or any bound for it), (C3) with `c_*`,
`S = walkMatrix c Λ`; `ℰ_{τ,a} = energyForm S τ a`, `‖·‖_{τ,a} = relNorm ℰ_{τ,a}`. Constant `C`: `∀ c_*, ∃ C`. It comes from the
spectral gap `u ≥ cn^{-2}` of `Id - S` on `𝟙^⊥` ((5.13), Step 1 of Lemma 5.5), which on a box is governed by the largest
side: no aspect-ratio bound is needed (the convention of §5.2 would allow one; dropping it strengthens the claim, and the
user Lemma 6.15 takes `C` depending only on `c_*`, `QD.M2Mesh.Stmt`).

Clause map (paper clause; Lean form; difference and reason):
* "If `|Δ| ≥ n^{-2}`, then `‖ℰ_τ^{-1}‖ ≤ 1 + τn²`" (§5.5): for `a ≥ n^{-2}`, `τ ≥ 0`: `ℰ_{τ,a}` invertible and
  `‖ℰ_{τ,a}⁻¹‖ ≤ 1 + τn²`.
* "For every `Δ`, the inverse on `𝟙^⊥` has norm at most `1 + Cτn²`": for `a ≥ 0`, `τ ≥ 0`, `a + τ > 0`, as a quadratic
  form bound: `‖f‖² ≤ (1 + Cτn²) Re⟨f, ℰ_{τ,a}f⟩` for every complex `f` with `∑ f = 0` (`ℰ` is Hermitian and leaves `𝟙^⊥`
  invariant, so this is the norm of the inverse on `𝟙^⊥`).
* (5.31): "for `a ≥ 0` and `0 ≤ τ' ≤ τ` with `a + τ' > 0`, `‖Y‖_{τ,a} ≤ (1 + Cτn²)‖Y‖`,
  `‖Y‖_{τ,a} ≤ (1 + Cn²(τ - τ'))‖Y‖_{τ',a}` if both sums of `Y` vanish, and the first bound holds for every `Y` if `a ≥ n^{-2}`":
  `HasZeroSums Y →` both bounds; `n^{-2} ≤ a →` the first bound for every `Y`.

Uses: Lemma 14.13 ("relative norm at most `Cn^{-95}` by (5.31)"), Lemma 6.15
(proof of Corollary 6.11, 587: "By (5.31), applied to `D(s')` and to `D(s) - D(s')`").

Not vacuous: any box, `a = 1`, `τ = τ' = 0`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ C : ℝ, 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), ∀ lo hi : Fin 3 → ℤ, ∀ n : ℕ,
    lo ≤ hi → Λ = box lo hi → (∀ i, boxSide lo hi i ≤ n) →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ a τ τ' : ℝ, 0 ≤ a → 0 ≤ τ' → τ' ≤ τ → 0 < a + τ' →
    let S := walkMatrix c Λ
    let ℰ := energyForm S τ a
    let ℰ' := energyForm S τ' a
    ((n : ℝ) ^ (-(2 : ℤ)) ≤ a → IsUnit ℰ ∧ matOpNorm ℰ⁻¹ ≤ 1 + τ * n ^ 2) ∧
    (∀ f : Λ → ℂ, ∑ x, f x = 0 → ∑ x, ‖f x‖ ^ 2 ≤ (1 + C * τ * n ^ 2) * (star f ⬝ᵥ (ℰ *ᵥ f)).re) ∧
    (∀ Y : Matrix Λ Λ ℂ, HasZeroSums Y →
      relNorm ℰ Y ≤ ENNReal.ofReal ((1 + C * τ * n ^ 2) * matOpNorm Y) ∧
      relNorm ℰ Y ≤ ENNReal.ofReal (1 + C * n ^ 2 * (τ - τ')) * relNorm ℰ' Y) ∧
    ((n : ℝ) ^ (-(2 : ℤ)) ≤ a → ∀ Y : Matrix Λ Λ ℂ, relNorm ℰ Y ≤ ENNReal.ofReal ((1 + C * τ * n ^ 2) * matOpNorm Y))

end QD.M1NormsClaim
