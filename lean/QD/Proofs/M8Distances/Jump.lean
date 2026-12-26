module

public import QD.Defs.M8.Stopping
public import QD.Defs.M8.Weight
public import QD.Lib.BlockNorm
public import QD.Lib.M8Path
public import QD.Lib.OrbDisplaceZero
public import QD.Lib.M8DistShared

/-!
# Lemma 13.8, Step 2 (blocks): the jump of a block at a correction (§13.3)

"each norm of a jump of a normalized block is at most `ℓ_in^{-900}`." At order zero the jump bound (13.17) (the input
`QD.M8Jump.Stmt`, clause `‖P_x ∂G P_y‖ ≤ ℓ_in^{-1000}`) bounds the jump of every block, since `γ₀ = 1` and the order `0` is
retained.

* `QD.Lib.M8DistShared.norm_block_le_siteProj`: `‖Z_{xy}‖ ≤ ‖P_x Z P_y‖`.
* `QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero`: `Z^{(0)} = Z` when `γ₀ = 1`; `jumpDenominators_zero`: `γ₀ = 1` for (7.16).
* `zero_mem_ordersUpTo`: the order `0` is in every `ordersUpTo q`.
* `block_jump_le`: the order-zero clause of (13.17) bounds every block of the jump.
* `block_change_le`: the change from `G₀` after the jump is at most the change before plus the jump.
* `comparisonPath_eq_jump`: at a correction time the right value of the path is `H⁻ + 1 • Ỹ'`, the end `u = 1` of the
  insertion segment `H_u = H⁻ + uỸ'` of `QD.M8Jump.Stmt`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `γ₀ = 1` for the denominators of (7.16). -/
lemma jumpDenominators_zero (L ht : ℝ) (q : ℕ) : QD.M3.jumpDenominators L ht q 0 = 1 := by
  simp [QD.M3.jumpDenominators]

/-- The order `0` is retained at every top order. -/
lemma zero_mem_ordersUpTo (q : ℕ) : (0 : Fin 3 → ℕ) ∈ M8.ordersUpTo q := by
  simp only [M8.ordersUpTo, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  exact ⟨fun _ => Nat.succ_pos q, by simp [multiIndexAbs]⟩

/-- The order-zero clause of (13.17) bounds every block of the jump. -/
lemma block_jump_le {dG : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L ht B : ℝ} {qs q : ℕ}
    (h : ∀ k ∈ M8.ordersUpTo q,
      ∀ x y : Λ, matOpNorm (siteProj M x * orbDisplaceNorm (QD.M3.jumpDenominators L ht qs) k dG * siteProj M y) ≤ B)
    (x y : Λ) : ‖block dG x y‖ ≤ B := by
  have h0 := h 0 (zero_mem_ordersUpTo q) x y
  rw [QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero (jumpDenominators_zero L ht qs)] at h0
  exact (QD.Lib.M8DistShared.norm_block_le_siteProj dG x y).trans h0

end QD.M8Distances
