module

public import QD.Lib.M9FullCore.G2

/-!
# Lemma 14.20: (G2) on the full cube at `E` (Step 4)

"(G2) follows on the full cube from (G2) on the subcubes, the comparisons `J^{-7}` of
Proposition 12.1 and the agreement of Lemma 6.17". `g2_full`: (G2) on every box of the cube with sides
at least `ℓ` from its small boxes (sides in `[ℓ, 2ℓ]`), each inside a subcube with root mean square and excesses at most `a₀`
there and with the trace field, the diagonal block norms and the inverse imaginary parts within `ξ` (`G2.g2_of_local`).
`inv_sub_le`: `|a⁻¹ - b⁻¹| ≤ |a - b|/c²` for `a, b ≥ c > 0`.
-/

@[expose] public section

open scoped Matrix

namespace QD.Lib.M9FullCore

variable {Λ₁ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- `|a⁻¹ - b⁻¹| ≤ |a - b|/c²` for `a, b ≥ c > 0`. -/
lemma inv_sub_le {a b c : ℝ} (hc : 0 < c) (ha : c ≤ a) (hb : c ≤ b) : |a⁻¹ - b⁻¹| ≤ |a - b| / c ^ 2 := by
  have ha0 : 0 < a := hc.trans_le ha
  have hb0 : 0 < b := hc.trans_le hb
  rw [inv_sub_inv ha0.ne' hb0.ne', abs_div, abs_of_pos (mul_pos ha0 hb0), abs_sub_comm]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by nlinarith)

/-- **(G2) on the full cube** from its small boxes. -/
theorem g2_full (S : Matrix Λ₁ Λ₁ ℝ) {Cemp J E a₀ ξ : ℝ} (hℓ : 0 < ellOf J) (ha₀ : 0 ≤ a₀) (hξ : 0 ≤ ξ)
    (H : Matrix (Λ₁ × Fin M) (Λ₁ × Fin M) ℂ) (g₁ : Λ₁ → ℂ)
    (hloc : ∀ lo hi : Fin 3 → ℤ, lo ≤ hi → box lo hi ⊆ Λ₁ →
      (∀ i, (ellOf J : ℤ) ≤ boxSide lo hi i ∧ boxSide lo hi i ≤ 2 * ellOf J) →
      ∃ (Λ₂ : Finset (Fin 3 → ℤ)) (h : Λ₂ ⊆ Λ₁) (g₂ : Λ₂ → ℂ) (G₂ : Matrix (Λ₂ × Fin M) (Λ₂ × Fin M) ℂ),
        box lo hi ⊆ Λ₂ ∧ rmsDeviation (box lo hi) g₂ (mscBoundary E) ≤ a₀ ∧
        ExcessesAtMost Cemp a₀ (box lo hi) G₂ g₂ ∧
        ∀ x : Λ₂, x.1 ∈ box lo hi → ‖g₁ ⟨x.1, h x.2⟩ - g₂ x‖ ≤ ξ ∧
          |matOpNorm (block (shiftedResolvent H S (timeOf J) (E : ℂ) g₁) ⟨x.1, h x.2⟩ ⟨x.1, h x.2⟩) -
            matOpNorm (block G₂ x x)| ≤ ξ ∧
          |((g₁ ⟨x.1, h x.2⟩).im)⁻¹ - ((g₂ x).im)⁻¹| ≤ ξ) :
    RegularG2 S Cemp J E (a₀ + ξ) H g₁ := by
  intro Q hQ hbox
  exact g2_of_local hℓ hbox (mscBoundary E) ha₀ hξ g₁ _
    (fun lo hi hlh hsub hs => hloc lo hi hlh (hsub.trans hQ) hs)

end QD.Lib.M9FullCore
