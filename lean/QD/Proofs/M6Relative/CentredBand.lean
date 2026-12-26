module

public import QD.Defs.M3.Band
public import QD.Statements.M7.M7aExpConjClaim
public import QD.Lib.BlockDecay
public import QD.Lib.BandApprox

/-!
# Lemma 10.7, Step 3: band approximations of the resolvent

The input `M3.HasBlockSumBandApprox` of Lemma 7.10 from bounds on the blocks beyond a width `w` (truncation to the blocks
within `w`), and at the larger distance from exponential conjugation (`M7aExpConjClaim`): every block of a shifted resolvent with
`‖G‖ ≤ b₂` and off-diagonal input blocks of norm `≤ b₁` beyond `w` is at most `2b₂exp(-cw/(1+b₁b₂))`, so both absolute block sums
beyond `w` are at most `|Λ|·2b₂exp(-cw/(1+b₁b₂))`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M6Relative

open QD.Lib.BandApprox

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Exponential conjugation** (`M7aExpConjClaim`) for the shifted resolvent of a range-one input with off-diagonal blocks of
norm
at most `b₁` and `‖G‖ ≤ b₂`: both absolute block sums beyond `w ≥ 0` are at most `|Λ|·2b₂exp(-cw/(1+b₁b₂))`. -/
theorem hasBlockSumBandApprox_shiftedResolvent (hE : QD.M7aExpConjClaim.Stmt) :
    ∃ c : ℝ, 0 < c ∧ ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), IsRangeOne H →
      ∀ (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ), IsUnit (shiftedArg H S s z g) →
      ∀ b₁ b₂ w : ℝ, 0 ≤ b₁ → 0 < b₂ → 0 ≤ w →
        ‖H - Matrix.of (fun p q : Λ × Fin M => if p.1 = q.1 then H p q else 0)‖ ≤ b₁ →
        ‖shiftedResolvent H S s z g‖ ≤ b₂ →
        M3.HasBlockSumBandApprox w (Fintype.card Λ * (2 * b₂ * Real.exp (-(c * w) / (1 + b₁ * b₂))))
          (shiftedResolvent H S s z g) := by
  obtain ⟨c, hc, hE'⟩ := hE
  refine ⟨c, hc, fun Λ M H hH S s z g hu b₁ b₂ w hb₁ hb₂ hw hoff hres => ?_⟩
  refine hasBlockSumBandApprox_of_uniform (by positivity) fun x y hxy => ?_
  refine (QD.Lib.BlockDecay.exp_block_le (cE := c) (fun Λ M Z b₁ b₂ h1 h2 h3 h4 h5 h6 y₀ => hE' Λ M Z b₁ b₂ h1 h2 h3 h4 h5 h6 y₀)
    hH S s z g hu hb₁ hb₂ hoff hres x y).trans ?_
  have hd : 0 < 1 + b₁ * b₂ := by positivity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
  rw [div_le_div_iff_of_pos_right hd, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left hxy.le hc.le

end QD.M6Relative
