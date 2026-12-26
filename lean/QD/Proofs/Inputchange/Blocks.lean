module

public import QD.Proofs.Inputchange.Decay
public import QD.Lib.BlockDecay
public import QD.Lib.BlockNorm

/-!
# Proposition 12.3: decay of the resolvent blocks, of `X⁺⁺` and of the inverse Jacobian (Step 1, proof of Proposition 12.3)

"Conjugate `G⁻¹` by the exponential of the distance from a site … Thus the blocks of `G` are bounded by
`2J³ exp(-cJ^{-4}|x-y|_∞)`" (`QD.Lib.BlockDecay.exp_block_le` with `M7aExpConjClaim`, `QD.Lib.ExpConj.proof`). An entry of
`𝒳(Z, Z')` is a normalized trace of `Z_{xy} Z'_{yx}`, so the entries of `X⁺⁺ = 𝒳(G, G)` decay at twice the rate, and those of
`X⁺⁺ S` at the same rate up to the factor `e^β` (the walk has range one). The paper then truncates the Neumann series of
`𝓘 = (1 - τX⁺⁺S)⁻¹`; here `Decay.inv_entry_le` gives the entrywise decay of `𝓘` directly (`jac_inv_entry_le`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A normalized trace is at most the operator norm. -/
lemma norm_normTrace_le (C : Matrix (Fin M) (Fin M) ℂ) : ‖(M : ℂ)⁻¹ * ∑ a, C a a‖ ≤ ‖C‖ := by
  rcases Nat.eq_zero_or_pos M with hM | hM
  · subst hM
    simp
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ (by exact_mod_cast hM)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => QD.Lib.Walk.norm_entry_le_norm C a a).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- An entry of `𝒳(Z, Z')` is at most `‖Z_{xy}‖ ‖Z'_{yx}‖`. -/
lemma norm_twoRes_apply_le (Z Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes Z Z' x y‖ ≤ ‖block Z x y‖ * ‖block Z' y x‖ := by
  have e : twoRes Z Z' x y = (M : ℂ)⁻¹ * ∑ a, (block Z x y * block Z' y x) a a := by
    simp only [twoRes, block, Matrix.mul_apply]
  rw [e]
  exact (norm_normTrace_le _).trans (norm_mul_le _ _)

end QD.Inputchange
