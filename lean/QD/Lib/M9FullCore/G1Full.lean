module

public import QD.Lib.M9FullCore.Crude
public import QD.Lib.M9FullCore.RefBand
public import QD.Lib.M9FullCore.Shift
public import QD.Lib.M9FullCore.Old

/-!
# Lemma 14.20: (G1), the invertibility, the tails and the displacement at `E` (Step 4)

proof of Lemma 14.20: after Lemma 14.19 on the full cube (old parameter `z₀ = E + iJ^{-10}`) and
Proposition 12.1 back to `E`, the full cube at `E` has the block profile `C₂J^{γ₁}p`, the floor `C₂⁻¹J^{-γ₁}`, the
tails beyond `J^{1+γ₄/4}`, and the displacement errors within `δ` of those at `z₀`; the two-resolvent matrices at `E` lie within
`J^{-5}` of those at `z₀`. `real_easy` turns these into (G1), the invertibility of `1 + τX⁺(1 - S)` (`RefBand`), the tails and
the vanishing displacement errors of `QD.M9RealClauses`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace QD.Lib.M9FullCore

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The normalized error at `E` from those at `z₀`, the change `X(E) - X(z₀)` and the kernel change. -/
lemma err_at_E {X X₀ K K₀ : Matrix Λ Λ ℂ} {d e k : ℝ} (hd : matOpNorm (X - X₀) ≤ d) (he : matOpNorm (X₀ - K₀) ≤ e)
    (hk : ‖K₀ - K‖ ≤ k) : matOpNorm (X - K) ≤ d + e + k := by
  rw [QD.Lib.Moment.matOpNorm_eq_norm] at hd he ⊢
  have e' : X - K = (X - X₀) + (X₀ - K₀) + (K₀ - K) := by abel
  rw [e']
  linarith [norm_add_le (X - X₀ + (X₀ - K₀)) (K₀ - K), norm_add_le (X - X₀) (X₀ - K₀)]

end QD.Lib.M9FullCore
