module

public import QD.Proofs.FContinuation.OkPair

/-!
# Proposition 11.5, part (b): the error bounds, union over the doubling intervals, times and pairs of parameters

proof of Proposition 11.5. On the event, for every doubling interval `[s_a, s_b]`, times `s_a ≤ s₁ ≤ s₂ ≤ s_b ∧ σ`
and parameters `z₁, z₂ ∈ U`, the data at `s₂` is within `h_a^{-0.2}` of the continuation of the data at `s₁` (`bErr`), outside
an event of probability at most `K exp(K J^{ν₀} - c J^{0.00005})` given `𝔉_{s_J}` (`partB_err_union`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The three error bounds of clause (b) of the statement for the pair `(z₁, z₂)` and the times `s₁ ≤ s₂`, read on the
resolvents `G` and the trace fields `g` of one path, with the error `e = h_a^{-0.2}`. -/
def bErr (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (η : ℝ) (z₁ z₂ : ℂ)
    (G : ℂ → ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℂ → ℝ≥0 → Λ → ℂ) (s₁ s₂ : ℝ≥0) (e : ℝ) : Prop :=
  let Xo := fun t : ℝ≥0 => twoRes (G z₁ t) (G z₂ t)ᴴ
  let Xs := fun t : ℝ≥0 => twoRes (G z₁ t) (G z₂ t)
  let v := fun t : ℝ≥0 => traceGap (g z₁ t) fun x => conj (g z₂ t x)
  M7.contErrorSame S s₂ s₁ η (Xs s₂) (Xs s₁) ≤ e ∧
  M7.contErrorOpp S 𝒬 s₂ s₁ (if 0 < η then specGap z₁ (conj z₂) else 0) (vStarPair (mscF z₁) (mscLowF z₂))
      (v s₂) (Xo s₂) (v s₁) (Xo s₁) ≤ ENNReal.ofReal e ∧
  (η = 0 →
    M7.realDataDiff S 𝒬 (1 - s₂) (vStarPair (mscF z₁) (mscLowF z₂)) (v s₂) (Xo s₂) (v s₁)
        (continuation S (s₂ - s₁) (Xo s₁)) ≤ ENNReal.ofReal e)

end QD.FContinuation
