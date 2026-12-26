module

public import QD.Proofs.M8Tail.Step1Error

/-!
# The jump term in either orientation (proof of Lemma 13.9)

`normInfInf_transpose`: the row norm of `Aᵀ` is the column norm of `A`. `jump_op`: with both bounds of `xjump_row`
(`normInfInf`, `normOneOne ≤ J`), the jump `(op A)u` of `RowBound`'s orientation (`op A = Aᵀ` if `tr`, else `A`) is at most
`JK/d · w` in the weight `w ≥ d` (`jump_le`), the `hJ` of `row_det`.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ]

lemma normInfInf_transpose (A : Matrix σ σ ℂ) : normInfInf Aᵀ = normOneOne A :=
  rfl

/-- **The jump in either orientation.** -/
theorem jump_op (A : Matrix σ σ ℂ) (tr : Bool) {J K d : ℝ} (hinf : normInfInf A ≤ J) (hone : normOneOne A ≤ J)
    {v : σ → ℂ} (hK : 0 ≤ K) (hv : ∀ x, ‖v x‖ ≤ K) {w : σ → ℝ} (hd : 0 < d) (hw : ∀ y, d ≤ w y) (y : σ) :
    ‖((if tr = true then Aᵀ else A) *ᵥ v) y‖ ≤ J * K / d * w y := by
  cases tr
  · exact jump_le A hK hv hinf hd hw y
  · exact jump_le Aᵀ hK hv (by rwa [normInfInf_transpose]) hd hw y

end QD.M8Tail
