module

public import QD.Defs.M13.Level

/-!
# Library: the exponents of §§18–22 exist

The statements of §§18–22 (Proposition 21.1, Proposition 21.4, …) quantify over every choice of the exponents
`ν₁, ν₂, σ, β` with
`RowExponents c_D ν ν₁ ν₂`, `M17Powers ν₁ ν₂ σ` ((18.19), §18.5) and `BetaChoice B σ β`
. A proof that uses such a statement as an input has to choose one; here is an explicit choice, for every
`c_D, ν > 0` and every ratio `B ≥ 1`.
-/

@[expose] public section

namespace QD.Lib.BlocksExponents

/-- **The exponents of §§18–22 exist**: for `c_D, ν > 0` and `B ≥ 1` there are `ν₁, ν₂, σ, β` with `RowExponents c_D ν ν₁ ν₂`,
`M17Powers ν₁ ν₂ σ` and `BetaChoice B σ β`. -/
lemma exists_exponents {cD ν B : ℝ} (hcD : 0 < cD) (hν : 0 < ν) (hB : 1 ≤ B) :
    ∃ ν₁ ν₂ σ β : ℝ, RowExponents cD ν ν₁ ν₂ ∧ M17Powers ν₁ ν₂ σ ∧ BetaChoice B σ β := by
  set ν₂ : ℝ := min (cD / 10) 0.001 / 2 with hν₂d
  have hm : 0 < min (cD / 10) 0.001 := lt_min (by positivity) (by norm_num)
  have hm1 : min (cD / 10) 0.001 ≤ 0.001 := min_le_right _ _
  have hν₂ : 0 < ν₂ := half_pos hm
  set ν₁ : ℝ := min (ν / 2) (ν₂ / 400) with hν₁d
  have hν₁ : 0 < ν₁ := lt_min (half_pos hν) (by positivity)
  have hν₁a : ν₁ ≤ ν / 2 := min_le_left _ _
  have hν₁b : ν₁ ≤ ν₂ / 400 := min_le_right _ _
  set σ : ℝ := ν₁ / 10 ^ 4 with hσd
  have hσ : 0 < σ := by positivity
  set β : ℝ := σ / (8000 * B) with hβd
  have hB0 : 0 < 8000 * B := by positivity
  have hβ : 0 < β := by positivity
  refine ⟨ν₁, ν₂, σ, β, ⟨hν₂, ?_, hν₁, ?_, ?_, ?_⟩, ⟨hσ, ?_, ?_, ?_⟩, ⟨hβ, ?_, ?_⟩⟩
  · exact half_lt_self hm
  · linarith only [hν₁a]
  · linarith only [hν₁b, hm1, hν₂d]
  · linarith only [hν₁b, hν₁]
  · linarith only [hσd, hν₁]
  · linarith only [hσd, hν₁b, hm1, hν₂d]
  · refine le_min ?_ ?_
    · linarith only [hσd, hν₁]
    · linarith only [hσd, hν₁b, hν₁]
  · have h1 : σ ≤ 8000 * B * (1 / 80000) := by linarith only [hσd, hν₁b, hm1, hν₂d, hB]
    have h2 : β ≤ 1 / 80000 := by
      rw [hβd, div_le_iff₀ hB0]
      linarith only [h1]
    linarith only [h2]
  · rw [hβd, mul_div_cancel₀ _ hB0.ne']

end QD.Lib.BlocksExponents
