module

public import QD.Proofs.PHomresp.Mat

/-!
# Proposition 16.3: uniform bounds on `a_J`, `a_J⁻¹` and `ρ_J`

`mat_facts`: if `a_J` is positive definite and within `δ ≤ min(1/2, c_*/2)` of a homogenized matrix between `c_*` and `1/4`, with
`|ρ_J - 1| ≤ δ`, then the entries of `a_J` are at most `1`, `‖a_J‖ ≤ 9`, `‖a_J⁻¹‖ ≤ 2/c_*` and `1/2 ≤ ρ_J ≤ 3/2`.
-/

@[expose] public section

open scoped Matrix

namespace QD.PHomresp

/-- **Uniform bounds on the coefficients.** -/
theorem mat_facts {A Ah : Matrix (Fin 3) (Fin 3) ℝ} {ρ cstar δ : ℝ} (hcst : 0 < cstar) (hAs : A.IsSymm) (hAp : A.PosDef)
    (hAh : IsLoewnerBetween cstar (1 / 4) Ah) (hd : matOpNorm (A - Ah) + |ρ - 1| ≤ δ) (hδ1 : δ ≤ 1 / 2)
    (hδ2 : δ ≤ cstar / 2) :
    (∀ i j, |A i j| ≤ 1) ∧ matOpNorm A ≤ 9 ∧ matOpNorm A⁻¹ ≤ 2 / cstar ∧ 1 / 2 ≤ ρ ∧ ρ ≤ 3 / 2 := by
  have h0 : 0 ≤ matOpNorm (A - Ah) := norm_nonneg _
  have hρ := abs_nonneg (ρ - 1)
  have hL := loewner_of_near hAh (le_refl (matOpNorm (A - Ah)))
  have hL0 : IsLoewnerBetween 0 1 A := fun ξ => by
    have hξ : 0 ≤ dotProduct ξ ξ := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
    obtain ⟨h1, h2⟩ := hL ξ
    constructor
    · nlinarith
    · nlinarith
  have hent : ∀ i j, |A i j| ≤ 1 := abs_entry_le hAs hL0
  have hlow : ∀ ξ : Fin 3 → ℝ, cstar / 2 * dotProduct ξ ξ ≤ dotProduct ξ (A *ᵥ ξ) := fun ξ => by
    have hξ : 0 ≤ dotProduct ξ ξ := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
    have := (hL ξ).1
    nlinarith
  have hinv := matOpNorm_inv_le (by positivity) hAp.det_pos.ne'.isUnit hlow
  rw [inv_div] at hinv
  have hr := abs_le.1 (le_trans (le_add_of_nonneg_left h0) hd)
  refine ⟨hent, (matOpNorm_le_of_entries zero_le_one hent).trans (by norm_num), hinv, by linarith, by linarith⟩

end QD.PHomresp
