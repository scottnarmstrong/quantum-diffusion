module

public import QD.Lib.BranchRegularity.Margin

/-!
# The margin of the stability condition on a compact interval of energies

For energies `E` with `E² ≤ K < 4`, `λ = m_sc(E + i0)⁻²` satisfies `|λ - 1/2| ≥ 1/2 + δ` with the margin
`δ = √(9/4 - K/2) - 1/2 > 0` (`|λ - 1/2|² = 9/4 - E²/2`, `QD.Lib.BranchRegularity.norm_lam_sub_half_sq`), and
`Im m_sc(E + i0) = √(4 - E²)/2 ≥ √(4 - K)/2 > 0` (`exists_margin_of_sq_le`). For an interval `[a, b] ⊂ (-2, 2)` take
`K = max(a², b²)`; scaled energies `tE` with `|t| ≤ 1` (such as `√s_fin E`) are covered too (`exists_margin_Icc`).

One general form, for the proofs that need the margin of `[a, b]` (Proposition 8.11, Proposition 11.5, (13.21),
Lemma 13.10): the energies are those of Definition 8.10 and §13.2 ("depending only on `I`").
-/

@[expose] public section

open Set

namespace QD.Lib.EnergyMargin

open QD.Lib.BranchRegularity

/-- `max(a², b²) < 4` for `-2 < a ≤ b < 2`. -/
lemma max_sq_lt_four {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) : max (a ^ 2) (b ^ 2) < 4 := by
  refine max_lt ?_ ?_ <;> nlinarith

/-- The square of `tE` with `E ∈ [a, b]` and `|t| ≤ 1` is at most `max(a², b²)`. -/
lemma sq_mul_le_max_sq {a b E t : ℝ} (hE : E ∈ Icc a b) (ht : |t| ≤ 1) : (t * E) ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
  have ht2 : t ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg t) ht
  have hE2 : E ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
    rcases le_total 0 E with h0 | h0
    · exact le_max_of_le_right (pow_le_pow_left₀ h0 hE.2 2)
    · refine le_max_of_le_left ?_
      nlinarith [hE.1]
  calc (t * E) ^ 2 = t ^ 2 * E ^ 2 := by ring
    _ ≤ 1 * E ^ 2 := mul_le_mul_of_nonneg_right ht2 (sq_nonneg E)
    _ = E ^ 2 := one_mul _
    _ ≤ max (a ^ 2) (b ^ 2) := hE2

/-- **The margin for squared energies below `K < 4`.** -/
theorem exists_margin_of_sq_le {K : ℝ} (hK : K < 4) :
    ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧ ∀ E : ℝ, E ^ 2 ≤ K →
      1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ ∧ m ≤ (mscBoundary E).im := by
  have hhalf : (1 / 2 : ℝ) < √(9 / 4 - K / 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  refine ⟨√(9 / 4 - K / 2) - 1 / 2, √(4 - K) / 2, sub_pos.2 hhalf,
    div_pos (Real.sqrt_pos.2 (sub_pos.2 hK)) two_pos, fun E hEK => ⟨?_, ?_⟩⟩
  · have hsq := norm_lam_sub_half_sq (hEK.trans hK.le)
    have hle : √(9 / 4 - K / 2) ≤ √(‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ ^ 2) := by
      refine Real.sqrt_le_sqrt ?_
      rw [hsq]
      linarith
    rw [Real.sqrt_sq (norm_nonneg _)] at hle
    linarith
  · rw [mscBoundary_im]
    have hle : √(4 - K) ≤ √(4 - E ^ 2) := Real.sqrt_le_sqrt (by linarith)
    linarith

/-- **The margin of `[a, b] ⊂ (-2, 2)`, for the scaled energies `tE`, `|t| ≤ 1`.** -/
theorem exists_margin_Icc {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧ ∀ E ∈ Icc a b, ∀ t : ℝ, |t| ≤ 1 →
      (t * E) ^ 2 < 4 ∧ 1 / 2 + δ ≤ ‖(mscBoundary (t * E) * mscBoundary (t * E))⁻¹ - 1 / 2‖ ∧
        m ≤ (mscBoundary (t * E)).im := by
  have hK := max_sq_lt_four ha hab hb
  obtain ⟨δ, m, hδ, hm, h⟩ := exists_margin_of_sq_le hK
  refine ⟨δ, m, hδ, hm, fun E hE t ht => ?_⟩
  have hle := sq_mul_le_max_sq hE ht
  exact ⟨hle.trans_lt hK, (h _ hle).1, (h _ hle).2⟩

end QD.Lib.EnergyMargin
