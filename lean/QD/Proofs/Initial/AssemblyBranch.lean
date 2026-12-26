module

public import QD.Lib.BranchSel
public import QD.Lib.CubeBox
public import QD.Lib.SiteFacts
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 10.3: the branch along the path, and the choice of the splitting length (proof of Proposition 10.3)

The branch of the statements (`IsUpperSolution` at `η > 0`, `IsPositiveBranch` at `η = 0`) is the branch of Proposition
5.1
(`M4.IsStabilityBranch`) at `z = E + iη`, so the trace field along the path is the selection `QD.Lib.BranchSel.branchSel`,
and every solution on the branch equals it. The length `a` of Step 1 makes the tail term small.
-/

@[expose] public section

open scoped Matrix

namespace QD.Initial

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma stab_of_branch {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s E η : ℝ} {g : Λ → ℂ} (hη : 0 ≤ η)
    (h : if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g) :
    M4.IsStabilityBranch H S s ⟨E, η⟩ g := by
  split_ifs at h with hpos
  · exact Or.inl h
  · exact Or.inr ⟨le_antisymm (not_lt.1 hpos) hη, h⟩

lemma branch_of_stab {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s E η : ℝ} {g : Λ → ℂ}
    (h : M4.IsStabilityBranch H S s ⟨E, η⟩ g) :
    if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g := by
  split_ifs with hpos
  · rcases h with h | ⟨h0, -⟩
    · exact h
    · exact absurd h0 hpos.ne'
  · rcases h with h | ⟨-, h⟩
    · exact absurd h.1 hpos
    · exact h

/-- Every solution on the branch is the selection. -/
lemma branchSel_eq_of_branch (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s E η : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hη : 0 ≤ η)
    {g : Λ → ℂ} (h : if 0 < η then IsUpperSolution H (walkMatrix c Λ) s ⟨E, η⟩ g
      else IsPositiveBranch H (walkMatrix c Λ) s E g) :
    QD.Lib.BranchSel.branchSel (walkMatrix c Λ) s ⟨E, η⟩ H = g := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have hcard := QD.Lib.SiteFacts.card_of_isCubeOfSide hΛ
    rw [hn] at hcard
    have : IsEmpty Λ := Fintype.card_eq_zero_iff.1 (by simpa using hcard)
    funext x
    exact (IsEmpty.false x).elim
  · exact QD.Lib.BranchSel.branchSel_eq hstab hc0 hc1 (QD.Lib.CubeBox.isBox_of_isCubeOfSide hΛ hn) hc hdeg hM hH
      hs0 hs1 (stab_of_branch hη h)

/-- The selection is on the branch whenever there is a solution on it. -/
lemma branch_branchSel {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s E η : ℝ} (hη : 0 ≤ η)
    (h : ∃ g, if 0 < η then IsUpperSolution H S s ⟨E, η⟩ g else IsPositiveBranch H S s E g) :
    if 0 < η then IsUpperSolution H S s ⟨E, η⟩ (QD.Lib.BranchSel.branchSel S s ⟨E, η⟩ H)
      else IsPositiveBranch H S s E (QD.Lib.BranchSel.branchSel S s ⟨E, η⟩ H) := by
  obtain ⟨g, hg⟩ := h
  exact branch_of_stab (QD.Lib.BranchSel.branchSel_spec ⟨g, stab_of_branch hη hg⟩)

/-- The length `a` of Step 1: `B (2/q) (2 C_pr q/a)^q < t` for `a` large. -/
lemma exists_split_length {q Cpr B t : ℝ} (hq : 0 < q) (hCpr : 0 < Cpr) (hB : 0 ≤ B) (ht : 0 < t) :
    ∃ a : ℝ, 1 ≤ a ∧ B * (2 / q * (2 * Cpr * q / a) ^ q) < t := by
  set K := B * (2 / q) + 1 with hK
  have hK0 : 0 < K := by positivity
  set y := (t / (2 * K)) ^ q⁻¹ with hy
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨max 1 (2 * Cpr * q / y), le_max_left _ _, ?_⟩
  have ha0 : 0 < max 1 (2 * Cpr * q / y) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hx : 2 * Cpr * q / max 1 (2 * Cpr * q / y) ≤ y := by
    rw [div_le_iff₀ ha0]
    have := le_max_right 1 (2 * Cpr * q / y)
    rw [div_le_iff₀ hy0] at this
    linarith
  have hxq : (2 * Cpr * q / max 1 (2 * Cpr * q / y)) ^ q ≤ t / (2 * K) := by
    calc (2 * Cpr * q / max 1 (2 * Cpr * q / y)) ^ q ≤ y ^ q :=
          Real.rpow_le_rpow (by positivity) hx hq.le
      _ = t / (2 * K) := Real.rpow_inv_rpow (by positivity) hq.ne'
  have h1 : B * (2 / q) * (2 * Cpr * q / max 1 (2 * Cpr * q / y)) ^ q ≤ B * (2 / q) * (t / (2 * K)) :=
    mul_le_mul_of_nonneg_left hxq (by positivity)
  have h2 : B * (2 / q) * (t / (2 * K)) < t := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos ht hK0]
  calc B * (2 / q * (2 * Cpr * q / max 1 (2 * Cpr * q / y)) ^ q)
      = B * (2 / q) * (2 * Cpr * q / max 1 (2 * Cpr * q / y)) ^ q := by ring
    _ < t := lt_of_le_of_lt h1 h2

end QD.Initial
