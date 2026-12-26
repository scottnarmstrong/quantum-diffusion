module

public import QD.Proofs.Blocks.Glue1
public import QD.Proofs.Blocks.Mesh

/-!
# Proposition 21.1, glue: the test list `Lf` of Proposition 21.4 (`k = 43`)

At a level `j` (`J^{200} ≤ r < J^{200B}`) with `8000Bβ ≤ σ`, `J^σ ≥ r^{40β}`. The tests `ζ(y/ρ)cos(q·y)`, `ζ(y/ρ)sin(q·y)`
at the mesh points `q ∈ r^{-10}ℤ³`, `|q| ≤ r^{β/80} + 1`, with `ρ = r^{2β}`, satisfy the conditions of Proposition 21.4's
list:
at most `r^{43}` of them, smooth, `|f| ≤ 1`, support in the ball of radius `ρ ≤ 3J^σ`, derivatives up to order 12 at most
`C_ζ(2 + r^{β/80})^{12} ≤ J^{12σ}`.
-/

@[expose] public section

open MeasureTheory
open scoped ContDiff RealInnerProductSpace

namespace QD.Blocks

lemma one_le_lengthJ {M : ℕ} {B : ℝ} (hB : 0 ≤ B) (j : ℕ) : 1 ≤ lengthJ M B j := by
  rw [lengthJ_eq_exp]
  exact Real.one_le_exp (by positivity)

/-- At a level, `J^σ ≥ r^{40β}`. -/
lemma rpow_le_lengthJ_pow {M : ℕ} {B σ β r : ℝ} {j : ℕ} (hB : 0 ≤ B) (hβ : BetaChoice B σ β) (hr : 0 ≤ r)
    (hl : IsLevelOf M B r j) : r ^ (40 * β) ≤ lengthJ M B j ^ σ := by
  have hJ := one_le_lengthJ (M := M) hB j
  calc r ^ (40 * β) ≤ (lengthJ M B j ^ (200 * B)) ^ (40 * β) :=
        Real.rpow_le_rpow hr hl.2.le (by linarith [hβ.1])
    _ = lengthJ M B j ^ (8000 * B * β) := by
        rw [← Real.rpow_mul (by linarith)]
        ring_nf
    _ ≤ lengthJ M B j ^ σ := Real.rpow_le_rpow_of_exponent_le hJ hβ.2.2

/-- The mesh tests satisfy the conditions of Proposition 21.4's list `Lf`, written with `y = r^{β/80}`,
`y^{3200} ≤ J^σ`. -/
lemma testList_conditions {Cz : ℝ} (hCz0 : 0 ≤ Cz) (hCz : ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i zeta u‖ ≤ Cz)
    {y Jσ : ℝ} (hy : 1 ≤ y) (hJ : y ^ 3200 ≤ Jσ) (hbig : Cz * 3 ^ 12 ≤ y) {ρ h : ℝ} (hρ1 : 1 ≤ ρ) (hρ : ρ ≤ 3 * Jσ) :
    ∀ f ∈ testList ρ h y, ContDiff ℝ ∞ f ∧ (∀ u, |f u| ≤ 1) ∧ tsupport f ⊆ Metric.closedBall 0 (3 * Jσ) ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ Jσ ^ 12 := by
  intro f hf
  obtain ⟨n, hn, hfn⟩ := mem_testList hf
  have hq : ‖meshPt h n‖ ≤ y + 1 := norm_meshPt_le hn
  have hρ0 : 0 < ρ := by linarith
  have hder : ∀ i ≤ 12, Cz * (1 + ‖meshPt h n‖) ^ i ≤ Jσ ^ 12 := by
    intro i hi
    have h1 : 1 ≤ 1 + ‖meshPt h n‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h3 : 1 + ‖meshPt h n‖ ≤ 3 * y := by linarith
    calc Cz * (1 + ‖meshPt h n‖) ^ i ≤ Cz * (3 * y) ^ 12 :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ h1 hi).trans (pow_le_pow_left₀ (by linarith) h3 12)) hCz0
      _ = Cz * 3 ^ 12 * y ^ 12 := by ring
      _ ≤ y * y ^ 12 := mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = y ^ 13 := by ring
      _ ≤ (y ^ 3200) ^ 12 := by
          rw [← pow_mul]
          exact pow_le_pow_right₀ hy (by norm_num)
      _ ≤ Jσ ^ 12 := pow_le_pow_left₀ (by positivity) hJ 12
  have hball : Metric.closedBall (0 : R3) ρ ⊆ Metric.closedBall 0 (3 * Jσ) := Metric.closedBall_subset_closedBall hρ
  rcases hfn with rfl | rfl
  · refine ⟨contDiff_cosTest _ _, abs_cosTest_le _ _, (tsupport_test_subset hρ0 _).trans hball, fun i hi u => ?_⟩
    exact (iteratedFDeriv_cosTest_le hCz hCz0 hρ1 _ hi u).trans (hder i hi)
  · refine ⟨contDiff_sinTest _ _, abs_sinTest_le _ _, (tsupport_test_subset hρ0 _).trans hball, fun i hi u => ?_⟩
    exact (iteratedFDeriv_sinTest_le hCz hCz0 hρ1 _ hi u).trans (hder i hi)

end QD.Blocks
