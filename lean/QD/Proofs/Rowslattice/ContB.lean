module

public import QD.Proofs.Rowslattice.LevelB
public import QD.Statements.M13.RowsContinuumClaim

/-!
# Proposition 18.2: the derivative bounds `Cont4` from x.rows-continuum (4)

proof of Proposition 18.2 ((18.16)). Clause (4) of `QD.RowsContinuumClaim.Stmt` is applied with the exponent
`2ν₁`: a test of (18.1) (support in the ball of radius `J^{ν₁}`, `C^{12}` norms `≤ J^{ν₁}`) is a test for `2ν₁` when
`J ≥ 1`, and `Re κ ≥ J^{-2ν₁}` leaves room for the mesh pairs, whose heights are only within `r^{-20}` of `η ≥ r^{-2}J^{-ν₁}`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Rowslattice

/-- **`Cont4` from x.rows-continuum (4)** at the exponent `2ν₁`. -/
lemma cont4_of_stmt (hc : QD.RowsContinuumClaim.Stmt) {lo hi ν₁ : ℝ} (hlo : 0 < lo) (hlh : lo ≤ hi) (hν₁ : 0 < ν₁) :
    ∃ C : ℝ, ∀ J : ℝ, 1 ≤ J → ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall 0 (J ^ ν₁) →
      (∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ J ^ ν₁) →
      Cont4 lo hi (J ^ (-(2 * ν₁))) (C * J ^ (6 * (2 * ν₁))) f := by
  obtain ⟨C, hC⟩ := hc.2.2.2 lo hi (2 * ν₁) hlo hlh (by positivity)
  refine ⟨C, fun J hJ f hf hs hb => ?_⟩
  have hle : J ^ ν₁ ≤ J ^ (2 * ν₁) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  exact hC J hJ f hf (hs.trans (Metric.closedBall_subset_closedBall hle)) (fun i hi u => (hb i hi u).trans hle)

/-- The sup bound of a test from its `C^{12}` bounds (`i = 0`). -/
lemma norm_le_of_iteratedFDeriv {f : R3 → ℝ} {K : ℝ} (hb : ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ K) (u : R3) :
    ‖f u‖ ≤ K := by
  have k := hb 0 (Nat.zero_le _) u
  rwa [norm_iteratedFDeriv_zero] at k

end QD.Rowslattice
