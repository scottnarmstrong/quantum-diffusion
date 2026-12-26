module

public import QD.Statements.M2.M2NetsClaim
public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import QD.Lib.OpNormBilin

/-!
# Persistence: the block test from the pairs of net points

Proposition 8.11 (Step 4: "For the block test take the nets at both ends: for every `M × M` matrix
`Z`, `‖Z‖ ≤ (5/4) max Re(u^*Zu')` over the pairs of points `u, u'` of the two nets"). The scalar martingales of the block test
are `Re(w^* Y w')` (`QD.Persist.Setup.block_piece`); taking the second net point also rotated by `i^j`, `j < 4`, a bound `B` on
these bounds `|w^* Y w'|` by `√2 B`, clause (c) of `M2NetsClaim` passes to all unit vectors (factor `(1 - 2ε)⁻¹`), and the
operator
norm is the largest `|u^* Y u'|`. With `ε ≤ 1/100`: `‖Y‖ ≤ (3/2) B`.
-/

public section

open Matrix

namespace QD.Persist

variable {M : ℕ}

/-- A complex number with `Re(i^j c) ≤ B` for `j < 4` has `|c| ≤ √2 B`. -/
lemma norm_le_of_rot {c : ℂ} {B : ℝ} (h : ∀ j : Fin 4, (Complex.I ^ (j : ℕ) * c).re ≤ B) : ‖c‖ ≤ √2 * B := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  have e2 : ((2 : Fin 4) : ℕ) = 2 := rfl
  have e3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [e2, pow_two] at h2
  rw [e3, pow_succ, pow_two] at h3
  simp [Complex.mul_re] at h0 h1 h2 h3
  have hB : 0 ≤ B := by linarith
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (by norm_num), Complex.norm_eq_sqrt_sq_add_sq]
  refine Real.sqrt_le_sqrt ?_
  nlinarith

/-- **The block test from the pairs of net points.** -/
theorem net_block (hnets : QD.M2NetsClaim.Stmt) {ε : ℝ} (hε0 : 0 < ε) (hε : ε ≤ 1 / 100)
    {N : Finset (EuclideanSpace ℂ (Fin M))} (hN : IsSphereNet M ε N) (Z : Matrix (Fin M) (Fin M) ℂ) {B : ℝ}
    (hB : 0 ≤ B)
    (hnet : ∀ w ∈ N, ∀ w' ∈ N, ∀ j : Fin 4, (star w.ofLp ⬝ᵥ (Z *ᵥ (Complex.I ^ (j : ℕ) • w'.ofLp))).re ≤ B) :
    matOpNorm Z ≤ 3 / 2 * B := by
  have hc := ((hnets M ε hε0 (by linarith)).2 N hN).2.1 (by linarith) Z
  have hpair : ∀ w : N, ∀ w' : N, ‖star w.1.ofLp ⬝ᵥ (Z *ᵥ w'.1.ofLp)‖ ≤ √2 * B := by
    intro w w'
    refine norm_le_of_rot fun j => ?_
    have := hnet w.1 w.2 w'.1 w'.2 j
    rwa [mulVec_smul, dotProduct_smul, smul_eq_mul] at this
  have hsup : (⨆ w : N, ⨆ w' : N, ‖star w.1.ofLp ⬝ᵥ (Z *ᵥ w'.1.ofLp)‖) ≤ √2 * B :=
    Real.iSup_le (fun w => Real.iSup_le (hpair w) (by positivity)) (by positivity)
  have h1 : (1 - 2 * ε)⁻¹ ≤ 50 / 49 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    linarith
  have hs2 : √2 ≤ 1.415 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin Z (by positivity) fun u u' hu hu' => (hc u u' hu hu').trans ?_
  have h2 : 0 ≤ ⨆ w : N, ⨆ w' : N, ‖star w.1.ofLp ⬝ᵥ (Z *ᵥ w'.1.ofLp)‖ :=
    Real.iSup_nonneg fun w => Real.iSup_nonneg fun w' => norm_nonneg _
  calc (1 - 2 * ε)⁻¹ * (⨆ w : N, ⨆ w' : N, ‖star w.1.ofLp ⬝ᵥ (Z *ᵥ w'.1.ofLp)‖) ≤ 50 / 49 * (√2 * B) :=
        mul_le_mul h1 hsup h2 (by norm_num)
    _ ≤ 3 / 2 * B := by nlinarith

end QD.Persist
