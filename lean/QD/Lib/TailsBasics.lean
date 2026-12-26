module

public import QD.Defs.M1.Lattice
public import QD.Lib.MatrixNorms
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Library: three elementary facts used by Lemma 14.18

A nearest-neighbour bond has length one; the operator norm of a square matrix is at most its size times a bound of its
entries; `C J^{-p} ≤ μ` for all large `J` when `p, μ > 0`. Moved from the work of Lemma 14.18
(`QD.Proofs.M9Tails.Comp`, `.Displacement`, `.Params`); the matrix bound in the generality of any finite index type.
-/

@[expose] public section

open Filter Topology
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Lib.TailsBasics

/-- A nearest-neighbour bond has length one. -/
lemma supDist_le_one_of_isNNBond {x y : Fin 3 → ℤ} (h : IsNNBond x y) : supDist x y ≤ 1 := by
  unfold supDist
  refine Finset.sup_le fun i _ => ?_
  have := Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold IsNNBond at h
  omega

/-- The operator norm is at most the size of the index type times a bound of the entries. -/
lemma norm_le_card_mul {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ} {β : ℝ} (hβ : 0 ≤ β)
    (h : ∀ x y, ‖A x y‖ ≤ β) : ‖A‖ ≤ Fintype.card n * β := by
  have h1 := QD.Lib.MatrixNorms.norm_sq_le_sum A
  have h2 : ∑ x : n, ∑ y : n, ‖A x y‖ ^ 2 ≤ (Fintype.card n * β) ^ 2 := by
    calc ∑ x : n, ∑ y : n, ‖A x y‖ ^ 2 ≤ ∑ _x : n, ∑ _y : n, β ^ 2 :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => pow_le_pow_left₀ (norm_nonneg _) (h x y) 2
      _ = (Fintype.card n * β) ^ 2 := by simp; ring
  exact le_of_sq_le_sq (h1.trans h2) (by positivity)

/-- `C J^{-p} ≤ μ` for large real `J`. -/
lemma eventually_mul_rpow_neg_le (C : ℝ) {p μ : ℝ} (hp : 0 < p) (hμ : 0 < μ) :
    ∀ᶠ J : ℝ in atTop, C * J ^ (-p) ≤ μ := by
  have h : Tendsto (fun J : ℝ => C * J ^ (-p)) atTop (𝓝 (C * 0)) := (tendsto_rpow_neg_atTop hp).const_mul C
  rw [mul_zero] at h
  exact h.eventually (eventually_le_nhds hμ)

end QD.Lib.TailsBasics
