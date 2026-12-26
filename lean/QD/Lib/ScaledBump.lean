module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Topology.Algebra.Support

/-!
# Library: derivatives of a rescaled and translated bump

proof of Proposition 22.2 ("the functions `ζ(R(· - u))²` … have derivatives of order at most 12 bounded by `C R^{12}`"):
for a smooth compactly supported `g`, the derivatives of order `i ≤ n` of `x ↦ g(R(x - u))` are at most `C Rⁿ` for `R ≥ 1`,
uniformly in the centre `u`.
-/

@[expose] public section

open scoped ContDiff

namespace QD.Lib.ScaledBump

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of `g(R(· - u))` of order at most `n` are at most `C Rⁿ` for `R ≥ 1`. -/
theorem exists_bound_iteratedFDeriv_scaled {g : E → F} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ u x : E, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i (fun x => g (R • (x - u))) x‖ ≤ C * R ^ n := by
  have hb : ∀ i : ℕ, ∃ C : ℝ, ∀ y, ‖iteratedFDeriv ℝ i g y‖ ≤ C := fun i =>
    (hg.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (hc.iteratedFDeriv i)
  choose Cb hCb using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), max (Cb i) 0, Finset.sum_nonneg fun i _ => le_max_right _ _,
    fun R hR u x i hi => ?_⟩
  set L : E →L[ℝ] E := R • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ R := by
    refine (norm_smul_le R (ContinuousLinearMap.id ℝ E)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]
    exact mul_le_of_le_one_right (by linarith) ContinuousLinearMap.norm_id_le
  have hfun : (fun x => g (R • (x - u))) = fun x => (g ∘ L) (x - u) := rfl
  rw [hfun, iteratedFDeriv_comp_sub, L.iteratedFDeriv_comp_right hg _ (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hR0 : 0 ≤ R := by linarith
  have hprod : ∏ _j : Fin i, ‖L‖ ≤ R ^ n := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (pow_le_pow_left₀ (norm_nonneg _) hL i).trans (pow_le_pow_right₀ hR hi)
  have hCi : ‖iteratedFDeriv ℝ i g (L (x - u))‖ ≤ ∑ i ∈ Finset.range (n + 1), max (Cb i) 0 :=
    (hCb i _).trans ((le_max_left _ _).trans (Finset.single_le_sum (f := fun i => max (Cb i) 0)
      (fun j _ => le_max_right _ _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))))
  exact mul_le_mul hCi hprod (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    (Finset.sum_nonneg fun i _ => le_max_right _ _)

end QD.Lib.ScaledBump
