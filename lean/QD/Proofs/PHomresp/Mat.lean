module

public import QD.Lib.QuadOpNorm
public import QD.Defs.Observables.Laws

/-!
# Proposition 16.3: uniform bounds on `a_J` (Proposition 16.1)

"The constants are uniform": `a_J` is within `CM^{-0.38}` of `ā`, which lies between `c_*` and `¼` (`QD.PHomog.Stmt`). Hence
`(c_* - δ) ≤ a_J ≤ ¼ + δ` in the Loewner order (`loewner_of_near`), its entries are at most the upper bound (`abs_entry_le`), and
`‖a_J‖ ≤ 3h`, `‖a_J^{-1}‖ ≤ λ^{-1}` (`matOpNorm_le_of_entries`, `matOpNorm_inv_le`): the quantity `Λ` of Proposition 16.2
is bounded uniformly.
-/

@[expose] public section

open Matrix

namespace QD.PHomresp

/-- **Loewner bounds near a matrix between `lo` and `hi`.** -/
lemma loewner_of_near {A Ah : Matrix (Fin 3) (Fin 3) ℝ} {lo hi δ : ℝ} (hAh : IsLoewnerBetween lo hi Ah)
    (hδ : matOpNorm (A - Ah) ≤ δ) : IsLoewnerBetween (lo - δ) (hi + δ) A := by
  intro ξ
  have h1 := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm (A - Ah) ξ
  have h0 : 0 ≤ dotProduct ξ ξ := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
  have h2 : matOpNorm (A - Ah) * dotProduct ξ ξ ≤ δ * dotProduct ξ ξ := mul_le_mul_of_nonneg_right hδ h0
  rw [sub_mulVec, dotProduct_sub, abs_le] at h1
  have := hAh ξ
  constructor <;> nlinarith [h1.1, h1.2, this.1, this.2]

lemma quad_single_add (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) (t : ℝ) :
    dotProduct (Pi.single i 1 + t • Pi.single j 1) (A *ᵥ (Pi.single i 1 + t • Pi.single j 1)) =
      A i i + t * (A i j + A j i) + t ^ 2 * A j j := by
  simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
    mulVec_single_one, single_one_dotProduct, smul_eq_mul, Matrix.col_apply]
  ring

/-- **The entries** of a symmetric matrix between `0` and `h`. -/
lemma abs_entry_le {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) {h : ℝ} (hL : IsLoewnerBetween 0 h A) (i j : Fin 3) :
    |A i j| ≤ h := by
  have hji : A j i = A i j := by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.transpose_apply] using this
  have hd : ∀ k, 0 ≤ A k k ∧ A k k ≤ h := fun k => by
    have := hL (Pi.single k 1)
    simp only [mulVec_single_one, single_one_dotProduct, Matrix.col_apply, zero_mul] at this
    simpa using this
  by_cases hij : i = j
  · subst hij
    rw [abs_of_nonneg (hd i).1]
    exact (hd i).2
  have hn : ∀ t : ℝ, dotProduct (Pi.single i 1 + t • Pi.single j 1) (Pi.single i 1 + t • Pi.single j 1) = 1 + t ^ 2 := by
    intro t
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, single_one_dotProduct, smul_eq_mul,
      Pi.single_apply, hij, Ne.symm hij, ite_false, ite_true]
    ring
  have hp := hL (Pi.single i 1 + (1 : ℝ) • Pi.single j 1)
  have hm := hL (Pi.single i 1 + (-1 : ℝ) • Pi.single j 1)
  rw [quad_single_add, hn] at hp hm
  rw [hji] at hp hm
  have := hd i
  have := hd j
  rw [abs_le]
  constructor <;> nlinarith [hp.1, hp.2, hm.1, hm.2]

lemma norm_euclid_le_sum (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ≤ ∑ i, |x i| := by
  have h : ‖x‖ ^ 2 ≤ (∑ i, |x i|) ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_three]
    have h0 := abs_nonneg (x 0)
    have h1 := abs_nonneg (x 1)
    have h2 := abs_nonneg (x 2)
    have e0 := sq_abs (x 0)
    have e1 := sq_abs (x 1)
    have e2 := sq_abs (x 2)
    nlinarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _ => abs_nonneg _) two_ne_zero).1 h

/-- `‖A‖ ≤ 9h` from entries at most `h`. -/
lemma matOpNorm_le_of_entries {A : Matrix (Fin 3) (Fin 3) ℝ} {h : ℝ} (hh : 0 ≤ h) (hA : ∀ i j, |A i j| ≤ h) :
    matOpNorm A ≤ 9 * h := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hx : ∀ j, |x j| ≤ ‖x‖ := fun j => by
    have := PiLp.norm_apply_le x j
    rwa [Real.norm_eq_abs] at this
  refine (norm_euclid_le_sum _).trans ?_
  have hrow : ∀ i, |(Matrix.toEuclideanCLM (𝕜 := ℝ) A x) i| ≤ 3 * h * ‖x‖ := fun i => by
    have e : (Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp = A *ᵥ x.ofLp := by
      conv_lhs => rw [show x = WithLp.toLp 2 x.ofLp from rfl]
      rw [Matrix.toEuclideanCLM_toLp]
    change |(Matrix.toEuclideanCLM (𝕜 := ℝ) A x).ofLp i| ≤ _
    rw [e]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have e := fun j => abs_mul (A i j) (x.ofLp j)
    have b := fun j => mul_le_mul (hA i j) (hx j) (abs_nonneg _) hh
    calc |A i 0 * x.ofLp 0 + A i 1 * x.ofLp 1 + A i 2 * x.ofLp 2| ≤
          |A i 0 * x.ofLp 0| + |A i 1 * x.ofLp 1| + |A i 2 * x.ofLp 2| := abs_add_three _ _ _
      _ ≤ h * ‖x‖ + h * ‖x‖ + h * ‖x‖ := by
          rw [e 0, e 1, e 2]
          exact add_le_add (add_le_add (b 0) (b 1)) (b 2)
      _ = 3 * h * ‖x‖ := by ring
  rw [Fin.sum_univ_three]
  linarith [hrow 0, hrow 1, hrow 2]

/-- `‖A^{-1}‖ ≤ λ^{-1}` from `λ ≤ A`. -/
lemma matOpNorm_inv_le {A : Matrix (Fin 3) (Fin 3) ℝ} {lam : ℝ} (hlam : 0 < lam) (hdet : IsUnit A.det)
    (hL : ∀ ξ : Fin 3 → ℝ, lam * dotProduct ξ ξ ≤ dotProduct ξ (A *ᵥ ξ)) : matOpNorm A⁻¹ ≤ lam⁻¹ := by
  unfold matOpNorm
  refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hlam.le) fun x => ?_
  set w : Fin 3 → ℝ := A⁻¹ *ᵥ x.ofLp with hw
  have hAw : A *ᵥ w = x.ofLp := by rw [hw, mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]
  have hn : ∀ y : Fin 3 → ℝ, dotProduct y y = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := fun y => by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_toLp_toLp, star_trivial]
  have hcs : dotProduct w x.ofLp ≤ ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖ * ‖x‖ := by
    have := real_inner_le_norm (WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3)) x
    rwa [show x = WithLp.toLp 2 x.ofLp from rfl, EuclideanSpace.inner_toLp_toLp, star_trivial, dotProduct_comm] at this
  have h1 := hL w
  rw [hAw, hn] at h1
  have e : Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹ x = WithLp.toLp 2 w := by
    rw [hw, ← Matrix.toEuclideanCLM_toLp]
  rw [e]
  set N := ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin 3))‖
  have hN : 0 ≤ N := norm_nonneg _
  rw [le_inv_mul_iff₀ hlam]
  by_cases h0 : N = 0
  · rw [h0, mul_zero]
    exact norm_nonneg _
  · have hNp : 0 < N := lt_of_le_of_ne hN (Ne.symm h0)
    have : lam * N ^ 2 ≤ N * ‖x‖ := h1.trans hcs
    nlinarith

end QD.PHomresp
