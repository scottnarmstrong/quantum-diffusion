module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Convexity of `u ↦ u^{-t}` for weighted sums

`(∑ v_j)^{-t} ≤ ∑ w_j^{1+t} v_j^{-t}` for weights `w_j > 0` of sum one, from the weighted arithmetic–geometric mean
inequality used twice; and its form in `[0, ∞]`, where `0^{-t} = ∞`.
-/

@[expose] public section

namespace QD.M5Groups

variable {J : Type*} (s : Finset J) {w v : J → ℝ} {t : ℝ}

theorem rpow_neg_sum_le (hw : ∀ j ∈ s, 0 < w j) (hw1 : ∑ j ∈ s, w j = 1) (hv : ∀ j ∈ s, 0 < v j) (ht : 0 < t) :
    (∑ j ∈ s, v j) ^ (-t) ≤ ∑ j ∈ s, w j ^ (1 + t) * v j ^ (-t) := by
  set u : J → ℝ := fun j => v j / w j
  have hu : ∀ j ∈ s, 0 < u j := fun j hj => div_pos (hv j hj) (hw j hj)
  have hsum : ∑ j ∈ s, v j = ∑ j ∈ s, w j * u j :=
    Finset.sum_congr rfl fun j hj => by simp only [u]; field_simp [(hw j hj).ne']
  have hgm := Real.geom_mean_le_arith_mean_weighted s w u (fun j hj => (hw j hj).le) hw1 (fun j hj => (hu j hj).le)
  have hprod : 0 < ∏ j ∈ s, u j ^ w j := Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hu j hj) _
  have hgm2 := Real.geom_mean_le_arith_mean_weighted s w (fun j => u j ^ (-t)) (fun j hj => (hw j hj).le) hw1
    (fun j hj => (Real.rpow_pos_of_pos (hu j hj) _).le)
  calc (∑ j ∈ s, v j) ^ (-t) ≤ (∏ j ∈ s, u j ^ w j) ^ (-t) := by
        rw [hsum]
        exact Real.rpow_le_rpow_of_nonpos hprod hgm (by linarith)
    _ = ∏ j ∈ s, (u j ^ (-t)) ^ w j := by
        rw [← Real.finsetProd_rpow _ _ fun j hj => (Real.rpow_pos_of_pos (hu j hj) _).le]
        refine Finset.prod_congr rfl fun j hj => ?_
        rw [← Real.rpow_mul (hu j hj).le, ← Real.rpow_mul (hu j hj).le, mul_comm]
    _ ≤ ∑ j ∈ s, w j * u j ^ (-t) := hgm2
    _ = ∑ j ∈ s, w j ^ (1 + t) * v j ^ (-t) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hwj := hw j hj
        have hvj := hv j hj
        simp only [u]
        rw [Real.div_rpow hvj.le hwj.le, Real.rpow_add hwj, Real.rpow_one, Real.rpow_neg hwj.le]
        field_simp

/-- The same in `[0, ∞]`, where vanishing terms make the right side infinite. -/
theorem ofReal_rpow_neg_sum_le (hw : ∀ j ∈ s, 0 < w j) (hw1 : ∑ j ∈ s, w j = 1) (hv : ∀ j ∈ s, 0 ≤ v j)
    (ht : 0 < t) :
    ENNReal.ofReal (∑ j ∈ s, v j) ^ (-t) ≤ ∑ j ∈ s, ENNReal.ofReal (w j ^ (1 + t)) * ENNReal.ofReal (v j) ^ (-t) := by
  by_cases h0 : ∃ j ∈ s, v j = 0
  · obtain ⟨j, hj, hvj⟩ := h0
    refine le_trans le_top (le_of_eq ?_)
    symm
    refine eq_top_mono (Finset.single_le_sum (f := fun j => ENNReal.ofReal (w j ^ (1 + t)) * ENNReal.ofReal (v j) ^ (-t))
      (fun _ _ => zero_le) hj) ?_
    rw [hvj, ENNReal.ofReal_zero, ENNReal.zero_rpow_of_neg (by linarith)]
    exact ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (hw j hj) _)).ne'
  push Not at h0
  have hv' : ∀ j ∈ s, 0 < v j := fun j hj => lt_of_le_of_ne (hv j hj) (h0 j hj).symm
  have hne : s.Nonempty := by
    by_contra hs
    rw [Finset.not_nonempty_iff_eq_empty] at hs
    simp [hs] at hw1
  have hpos : 0 < ∑ j ∈ s, v j := Finset.sum_pos hv' hne
  rw [ENNReal.ofReal_rpow_of_pos hpos]
  have : ∀ j ∈ s, ENNReal.ofReal (w j ^ (1 + t)) * ENNReal.ofReal (v j) ^ (-t) =
      ENNReal.ofReal (w j ^ (1 + t) * v j ^ (-t)) := fun j hj => by
    rw [ENNReal.ofReal_rpow_of_pos (hv' j hj), ENNReal.ofReal_mul (Real.rpow_pos_of_pos (hw j hj) _).le]
  rw [Finset.sum_congr rfl this, ← ENNReal.ofReal_sum_of_nonneg fun j hj =>
    mul_nonneg (Real.rpow_pos_of_pos (hw j hj) _).le (Real.rpow_pos_of_pos (hv' j hj) _).le]
  exact ENNReal.ofReal_le_ofReal (rpow_neg_sum_le s hw hw1 hv' ht)

end QD.M5Groups
