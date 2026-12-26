module

public import QD.Proofs.PResponse.Coercive
public import QD.Proofs.PResponse.Normalize
public import QD.Lib.SampleSum

/-!
# Proposition 17.1: the first line from the second, and the size of the sampled tests (Step 3)

proof of Proposition 17.1.

* `norm_testPairing_sub_le`: "Pair with `f_{2,r}` in the normalized sum `r^{-3}∑_{x∈Λ}`": the pairing differs from
  `r^{-3}∑ f_{2,r}w` by at most `‖f_{2,r}‖_{(r)}‖r^{-2}Yf_{1,r} - w‖_{(r)}` (Cauchy-Schwarz).
* `scaledNorm_sample_le`: "`‖f_{i,r}‖_{(r)} ≤ CJ^{5ν/2}` by the support and supremum bounds": a test supported in the ball of
  radius `K ≥ 1` with `|f| ≤ K` has `‖f_r‖_{(r)} ≤ r^{-3/2}K(2rK + 1)^{3/2}`, at most `3^{3/2}K^{5/2}` for `r ≥ 1`.
-/

@[expose] public section

open scoped Matrix

namespace QD.PResponse

variable {Λ : Finset Site}

/-- `|∑ aₓbₓ| ≤ ‖a‖₂‖b‖₂`. -/
lemma norm_sum_mul_le {n : Type*} [Fintype n] (a b : n → ℂ) :
    ‖∑ x, a x * b x‖ ≤ √(∑ x, ‖a x‖ ^ 2) * √(∑ x, ‖b x‖ ^ 2) := by
  have h := norm_dot_le_l2 (star a) b
  simp only [dotProduct, Pi.star_apply, star_star, norm_star] at h
  exact h

lemma rpow_neg_three_eq {r : ℝ} (hr : 0 < r) : r ^ (-3 : ℤ) = r ^ (-(3 / 2 : ℝ)) * r ^ (-(3 / 2 : ℝ)) := by
  rw [← Real.rpow_add hr, ← Real.rpow_intCast]
  norm_num

/-- **The first line from the second** (proof of Proposition 17.1):
`|⟨f₂, Yf₁⟩_r - r^{-3}∑ f_{2,r}w| ≤
‖f_{2,r}‖_{(r)}‖r^{-2}Yf_{1,r} - w‖_{(r)}`. -/
theorem norm_testPairing_sub_le {r : ℝ} (hr : 0 < r) (f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) (Y : Matrix Λ Λ ℂ)
    (w : Λ → ℂ) :
    ‖testPairing r f₂ Y f₁ - ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, sampleScaled r f₂ x.1 * w x‖ ≤
      scaledNorm r (fun x : Λ => sampleScaled r f₂ x.1) *
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - w) := by
  set a : Λ → ℂ := fun x => sampleScaled r f₂ x.1 with ha
  set v : Λ → ℂ := ((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun y : Λ => sampleScaled r f₁ y.1) - w with hv
  have e : testPairing r f₂ Y f₁ - ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x : Λ, a x * w x =
      ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, a x * v x := by
    rw [testPairing_eq, hv]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    have h5 : ((r ^ (-5 : ℤ) : ℝ) : ℂ) = ((r ^ (-3 : ℤ) : ℝ) : ℂ) * ((r ^ (-2 : ℤ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, ← zpow_add₀ hr.ne']
      norm_num
    rw [h5]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (zpow_nonneg hr.le _), rpow_neg_three_eq hr]
  refine (mul_le_mul_of_nonneg_left (norm_sum_mul_le a v) (by positivity)).trans_eq ?_
  unfold scaledNorm
  ring

/-- **The size of a sampled test** (proof of Proposition 17.1):
`‖f_r‖_{(r)} ≤ r^{-3/2}K(2rK + 1)^{3/2}`. -/
theorem scaledNorm_sample_le {r K : ℝ} (hr : 0 < r) (hK : 0 ≤ K) {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsTestFunctionWithin K f) :
    scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ r ^ (-(3 / 2 : ℝ)) * (K * √((2 * (r * K) + 1) ^ 3)) := by
  have hsum := QD.Lib.SampleSum.sum_norm_sq_sample_le Λ hr hK hf
  unfold scaledNorm
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hr.le _)
  refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg K), Real.sqrt_sq hK]

end QD.PResponse
