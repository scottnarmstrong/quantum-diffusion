module

public import QD.Proofs.M8Tail.WeightedGronwall
public import QD.Defs.M1.Matrices

/-!
# The inhomogeneous terms in the weighted norm (proof of Lemma 13.9)

"The supremum of the stochastic integral in maximum norm ... By (13.18) the drift and the jumps in the same units add
at most ..."

Deterministic, one sample, in the weight `w ≥ d > 0` (`w = Im g₀ ≥ R⁻¹`):
* `stretch_error`: `|N_y| ≤ a` and `|(Z_ru_r)_y| ≤ b` on `(c, t]` give `|(N + ∫_c^t Zu)_y| ≤ ((a + b(t - c))/d)w_y` (the `eᵢ` of
  `row_chain` from `stretch_delta`);
* `jump_le`: `|(Yv)_y| ≤ ‖Y‖_{∞→∞}K` for `‖v‖_∞ ≤ K`, and in the weight `≤ (‖Y‖_{∞→∞}K/d)w_y` (the `jᵢ` of `row_chain`, with
  `Y = X_{c⁺} - X_{c⁻}` and `QD.M8XjumpClaim.Stmt`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Tail

variable {σ : Type*} [Fintype σ]

lemma le_weight {r d : ℝ} {wy : ℝ} (hr : 0 ≤ r) (hd : 0 < d) (hw : d ≤ wy) : r ≤ r / d * wy := by
  calc r = r / d * d := by field_simp
    _ ≤ r / d * wy := mul_le_mul_of_nonneg_left hw (div_nonneg hr hd.le)

/-- **The stretch error in the weight.** -/
theorem stretch_error {N : σ → ℂ} {F : ℝ → σ → ℂ} {c t a b d : ℝ} (hct : c ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : IntervalIntegrable F volume c t) (hN : ∀ y, ‖N y‖ ≤ a) (hFb : ∀ r ∈ Set.Ioc c t, ∀ y, ‖F r y‖ ≤ b)
    {w : σ → ℝ} (hd : 0 < d) (hw : ∀ y, d ≤ w y) (y : σ) :
    ‖(N + ∫ r in c..t, F r) y‖ ≤ (a + b * (t - c)) / d * w y := by
  have hI : ‖∫ r in c..t, F r y‖ ≤ b * |t - c| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r hr => by
      rw [Set.uIoc_of_le hct] at hr
      exact hFb r hr y
  rw [abs_of_nonneg (sub_nonneg.2 hct)] at hI
  rw [Pi.add_apply, integral_eval hF y]
  refine (norm_add_le _ _).trans ((add_le_add (hN y) hI).trans ?_)
  exact le_weight (add_nonneg ha (mul_nonneg hb (sub_nonneg.2 hct))) hd (hw y)

/-- A row of `Yv` is at most `‖Y‖_{∞→∞}‖v‖_∞`. -/
lemma norm_mulVec_le_normInfInf [Nonempty σ] (Y : Matrix σ σ ℂ) {v : σ → ℂ} {K : ℝ} (hK : 0 ≤ K)
    (hv : ∀ x, ‖v x‖ ≤ K) (y : σ) : ‖(Y *ᵥ v) y‖ ≤ normInfInf Y * K := by
  have hrow : ∑ x, ‖Y y x‖ ≤ normInfInf Y :=
    Finset.le_sup' (f := fun i => ∑ j, ‖Y i j‖) (Finset.mem_univ y)
  calc ‖(Y *ᵥ v) y‖ ≤ ∑ x, ‖Y y x‖ * ‖v x‖ := by
        refine (norm_sum_le _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun x _ => norm_mul _ _
    _ ≤ ∑ x, ‖Y y x‖ * K := Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hv x) (norm_nonneg _)
    _ = (∑ x, ‖Y y x‖) * K := by rw [Finset.sum_mul]
    _ ≤ normInfInf Y * K := mul_le_mul_of_nonneg_right hrow hK

/-- **The jump in the weight.** -/
theorem jump_le [Nonempty σ] (Y : Matrix σ σ ℂ) {v : σ → ℂ} {K J d : ℝ} (hK : 0 ≤ K) (hv : ∀ x, ‖v x‖ ≤ K)
    (hY : normInfInf Y ≤ J) {w : σ → ℝ} (hd : 0 < d) (hw : ∀ y, d ≤ w y) (y : σ) :
    ‖(Y *ᵥ v) y‖ ≤ J * K / d * w y := by
  have h1 := norm_mulVec_le_normInfInf Y hK hv y
  have h2 : normInfInf Y * K ≤ J * K := mul_le_mul_of_nonneg_right hY hK
  exact (h1.trans h2).trans (le_weight ((norm_nonneg _).trans (h1.trans h2)) hd (hw y))

end QD.M8Tail
