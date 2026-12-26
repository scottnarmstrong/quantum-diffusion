module

public import QD.Proofs.PResponse.Normalize
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proposition 17.1: the targets move along the net (Step 5)

"the changes of the two continuum expressions over a mesh cube are at most
`CJ^{Cν+ν_0/2}r^{-8}`".

* `lines_target_shift`: both lines pass from the targets `(target', w')` to `(target, w)` with the errors increased by
  `|target - target'|` and `2‖w - w'‖_{(r)}`.
* `norm_integral_mul_le`: for a test `f` supported in the ball of radius `K` with `|f| ≤ K`, and `|g| ≤ c`,
  `|∫ f g| ≤ K c |B_K|`.
-/

@[expose] public section

open scoped Matrix
open MeasureTheory

namespace QD.PResponse

variable {Λ : Finset Site}

/-- **The targets of both lines move** (proof of Proposition 17.1). -/
theorem lines_target_shift {r P V t s : ℝ} (hr : 0 < r) {Y : Matrix Λ Λ ℂ} {f₁ f₂ : EuclideanSpace ℝ (Fin 3) → ℂ}
    {target target' : ℂ} {w w' : Λ → ℂ} (hP : ‖testPairing r f₂ Y f₁ - target'‖ ≤ P)
    (hV : scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w') +
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w') ≤ V)
    (ht : ‖target' - target‖ ≤ t) (hs : scaledNorm r (w' - w) ≤ s) :
    ‖testPairing r f₂ Y f₁ - target‖ ≤ P + t ∧
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) +
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1) - w) ≤ V + 2 * s := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (testPairing r f₂ Y f₁) target' target
  have h2 := scaledNorm_sub_le hr.le (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Y *ᵥ fun x : Λ => sampleScaled r f₁ x.1)) w' w
  have h3 := scaledNorm_sub_le hr.le (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (Yᵀ *ᵥ fun x : Λ => sampleScaled r f₁ x.1)) w' w
  exact ⟨by linarith, by linarith⟩

/-- **`|∫ f g| ≤ K c |B_K|`** for a test supported in the ball of radius `K`, `|f| ≤ K`, `|g| ≤ c`. -/
theorem norm_integral_mul_le {K c : ℝ} (hK : 0 ≤ K) {f g : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hsupp : tsupport f ⊆ Metric.closedBall 0 K) (hf : ∀ x, ‖f x‖ ≤ K) (hg : ∀ x, ‖g x‖ ≤ c) :
    ‖∫ x, f x * g x‖ ≤ K * c * (volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) K)).toReal := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hg 0)
  set B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) K with hB
  have hfin : volume B ≠ ⊤ := (measure_closedBall_lt_top).ne
  have hint : Integrable (B.indicator fun _ => K * c) volume :=
    (integrableOn_const hfin).integrable_indicator measurableSet_closedBall
  have hpt : ∀ x, ‖f x * g x‖ ≤ B.indicator (fun _ => K * c) x := fun x => by
    by_cases hx : x ∈ B
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (hf x) (hg x) (norm_nonneg _) hK
    · have h0 : f x = 0 := by
        by_contra hne
        exact hx (hsupp (subset_tsupport _ hne))
      rw [Set.indicator_of_notMem hx, h0, zero_mul, norm_zero]
  refine (norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall hpt)).trans_eq ?_
  rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, measureReal_def]
  ring

end QD.PResponse
