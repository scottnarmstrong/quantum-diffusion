module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Normed.Group.Basic

/-!
# Library: fourth moments from a tail bound

proof of Proposition 22.2 : a tail bound `∫_{|x| > S} (1 + |x|)⁴ dμ ≤ τ` for a finite measure gives the
integrability of `|x|⁴` (the function is bounded on the ball) and bounds the tail `∫_{|x| > A} |x|⁴ dμ` by `τ` for `A ≥ S`.
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.TailMoments

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

lemma pow_four_le_one_add_rpow {t : ℝ} (ht : 0 ≤ t) : t ^ 4 ≤ (1 + t) ^ (4 : ℝ) := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  exact pow_le_pow_left₀ ht (by linarith) 4

lemma integrableOn_pow_four_of_tail {μ : Measure E} {S : ℝ}
    (h : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (4 : ℝ)) {x | S < ‖x‖} μ) (s : Set E) (hs : s ⊆ {x | S < ‖x‖}) :
    IntegrableOn (fun x : E => ‖x‖ ^ 4) s μ := by
  refine (h.mono_set hs).mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact pow_four_le_one_add_rpow (norm_nonneg x)

theorem integrable_pow_four_of_tail {μ : Measure E} [IsFiniteMeasure μ] {S : ℝ}
    (h : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (4 : ℝ)) {x | S < ‖x‖} μ) :
    Integrable (fun x : E => ‖x‖ ^ 4) μ := by
  have hmeas : MeasurableSet {x : E | S < ‖x‖} := measurableSet_lt measurable_const measurable_norm
  have h1 := integrableOn_pow_four_of_tail h _ subset_rfl
  have h2 : IntegrableOn (fun x : E => ‖x‖ ^ 4) {x | S < ‖x‖}ᶜ μ := by
    refine Measure.integrableOn_of_bounded (M := max S 0 ^ 4) (measure_ne_top _ _) (by fun_prop) ?_
    refine (ae_restrict_iff' hmeas.compl).2 (Filter.Eventually.of_forall fun x hx => ?_)
    have hx' : ‖x‖ ≤ S := not_lt.1 hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg x) (hx'.trans (le_max_left _ _)) 4
  rw [← integrableOn_univ, ← Set.union_compl_self {x : E | S < ‖x‖}]
  exact h1.union h2

theorem setIntegral_pow_four_le_of_tail {μ : Measure E} {S A : ℝ} (hSA : S ≤ A)
    (h : IntegrableOn (fun x : E => (1 + ‖x‖) ^ (4 : ℝ)) {x | S < ‖x‖} μ) :
    ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂μ ≤ ∫ x in {y : E | S < ‖y‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂μ := by
  have hsub : {y : E | A < ‖y‖} ⊆ {y : E | S < ‖y‖} := fun y hy => lt_of_le_of_lt hSA hy
  have hA : MeasurableSet {y : E | A < ‖y‖} := measurableSet_lt measurable_const measurable_norm
  calc ∫ x in {y : E | A < ‖y‖}, ‖x‖ ^ 4 ∂μ ≤ ∫ x in {y : E | A < ‖y‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂μ :=
        setIntegral_mono_on (integrableOn_pow_four_of_tail h _ hsub) (h.mono_set hsub) hA
          fun x _ => pow_four_le_one_add_rpow (norm_nonneg x)
    _ ≤ ∫ x in {y : E | S < ‖y‖}, (1 + ‖x‖) ^ (4 : ℝ) ∂μ :=
        setIntegral_mono_set h (Filter.Eventually.of_forall fun x => by positivity)
          (Filter.Eventually.of_forall hsub)

end QD.Lib.TailMoments
