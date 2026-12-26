module

public import QD.Lib.TailMoments
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Proposition 22.3, Step 6: fourth moments from tail bounds

proof of Proposition 22.2. Lemma 22.6 bounds `∫_{|x| > 2r^ε} (1 + |x|)^4 dπ_t`; with the bound `|x|⁴ ≤ (2r^ε)⁴` inside
the ball, `|x|⁴` is `π_t`-integrable and its integral outside the ball is at most the tail bound.
-/

@[expose] public section

open MeasureTheory

namespace QD.Wide

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]

lemma measurableSet_norm_gt (A : ℝ) : MeasurableSet {x : E | A < ‖x‖} :=
  measurableSet_lt measurable_const measurable_norm

/-- A finite bound on `∫⁻ (1 + |x|)^n` gives integrability and the bound for the Bochner integral. -/
lemma integrable_of_lintegral_le {ν : Measure E} (n : ℕ) {B : ℝ}
    (h : ∫⁻ x, ENNReal.ofReal ((1 + ‖x‖) ^ n) ∂ν ≤ ENNReal.ofReal B) :
    Integrable (fun x : E => (1 + ‖x‖) ^ n) ν ∧ ∫ x, (1 + ‖x‖) ^ n ∂ν ≤ max B 0 := by
  have hm : AEStronglyMeasurable (fun x : E => (1 + ‖x‖) ^ n) ν :=
    ((measurable_const.add measurable_norm).pow_const n).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[ν] fun x : E => (1 + ‖x‖) ^ n := Filter.Eventually.of_forall fun x => by positivity
  have hi : Integrable (fun x : E => (1 + ‖x‖) ^ n) ν :=
    ⟨hm, (hasFiniteIntegral_iff_ofReal h0).2 (h.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans (by rw [ENNReal.toReal_ofReal'])

omit [MeasurableSpace E] [OpensMeasurableSpace E] in
/-- `|x|^k ≤ (1 + |x|)^n` for `k ≤ n`. -/
lemma pow_le_one_add_pow (x : E) {k n : ℕ} (hkn : k ≤ n) : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ n :=
  (pow_le_pow_left₀ (norm_nonneg _) (by linarith [norm_nonneg x]) k).trans
    (pow_le_pow_right₀ (by linarith [norm_nonneg x]) hkn)

end QD.Wide
