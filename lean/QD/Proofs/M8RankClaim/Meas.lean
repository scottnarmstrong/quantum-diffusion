module

public import QD.Defs.M8.Law
public import QD.Lib.M8Stretch.Stop
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# `M8RankClaim`: the drift integrals are measurable

§13.3 ("The construction is measurable in the information at the correction time"). Markov's
inequality is applied to the bound `∑ ℓ_in^{20040} M h̃² ‖Y'‖²_HS` of the ranks. By (13.8), `P'`-almost surely
`Y' = ∫_a^b Ḣ = (H_b - Ĥ_b) - (H_a - Ĥ_a)` for `0 ≤ a ≤ b ≤ s_fin`, a measurable function of the Brownian paths, so the bound is
almost everywhere measurable (no joint measurability of `Ḣ` is needed).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8RankClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P' : Measure Ω}
  {ℱ ℱ' : MeasureTheory.Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ} {W What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
  {Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sF : ℝ≥0}

lemma toNNReal_le {a : ℝ} (ha : 0 ≤ a) (h : a ≤ sF) : a.toNNReal ≤ sF := by
  rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ha]
  exact h

/-- `P'`-almost surely the drift integral over `[a, b] ⊆ [0, s_fin]` is the difference of the two paths. -/
lemma ae_driftIncrement_eq (h : M8.IsLawDrift P' ℱ ℱ' S W What Hdot sF) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ sF) :
    (fun ω => M8.driftIncrement (fun u => Hdot u ω) a b) =ᵐ[P'] fun ω =>
      (hermitianBM S W b.toNNReal ω - hermitianBM S What b.toNNReal ω) -
        (hermitianBM S W a.toNNReal ω - hermitianBM S What a.toNNReal ω) := by
  filter_upwards [h.2.2.2.2.1, h.2.2.2.2.2] with ω hint heq
  have hb' := heq b.toNNReal (toNNReal_le (ha.trans hab) hb)
  have ha' := heq a.toNNReal (toNNReal_le ha (hab.trans hb))
  rw [Real.coe_toNNReal _ (ha.trans hab)] at hb'
  rw [Real.coe_toNNReal _ ha] at ha'
  rw [hb', ha', add_sub_cancel_left, add_sub_cancel_left]
  ext p q
  have hsub : ∀ c : ℝ, 0 ≤ c → c ≤ sF → IntervalIntegrable (fun u => Hdot u ω p q) volume 0 c := fun c hc0 hc =>
    (hint p q).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc (Set.mem_uIcc_of_le hc0 hc))
  simp only [M8.driftIncrement, Matrix.sub_apply, Matrix.of_apply]
  exact (intervalIntegral.integral_interval_sub_left (hsub b (ha.trans hab) hb) (hsub a ha (hab.trans hb))).symm

lemma continuous_hsNorm {m n : Type*} [Fintype m] [Fintype n] : Continuous (hsNorm : Matrix m n ℂ → ℝ) := by
  unfold hsNorm
  fun_prop

/-- The drift integral over `[a, b] ⊆ [0, s_fin]` is almost everywhere measurable. -/
lemma aemeasurable_driftIncrement {P : Measure Ω} (hW : IsBrownianFamily P ℱ W)
    (h : M8.IsLawDrift P' ℱ ℱ' S W What Hdot sF) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ sF) :
    AEMeasurable (fun ω => M8.driftIncrement (fun u => Hdot u ω) a b) P' := by
  have mW : ∀ t : ℝ≥0, Measurable fun ω => hermitianBM S W t ω := fun t =>
    QD.Lib.M8Stretch.measurable_hermitianBM S fun i => (hW.2.2.2.1 i t).mono (ℱ.le t) le_rfl
  have mH : ∀ t : ℝ≥0, Measurable fun ω => hermitianBM S What t ω := fun t =>
    QD.Lib.M8Stretch.measurable_hermitianBM S fun i => (h.2.1.2.2.2.1 i t).mono (ℱ'.le t) le_rfl
  refine (Measurable.aemeasurable ?_).congr (ae_driftIncrement_eq h ha hab hb).symm
  refine Measurable.of_eval_matrix _ fun p q => ?_
  simp only [Matrix.sub_apply]
  exact (((mW _).eval_matrix).sub ((mH _).eval_matrix)).sub (((mW _).eval_matrix).sub ((mH _).eval_matrix))

end QD.M8RankClaim
