module

public import QD.Defs.M8.Setup
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# `M8RankClaim`: Cauchy-Schwarz for the drift integral

§13.3 ("By (13.9)"): `‖∫_a^b Ḣ‖²_HS ≤ (b - a) ∫_a^b ‖Ḣ‖²_HS`, as lower integrals, with no
measurability or integrability of `Ḣ` assumed (a non-integrable entry has integral zero).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace QD.M8RankClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Cauchy-Schwarz for one entry: `|∫_a^b f|² ≤ (b - a) ∫_a^b |f|²`. -/
lemma enorm_intervalIntegral_sq_le {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b) :
    ‖∫ u in a..b, f u‖ₑ ^ 2 ≤ ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, ‖f u‖ₑ ^ 2 := by
  by_cases hf : IntervalIntegrable f volume a b
  · rw [intervalIntegral.integral_of_le hab]
    have hm : AEMeasurable (fun u => ‖f u‖ₑ) (volume.restrict (Set.Ioc a b)) :=
      ((hf.1).aestronglyMeasurable.enorm)
    have h1 := enorm_integral_le_lintegral_enorm (μ := volume.restrict (Set.Ioc a b)) f
    have h2 := ENNReal.lintegral_mul_norm_pow_le (μ := volume.restrict (Set.Ioc a b))
      (f := fun _ => (1 : ℝ≥0∞)) (g := fun u => ‖f u‖ₑ ^ 2) aemeasurable_const (hm.pow_const 2)
      (p := 1 / 2) (q := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    have e1 : ∀ u, (1 : ℝ≥0∞) ^ (1 / 2 : ℝ) * (‖f u‖ₑ ^ 2) ^ (1 / 2 : ℝ) = ‖f u‖ₑ := fun u => by
      rw [ENNReal.one_rpow, one_mul, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    simp only [e1, lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioc, one_mul] at h2
    calc ‖∫ u in Set.Ioc a b, f u‖ₑ ^ 2 ≤ (∫⁻ u in Set.Ioc a b, ‖f u‖ₑ) ^ 2 := by gcongr
      _ ≤ ((ENNReal.ofReal (b - a)) ^ (1 / 2 : ℝ) * (∫⁻ u in Set.Ioc a b, ‖f u‖ₑ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := by
          gcongr
      _ = ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, ‖f u‖ₑ ^ 2 := by
          rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
          norm_num
  · rw [intervalIntegral.integral_undef hf]
    simp

/-- The squared Hilbert-Schmidt norm in `[0, ∞]` is the sum of the squared entries. -/
lemma ofReal_hsNorm_sq {m n : Type*} [Fintype m] [Fintype n] (Z : Matrix m n ℂ) :
    ENNReal.ofReal (hsNorm Z ^ 2) = ∑ i, ∑ j, ‖Z i j‖ₑ ^ 2 := by
  rw [hsNorm, Real.sq_sqrt (by positivity), ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- Lower integrals are superadditive over a finite sum. -/
lemma sum_lintegral_le {ι α : Type*} [MeasurableSpace α] {μ : Measure α} (s : Finset ι) (f : ι → α → ℝ≥0∞) :
    ∑ i ∈ s, ∫⁻ x, f i x ∂μ ≤ ∫⁻ x, ∑ i ∈ s, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine (add_le_add_right ih _).trans ((le_lintegral_add _ _).trans (le_of_eq ?_))
    refine lintegral_congr fun x => ?_
    rw [Finset.sum_insert hi]

/-- **Cauchy-Schwarz for the drift integral**: `‖∫_a^b Ḣ‖²_HS ≤ (b - a) ∫_a^b ‖Ḣ‖²_HS`. -/
lemma hsNorm_driftIncrement_sq_le (Hd : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (hsNorm (M8.driftIncrement Hd a b) ^ 2) ≤
      ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, ENNReal.ofReal (hsNorm (Hd u) ^ 2) := by
  rw [ofReal_hsNorm_sq]
  simp_rw [ofReal_hsNorm_sq]
  calc ∑ i, ∑ j, ‖M8.driftIncrement Hd a b i j‖ₑ ^ 2
      ≤ ∑ i, ∑ j, ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, ‖Hd u i j‖ₑ ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => enorm_intervalIntegral_sq_le hab
    _ = ENNReal.ofReal (b - a) * ∑ i, ∑ j, ∫⁻ u in Set.Ioc a b, ‖Hd u i j‖ₑ ^ 2 := by
        rw [Finset.mul_sum]
        simp_rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (b - a) * ∫⁻ u in Set.Ioc a b, ∑ i, ∑ j, ‖Hd u i j‖ₑ ^ 2 := by
        gcongr
        refine (Finset.sum_le_sum fun i _ => sum_lintegral_le _ _).trans ?_
        exact sum_lintegral_le _ _

end QD.M8RankClaim
