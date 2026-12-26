module

public import QD.Proofs.PPositivity.Paths
public import QD.Proofs.PPositivity.Random
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import Mathlib.Topology.Bases

/-!
# Proposition 15.3: tools for the expectations

The Cauchy–Schwarz step on the event of a failing level, the moments of the denominator of the Ward bound, suprema of continuous
functions over countable dense subsets, and the measurability of the two suprema of (1.8).
-/

public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal NNReal

namespace QD.PPositivity

open QD.Lib.DiagonalResolvent

variable {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- **Cauchy–Schwarz on an event of small probability** (proof of Proposition 15.3). -/
lemma lintegral_indicator_le_of_sq {S : Set Ω} (hS : MeasurableSet S) (Y : Ω → ℝ≥0∞) (hY : AEMeasurable Y P)
    {t K : ℝ} (ht : 0 < t) (hK : 0 ≤ K) (hY2 : ∫⁻ ω, Y ω ^ 2 ∂P ≤ ENNReal.ofReal K)
    (hP : P S ≤ ENNReal.ofReal (t ^ 2)) : ∫⁻ ω, S.indicator Y ω ∂P ≤ ENNReal.ofReal (t * (K + 1)) := by
  have hti : ENNReal.ofReal t * ENNReal.ofReal t⁻¹ = 1 := by
    rw [← ENNReal.ofReal_mul ht.le, mul_inv_cancel₀ ht.ne', ENNReal.ofReal_one]
  have hpt : ∀ ω, S.indicator Y ω ≤
      ENNReal.ofReal t * Y ω ^ 2 + S.indicator (fun _ => ENNReal.ofReal t⁻¹) ω := by
    intro ω
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      by_cases hs : Y ω ≤ ENNReal.ofReal t⁻¹
      · exact le_add_left hs
      refine le_add_right ?_
      have h1 : 1 ≤ ENNReal.ofReal t * Y ω := hti ▸ mul_le_mul' le_rfl (not_le.1 hs).le
      calc Y ω = 1 * Y ω := (one_mul _).symm
        _ ≤ ENNReal.ofReal t * Y ω * Y ω := mul_le_mul' h1 le_rfl
        _ = ENNReal.ofReal t * Y ω ^ 2 := by rw [sq, mul_assoc]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  refine (lintegral_mono hpt).trans ?_
  rw [lintegral_add_left' ((hY.pow_const 2).const_mul _), lintegral_const_mul'' _ (hY.pow_const 2),
    lintegral_indicator_const hS]
  refine (add_le_add (mul_le_mul' le_rfl hY2) (mul_le_mul' le_rfl hP)).trans_eq ?_
  rw [← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (inv_nonneg.2 ht.le), ← ENNReal.ofReal_add
    (mul_nonneg ht.le hK) (mul_nonneg (inv_nonneg.2 ht.le) (sq_nonneg _))]
  congr 1
  field_simp

/-- `(a + 1)² ≤ 2a² + 2`. -/
lemma add_one_sq_le (a : ℝ≥0∞) : (a + 1) ^ 2 ≤ 2 * a ^ 2 + 2 := by
  by_cases ha : a = ∞
  · simp [ha]
  obtain ⟨b, rfl⟩ : ∃ b : ℝ≥0, a = b := ⟨a.toNNReal, (ENNReal.coe_toNNReal ha).symm⟩
  norm_cast
  rw [← NNReal.coe_le_coe]
  push_cast
  nlinarith only [sq_nonneg ((b : ℝ) - 1)]

/-- **Moments of the denominator** (proof of Proposition 15.3), uniform in `M ≥ 1`. -/
lemma denom_moments {C c : ℝ} (hC : 0 < C) (hc : 0 < c) (n : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ (M : ℕ), 1 ≤ M →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P] (H : Ω → Mat M) (x : Site),
      (∀ y : Site, Measurable fun ω => ‖blockOf (H ω) y x‖) →
      (∀ (y : Site) (u : ℝ), C ≤ u →
        P {ω | u < ‖blockOf (H ω) y x‖} ≤ ENNReal.ofReal (C * Real.exp (-(c * M * u ^ 2)))) →
      ∫⁻ ω, ENNReal.ofReal (denom (H ω) x ^ (n + 1)) ∂P ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, h⟩ := block_moments hC hc (2 * (n + 1))
  refine ⟨8 ^ n * (1 + 7 * K), by positivity, fun M hM Ω mΩ P _ H x hm htail => ?_⟩
  set N := QD.Lib.LatticeSupport.starSites x with hN
  have hN7 : N.card ≤ 7 := QD.Lib.LatticeSupport.card_starSites_le x
  have hpt : ∀ ω, denom (H ω) x ^ (n + 1) ≤ 8 ^ n * (1 + ∑ y ∈ N, ‖blockOf (H ω) y x‖ ^ (2 * (n + 1))) := by
    intro ω
    set f : Option Site → ℝ := fun o => o.elim 1 fun y => ‖blockOf (H ω) y x‖ ^ 2 with hf
    have hf0 : ∀ o ∈ Finset.insertNone N, 0 ≤ f o := by
      intro o _
      cases o
      · exact zero_le_one
      · exact sq_nonneg _
    have h1 := pow_sum_le_card_mul_sum_pow hf0 n
    rw [Finset.sum_insertNone, Finset.sum_insertNone, Finset.card_insertNone] at h1
    change (1 + ∑ y ∈ N, ‖blockOf (H ω) y x‖ ^ 2) ^ (n + 1) ≤ _
    refine h1.trans ?_
    have e : ∑ y ∈ N, f (some y) ^ (n + 1) = ∑ y ∈ N, ‖blockOf (H ω) y x‖ ^ (2 * (n + 1)) :=
      Finset.sum_congr rfl fun y _ => (pow_mul _ 2 (n + 1)).symm
    rw [e, show f none = 1 from rfl, one_pow]
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity))
    exact_mod_cast Nat.succ_le_succ hN7
  have hmy : ∀ y : Site, Measurable fun ω => ENNReal.ofReal (‖blockOf (H ω) y x‖ ^ (2 * (n + 1))) := fun y =>
    ((hm y).pow_const _).ennreal_ofReal
  have he : ∀ ω, ENNReal.ofReal (8 ^ n * (1 + ∑ y ∈ N, ‖blockOf (H ω) y x‖ ^ (2 * (n + 1)))) =
      ENNReal.ofReal (8 ^ n) * (1 + ∑ y ∈ N, ENNReal.ofReal (‖blockOf (H ω) y x‖ ^ (2 * (n + 1)))) := by
    intro ω
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add zero_le_one
      (Finset.sum_nonneg fun _ _ => by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_sum_of_nonneg fun _ _ => by positivity]
  refine (lintegral_mono fun ω => (ENNReal.ofReal_le_ofReal (hpt ω)).trans_eq (he ω)).trans ?_
  have hsm : Measurable fun ω => ∑ y ∈ N, ENNReal.ofReal (‖blockOf (H ω) y x‖ ^ (2 * (n + 1))) :=
    Finset.measurable_sum _ fun y _ => hmy y
  rw [lintegral_const_mul _ (measurable_const.fun_add hsm), lintegral_add_left measurable_const, lintegral_const,
    measure_univ, mul_one, lintegral_finsetSum _ fun y _ => hmy y, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
  refine (Finset.sum_le_sum fun y _ => h M hM Ω mΩ P (fun ω => ‖blockOf (H ω) y x‖) (hm y)
    (fun _ => norm_nonneg _) (htail y)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  exact mul_le_mul' (by exact_mod_cast hN7) le_rfl

/-- The norm of a matrix is measurable. -/
lemma measurable_matrix_norm : Measurable fun A : Matrix (Fin M) (Fin M) ℂ => ‖A‖ := by
  have hc : Continuous fun f : Fin M → Fin M → ℂ => ‖(Matrix.of f : Matrix (Fin M) (Fin M) ℂ)‖ :=
    continuous_norm.comp continuous_id
  exact hc.measurable.comp (measurable_pi_iff.2 fun o => measurable_pi_iff.2 fun o' =>
    Matrix.measurable_apply)

variable {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {A : Hil M →ₗ.[ℂ] Hil M}

end QD.PPositivity
