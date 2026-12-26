module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.EndpointTilt
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Bounded truncations of endpoint densities

Normalize the cutoffs `min f (n + 1)` using their Gaussian masses. The cutoffs are dominated
by one constant times the original density, uniformly in the truncation level.

## Main results

* `exists_bounded_endpointDensity_approx`: normalized bounded truncations below `C f`.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter QD.FollmerDrift.Endpoint
open scoped NNReal ENNReal Topology

namespace QD.FollmerDrift.Follmer

variable {ι : Type*} [Fintype ι]


/-- Normalized bounded truncations converge pointwise to an endpoint density. A single
finite multiple of the original density dominates the entire sequence. -/
theorem exists_bounded_endpointDensity_approx {f : (EuclideanSpace ℝ ι) → ℝ≥0∞} (hf : IsEndpointDensity f) :
    ∃ (g : ℕ → (EuclideanSpace ℝ ι) → ℝ≥0∞) (C : ℝ≥0∞), C ≠ ⊤ ∧
      (∀ n, IsEndpointDensity (g n)) ∧
      (∀ n, ∃ B : ℝ≥0, ∀ z, g n z ≤ (B : ℝ≥0∞)) ∧
      (∀ n z, g n z ≤ C * f z) ∧ ∀ z, Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
  let γ := stdGaussian (EuclideanSpace ℝ ι)
  let c := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)
  let F := fun n z => min (f z) (c n)
  let a := fun n => ∫⁻ z, F n z ∂γ
  have hcpos (n : ℕ) : 0 < c n := by dsimp [c]; positivity
  have hctop (n : ℕ) : c n ≠ ⊤ := ENNReal.natCast_ne_top _
  have hFm (n : ℕ) : Measurable (F n) := hf.measurable.min measurable_const
  have hmF : Monotone F := fun n m h z => min_le_min_left _ (by
    dsimp only [c]
    exact_mod_cast Nat.add_le_add_right h 1)
  have hma : Monotone a := fun _ _ h => lintegral_mono (hmF h)
  have ha1 (n : ℕ) : a n ≤ 1 := by
    rw [← hf.lintegral_eq_one]
    exact lintegral_mono fun _ => min_le_left _ _
  have hneTop (n : ℕ) : a n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (ha1 n)
  have ha0 : 0 < a 0 := by
    have hS : Function.support (F 0) = Function.support f := by
      ext z
      simp only [Function.mem_support, F, ← pos_iff_ne_zero, lt_min_iff, hcpos 0, and_true]
    change 0 < ∫⁻ z, F 0 z ∂γ
    rw [lintegral_pos_iff_support (hFm 0), hS, ← lintegral_pos_iff_support hf.measurable,
      hf.lintegral_eq_one]
    exact zero_lt_one
  have hapos (n : ℕ) : 0 < a n := ha0.trans_le (hma (Nat.zero_le n))
  have hclim : Tendsto c atTop (𝓝 ⊤) :=
    ENNReal.tendsto_nat_nhds_top.comp (tendsto_add_atTop_nat 1)
  have hFlim (z : (EuclideanSpace ℝ ι)) : Tendsto (fun n => F n z) atTop (𝓝 (f z)) := by
    simpa only [F, min_eq_left le_top] using (tendsto_const_nhds (x := f z)).min hclim
  have hsup (z : (EuclideanSpace ℝ ι)) : (⨆ n, F n z) = f z :=
    tendsto_nhds_unique (tendsto_atTop_iSup fun _ _ h => hmF h z) (hFlim z)
  have hsupA : (⨆ n, a n) = 1 := by
    change (⨆ n, ∫⁻ z, F n z ∂γ) = _
    rw [← lintegral_iSup hFm hmF, lintegral_congr hsup]
    exact hf.lintegral_eq_one
  have halim : Tendsto a atTop (𝓝 1) := hsupA ▸ tendsto_atTop_iSup hma
  let C := (a 0)⁻¹
  have hC : C ≠ ⊤ := ENNReal.inv_ne_top.2 ha0.ne'
  let g := fun n z => (a n)⁻¹ * F n z
  have hgm (n : ℕ) : Measurable (g n) := measurable_const.mul (hFm n)
  have hcap (n : ℕ) : (a n)⁻¹ * c n ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (hapos n).ne') (hctop n)
  have hbound (n : ℕ) : ∀ z, g n z ≤ ((((a n)⁻¹ * c n).toNNReal : ℝ≥0) : ℝ≥0∞) := by
    intro z
    rw [ENNReal.coe_toNNReal (hcap n)]
    exact mul_le_mul' le_rfl (min_le_right _ _)
  refine ⟨g, C, hC, ?_, fun n => ⟨_, hbound n⟩, ?_, ?_⟩
  · intro n
    refine isEndpointDensity_of_le (hgm n) ?_ (hbound n)
    change (∫⁻ z, (a n)⁻¹ * F n z ∂γ) = _
    rw [lintegral_const_mul _ (hFm n)]
    exact ENNReal.inv_mul_cancel (hapos n).ne' (hneTop n)
  · intro n z
    exact mul_le_mul' (ENNReal.inv_le_inv.2 (hma (Nat.zero_le n))) (min_le_left _ _)
  · intro z
    have hinv : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 (1 : ℝ≥0∞)) := by
      simpa only [inv_one] using tendsto_inv_iff.2 halim
    simpa only [g, one_mul] using
      ENNReal.Tendsto.mul hinv (.inl one_ne_zero) (hFlim z) (.inr ENNReal.one_ne_top)

end QD.FollmerDrift.Follmer
