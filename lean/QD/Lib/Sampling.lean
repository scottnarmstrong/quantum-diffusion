module

public import Mathlib.Probability.Martingale.OptionalSampling
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Library: optional sampling at a bounded stopping time for a martingale in continuous time with almost surely continuous paths

The stopping time is approximated from above by dyadic ones, at which Mathlib's countable-range optional sampling applies; the
values are conditional expectations of one variable, hence uniformly integrable.
-/

public section

open MeasureTheory Filter
open scoped NNReal ENNReal Topology

namespace QD.Lib.Sampling

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {X : ℝ≥0 → Ω → ℝ}

/-- The dyadic upper approximation of order `n` of a time. -/
noncomputable def dyadicUp (n : ℕ) (x : ℝ≥0) : ℝ≥0 := (⌈x * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

lemma le_dyadicUp (n : ℕ) (x : ℝ≥0) : x ≤ dyadicUp n x := by
  rw [dyadicUp, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma dyadicUp_le_add (n : ℕ) (x : ℝ≥0) : dyadicUp n x ≤ x + (1 / 2) ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [dyadicUp, div_le_iff₀ h2, add_mul, ← mul_pow, one_div, inv_mul_cancel₀ two_ne_zero, one_pow]
  exact (Nat.ceil_lt_add_one (zero_le (a := x * 2 ^ n))).le

lemma dyadicUp_le_iff (n : ℕ) (x s : ℝ≥0) : dyadicUp n x ≤ s ↔ x ≤ (⌊s * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n := by
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  rw [dyadicUp, div_le_iff₀ h2, le_div_iff₀ h2, ← Nat.le_floor_iff (zero_le (a := s * 2 ^ n)), Nat.ceil_le]

lemma tendsto_dyadicUp (x : ℝ≥0) : Tendsto (fun n => dyadicUp n x) atTop (𝓝 x) := by
  have h : Tendsto (fun n : ℕ => x + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (x + 0)) :=
    tendsto_const_nhds.add (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [add_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => le_dyadicUp n x)
    (fun n => dyadicUp_le_add n x)

lemma isStoppingTime_dyadicUp {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0)) (n : ℕ) :
    IsStoppingTime ℱ fun ω => (dyadicUp n (σ ω) : WithTop ℝ≥0) := by
  intro s
  have hle : (⌊s * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    exact Nat.floor_le zero_le
  have heq : {ω | (dyadicUp n (σ ω) : WithTop ℝ≥0) ≤ (s : WithTop ℝ≥0)} =
      {ω | (σ ω : WithTop ℝ≥0) ≤ (((⌊s * 2 ^ n⌋₊ : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, WithTop.coe_le_coe, dyadicUp_le_iff]
  rw [heq]
  exact ℱ.mono hle _ (hσ _)

/-- **Optional sampling**: for a martingale with almost surely continuous paths and a stopping time `σ` with `t ≤ σ ≤ T`, the value
at `σ` is integrable and has the same integrals as the value at `t` on the events known at `t`. -/
lemma integrable_and_setIntegral_eq_of_stopping [IsFiniteMeasure P] (hX : Martingale X ℱ P)
    (hc : ∀ᵐ ω ∂P, Continuous fun t => X t ω) {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ fun ω => (σ ω : WithTop ℝ≥0))
    {t T : ℝ≥0} (htT : t ≤ T) (htσ : ∀ ω, t ≤ σ ω) (hσT : ∀ ω, σ ω ≤ T) :
    Integrable (fun ω => X (σ ω) ω) P ∧
      ∀ B, MeasurableSet[ℱ t] B → ∫ ω in B, X (σ ω) ω ∂P = ∫ ω in B, X t ω ∂P := by
  set f : ℕ → Ω → ℝ := fun n ω => X (dyadicUp n (σ ω)) ω with hf
  have hτ := isStoppingTime_dyadicUp hσ
  have hbound : ∀ n ω, (dyadicUp n (σ ω) : WithTop ℝ≥0) ≤ ((T + 1 : ℝ≥0) : WithTop ℝ≥0) := by
    intro n ω
    refine WithTop.coe_le_coe.2 ((dyadicUp_le_add n _).trans (add_le_add (hσT ω) ?_))
    exact pow_le_one₀ zero_le (by norm_num)
  have hae : ∀ n, f n =ᵐ[P] condExp (hτ n).measurableSpace P (X (T + 1)) := by
    intro n
    have hcount : (Set.range fun ω => (dyadicUp n (σ ω) : WithTop ℝ≥0)).Countable := by
      refine (Set.countable_range fun k : ℕ => (((k : ℝ≥0) / 2 ^ n : ℝ≥0) : WithTop ℝ≥0)).mono ?_
      rintro _ ⟨ω, rfl⟩
      exact ⟨⌈σ ω * 2 ^ n⌉₊, rfl⟩
    exact hX.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hτ n) (hbound n) hcount
  have hui : UniformIntegrable f 1 P :=
    ((hX.integrable (T + 1)).uniformIntegrable_condExp fun n => (hτ n).measurableSpace_le).ae_eq
      fun n => (hae n).symm
  have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => f n ω) atTop (𝓝 (X (σ ω) ω)) := by
    filter_upwards [hc] with ω hω
    exact (hω.tendsto (σ ω)).comp (tendsto_dyadicUp (σ ω))
  have hint : Integrable (fun ω => X (σ ω) ω) P := hui.integrable_of_ae_tendsto hlim
  refine ⟨hint, fun B hB => ?_⟩
  have hL1 : Tendsto (fun n => eLpNorm (f n - fun ω => X (σ ω) ω) 1 P) atTop (𝓝 0) :=
    tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top (fun n => hui.aestronglyMeasurable n)
      (memLp_one_iff_integrable.2 hint) hui.unifIntegrable hlim
  have htend := tendsto_setIntegral_of_L1' (μ := P) (fun ω => X (σ ω) ω)
    (Eventually.of_forall fun n => memLp_one_iff_integrable.1 (hui.memLp n)) hL1 B
  have hconst : ∀ n, ∫ ω in B, f n ω ∂P = ∫ ω in B, X t ω ∂P := by
    intro n
    have htn : ℱ t ≤ (hτ n).measurableSpace :=
      (hτ n).le_measurableSpace_of_const_le fun ω => WithTop.coe_le_coe.2 ((htσ ω).trans (le_dyadicUp n _))
    rw [setIntegral_congr_ae (ℱ.le t B hB) ((hae n).mono fun ω h _ => h),
      setIntegral_condExp (hτ n).measurableSpace_le (hX.integrable _) (htn B hB)]
    exact (hX.setIntegral_eq (htT.trans (le_add_of_nonneg_right zero_le_one)) hB).symm
  exact tendsto_nhds_unique htend (by simp only [hconst]; exact tendsto_const_nhds)

end QD.Lib.Sampling
