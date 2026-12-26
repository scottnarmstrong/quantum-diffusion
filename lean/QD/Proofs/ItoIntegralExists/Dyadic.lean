module

public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# Dyadic floors and ceilings of times, dyadic ceilings of stopping times

* `dyadicFloor n t`, `dyadicCeil n t`: the grid points of `2⁻ⁿ ℕ` just below and above `t`.
* `ceilST n τ`: the dyadic ceiling of a `WithTop ℝ≥0`-valued stopping time: a stopping time with countable range,
  `τ ≤ ceilST n τ ≤ τ + 2⁻ⁿ`.

The first part is adapted from the `MarkovProcess` repository
(`MarkovProcess/Path/StoppingTimeDyadicCeiling.lean`, Apache 2.0), extended here to stopping times with value `⊤`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal

namespace QD.ItoIntegralExists

/-- The level-`n` dyadic ceiling of a time. -/
noncomputable def dyadicCeil (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨(⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ : ℝ) / 2 ^ n, by positivity⟩

/-- The level-`n` dyadic floor of a time. -/
noncomputable def dyadicFloor (n : ℕ) (t : ℝ≥0) : ℝ≥0 :=
  ⟨(⌊(2 ^ n : ℝ) * (t : ℝ)⌋₊ : ℝ) / 2 ^ n, by positivity⟩

theorem coe_dyadicCeil (n : ℕ) (t : ℝ≥0) :
    ((dyadicCeil n t : ℝ≥0) : ℝ) = (⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ : ℝ) / 2 ^ n := rfl

theorem coe_dyadicFloor (n : ℕ) (t : ℝ≥0) :
    ((dyadicFloor n t : ℝ≥0) : ℝ) = (⌊(2 ^ n : ℝ) * (t : ℝ)⌋₊ : ℝ) / 2 ^ n := rfl

theorem le_dyadicCeil (n : ℕ) (t : ℝ≥0) : t ≤ dyadicCeil n t := by
  rw [← NNReal.coe_le_coe, coe_dyadicCeil, le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  calc (t : ℝ) * 2 ^ n = (2 ^ n : ℝ) * (t : ℝ) := by ring
    _ ≤ (⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ : ℝ) := Nat.le_ceil _

theorem dyadicFloor_le (n : ℕ) (t : ℝ≥0) : dyadicFloor n t ≤ t := by
  rw [← NNReal.coe_le_coe, coe_dyadicFloor, div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
  calc (⌊(2 ^ n : ℝ) * (t : ℝ)⌋₊ : ℝ) ≤ (2 ^ n : ℝ) * (t : ℝ) := Nat.floor_le (by positivity)
    _ = (t : ℝ) * 2 ^ n := by ring

theorem dyadicCeil_le_add (n : ℕ) (t : ℝ≥0) : dyadicCeil n t ≤ t + (2 ^ n : ℝ≥0)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hinv : ((2 : ℝ) ^ n)⁻¹ * 2 ^ n = 1 := inv_mul_cancel₀ (ne_of_gt h2)
  rw [← NNReal.coe_le_coe, coe_dyadicCeil, NNReal.coe_add, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_ofNat, div_le_iff₀ h2]
  calc (⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ : ℝ) ≤ (2 ^ n : ℝ) * (t : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
    _ = ((t : ℝ) + ((2 : ℝ) ^ n)⁻¹) * 2 ^ n := by rw [add_mul, hinv]; ring

theorem le_dyadicFloor_add (n : ℕ) (t : ℝ≥0) : t ≤ dyadicFloor n t + (2 ^ n : ℝ≥0)⁻¹ := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hinv : ((2 : ℝ) ^ n)⁻¹ * 2 ^ n = 1 := inv_mul_cancel₀ (ne_of_gt h2)
  rw [← NNReal.coe_le_coe, NNReal.coe_add, coe_dyadicFloor, NNReal.coe_inv, NNReal.coe_pow,
    NNReal.coe_ofNat, div_add' _ _ _ (ne_of_gt h2), le_div_iff₀ h2]
  have := Nat.lt_floor_add_one ((2 ^ n : ℝ) * (t : ℝ))
  have h3 : ((2 : ℝ) ^ n)⁻¹ * 2 ^ n * 2 ^ n = 2 ^ n := by rw [hinv, one_mul]
  nlinarith

/-- The dyadic ceiling lies below a time exactly when the time's dyadic floor lies above. -/
theorem dyadicCeil_le_iff (n : ℕ) (t i : ℝ≥0) : dyadicCeil n t ≤ i ↔ t ≤ dyadicFloor n i := by
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have hfloor : ⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ ≤ ⌊(2 ^ n : ℝ) * (i : ℝ)⌋₊ ↔
      ((⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ : ℕ) : ℝ) ≤ (2 ^ n : ℝ) * (i : ℝ) :=
    Nat.le_floor_iff (by positivity)
  have h1 : dyadicCeil n t ≤ i ↔ ⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ ≤ ⌊(2 ^ n : ℝ) * (i : ℝ)⌋₊ := by
    rw [← NNReal.coe_le_coe, coe_dyadicCeil, div_le_iff₀ h2, hfloor, mul_comm ((2 : ℝ) ^ n) (i : ℝ)]
  have h3 : t ≤ dyadicFloor n i ↔ ⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ ≤ ⌊(2 ^ n : ℝ) * (i : ℝ)⌋₊ := by
    rw [← NNReal.coe_le_coe, coe_dyadicFloor, le_div_iff₀ h2, Nat.ceil_le,
      mul_comm ((2 : ℝ) ^ n) (t : ℝ)]
  exact h1.trans h3.symm

theorem tendsto_inv_two_pow : Tendsto (fun n : ℕ ↦ (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 0) := by
  have hhalf : ((2 : ℝ≥0))⁻¹ < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_inv, NNReal.coe_ofNat, NNReal.coe_one]
    norm_num
  simpa only [inv_pow] using NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hhalf

theorem tendsto_dyadicCeil (t : ℝ≥0) : Tendsto (fun n ↦ dyadicCeil n t) atTop (𝓝 t) := by
  have hupper : Tendsto (fun n : ℕ ↦ t + (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 t) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_inv_two_pow
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ le_dyadicCeil n t) (fun n ↦ dyadicCeil_le_add n t)

theorem tendsto_dyadicFloor (t : ℝ≥0) : Tendsto (fun n ↦ dyadicFloor n t) atTop (𝓝 t) := by
  have hlow : Tendsto (fun n : ℕ ↦ t - (2 ^ n : ℝ≥0)⁻¹) atTop (𝓝 t) := by
    simpa only [tsub_zero] using tendsto_const_nhds.sub tendsto_inv_two_pow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ dyadicFloor_le n t)
  exact tsub_le_iff_right.mpr (le_dyadicFloor_add n t)

/-- The level-`n` dyadic grid point with index `k`. -/
noncomputable def dyadicGrid (n k : ℕ) : ℝ≥0 := ⟨(k : ℝ) / 2 ^ n, by positivity⟩

theorem coe_dyadicGrid (n k : ℕ) : ((dyadicGrid n k : ℝ≥0) : ℝ) = (k : ℝ) / 2 ^ n := rfl

theorem dyadicFloor_eq_grid (n : ℕ) (t : ℝ≥0) :
    dyadicFloor n t = dyadicGrid n ⌊(2 ^ n : ℝ) * (t : ℝ)⌋₊ := rfl

theorem dyadicCeil_eq_grid (n : ℕ) (t : ℝ≥0) :
    dyadicCeil n t = dyadicGrid n ⌈(2 ^ n : ℝ) * (t : ℝ)⌉₊ := rfl

theorem dyadicGrid_mono (n : ℕ) : Monotone (dyadicGrid n) := by
  intro k l hkl
  rw [← NNReal.coe_le_coe]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hkl) (by positivity)

theorem dyadicGrid_succ_level (n k : ℕ) : dyadicGrid (n + 1) (2 * k) = dyadicGrid n k := by
  apply NNReal.eq
  rw [coe_dyadicGrid, coe_dyadicGrid, pow_succ]
  push_cast
  field_simp

/-! ### Dyadic ceilings of stopping times -/

/-- The level-`n` dyadic ceiling of a `WithTop ℝ≥0`-valued time (`⊤` stays `⊤`). -/
noncomputable def ceilST {Ω : Type*} (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : WithTop ℝ≥0 :=
  (τ ω).map (dyadicCeil n)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

theorem le_ceilST (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : τ ω ≤ ceilST n τ ω := by
  unfold ceilST
  cases τ ω
  · exact le_rfl
  · rename_i t
    exact WithTop.coe_le_coe.mpr (le_dyadicCeil n t)

theorem ceilST_le_iff (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (i : ℝ≥0) :
    ceilST n τ ω ≤ i ↔ τ ω ≤ dyadicFloor n i := by
  unfold ceilST
  cases τ ω
  · simp only [WithTop.map_top, top_le_iff, WithTop.coe_ne_top]
  · rename_i t
    simp only [WithTop.map_coe, WithTop.coe_le_coe]
    exact dyadicCeil_le_iff n t i

theorem isStoppingTime_ceilST {ℱ : Filtration ℝ≥0 mΩ} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    (n : ℕ) : IsStoppingTime ℱ (ceilST n τ) := by
  intro i
  refine (ℱ.mono (dyadicFloor_le n i) _ (hτ (dyadicFloor n i))).congr ?_
  ext ω
  simp only [Set.mem_ofPred_eq]
  exact (ceilST_le_iff n τ ω i).symm

theorem countable_range_ceilST (n : ℕ) (τ : Ω → WithTop ℝ≥0) : (Set.range (ceilST n τ)).Countable := by
  refine ((Set.countable_range (fun k : ℕ ↦ ((dyadicGrid n k : ℝ≥0) : WithTop ℝ≥0))).union
    (Set.countable_singleton (⊤ : WithTop ℝ≥0))).mono ?_
  rintro x ⟨ω, rfl⟩
  unfold ceilST
  cases τ ω
  · exact Or.inr rfl
  · rename_i t
    exact Or.inl ⟨_, (congrArg _ (dyadicCeil_eq_grid n t)).symm⟩

theorem ceilST_eq_top_iff (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) : ceilST n τ ω = ⊤ ↔ τ ω = ⊤ := by
  unfold ceilST
  cases τ ω
  · simp
  · rename_i t
    simp only [WithTop.map_coe, WithTop.coe_ne_top]

theorem ceilST_coe (n : ℕ) (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) (h : τ ω = t) :
    ceilST n τ ω = (dyadicCeil n t : WithTop ℝ≥0) := by
  unfold ceilST
  rw [h]
  rfl

theorem untopA_coe (t : ℝ≥0) : ((t : WithTop ℝ≥0)).untopA = t := rfl

/-- `min t (ceilST n τ)` converges to `min t τ` in `ℝ≥0`. -/
theorem tendsto_min_ceilST (τ : Ω → WithTop ℝ≥0) (ω : Ω) (t : ℝ≥0) :
    Tendsto (fun n ↦ ((min (t : WithTop ℝ≥0) (ceilST n τ ω)).untopA : ℝ≥0)) atTop
      (𝓝[≥] ((min (t : WithTop ℝ≥0) (τ ω)).untopA)) := by
  cases h : τ ω
  · have : ∀ n, ceilST n τ ω = ⊤ := fun n ↦ (ceilST_eq_top_iff n τ ω).mpr h
    simp only [this, le_top, min_eq_left, untopA_coe]
    exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_const_nhds
      (Eventually.of_forall fun _ ↦ Set.mem_Ici.mpr le_rfl)
  · rename_i s
    have hc : ∀ n, ceilST n τ ω = (dyadicCeil n s : WithTop ℝ≥0) := fun n ↦ ceilST_coe n τ ω s h
    simp only [hc, ← WithTop.coe_min, untopA_coe]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.min (tendsto_dyadicCeil s))
      (Eventually.of_forall fun n ↦ Set.mem_Ici.mpr (min_le_min_left t (le_dyadicCeil n s)))

end QD.ItoIntegralExists
