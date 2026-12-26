module

public import QD.Proofs.ItoIntegralExists.Cells
public import QD.Proofs.ItoIntegralExists.Dyadic
public import QD.Proofs.ItoIntegralExists.Energy
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Function.Floor

/-!
# Dyadic simple integrands

A simple integrand of level `m` is `stepProc m ξ i s = ξ (cellIdx m s) i` (the value `ξ k` on the dyadic cell
`(k 2⁻ᵐ, (k+1) 2⁻ᵐ]`), with `ℱ (k 2⁻ᵐ)`-measurable bounded coefficients vanishing for `k ≥ N` (`IsSimple`). Its integral is
`cellInt (dyadicGrid m) N ξ W`. Refinement to a finer level does not change the integrand or the integral, and the
`L²` isometry `‖∫ ξ dW‖₂² = 𝔼 ∫₀ᵗ ∑ᵢ ξᵢ²` holds (`eLpNorm_cellInt_sq`).
-/

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.ItoIntegralExists

variable {Ω κ : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The index `k` of the dyadic cell `(k 2⁻ᵐ, (k+1) 2⁻ᵐ]` containing `s > 0` (and `0` for `s = 0`). -/
noncomputable def cellIdx (m : ℕ) (s : ℝ≥0) : ℕ := ⌈(2 ^ m : ℝ) * (s : ℝ)⌉₊ - 1

theorem dyadicGrid_lt_iff (m a b : ℕ) : dyadicGrid m a < dyadicGrid m b ↔ a < b := by
  rw [← NNReal.coe_lt_coe, coe_dyadicGrid, coe_dyadicGrid, div_lt_div_iff_of_pos_right (by positivity),
    Nat.cast_lt]

theorem dyadicGrid_level_add (m d k : ℕ) : dyadicGrid (m + d) (k * 2 ^ d) = dyadicGrid m k := by
  apply NNReal.eq
  rw [coe_dyadicGrid, coe_dyadicGrid, pow_add]
  push_cast
  field_simp

theorem dyadicGrid_zero (m : ℕ) : dyadicGrid m 0 = 0 := by
  apply NNReal.eq
  rw [coe_dyadicGrid, NNReal.coe_zero, Nat.cast_zero, zero_div]

theorem le_dyadicGrid_ceil (m : ℕ) (t : ℝ≥0) {K : ℕ} (hK : ⌈(2 ^ m : ℝ) * (t : ℝ)⌉₊ ≤ K) :
    t ≤ dyadicGrid m K :=
  (le_dyadicCeil m t).trans (dyadicGrid_mono m hK)

theorem cellIdx_eq {m k : ℕ} {s : ℝ≥0} (h1 : dyadicGrid m k < s) (h2 : s ≤ dyadicGrid m (k + 1)) :
    cellIdx m s = k := by
  rw [← NNReal.coe_lt_coe, coe_dyadicGrid, div_lt_iff₀ (by positivity)] at h1
  rw [← NNReal.coe_le_coe, coe_dyadicGrid, le_div_iff₀ (by positivity)] at h2
  have : ⌈(2 ^ m : ℝ) * (s : ℝ)⌉₊ = k + 1 := by
    rw [Nat.ceil_eq_iff (by omega)]
    push_cast at h2 ⊢
    constructor <;> linarith [mul_comm ((2 : ℝ) ^ m) (s : ℝ)]
  unfold cellIdx
  omega

theorem cellIdx_spec (m : ℕ) {s : ℝ≥0} (hs : 0 < s) :
    dyadicGrid m (cellIdx m s) < s ∧ s ≤ dyadicGrid m (cellIdx m s + 1) := by
  have hx : 0 < (2 ^ m : ℝ) * (s : ℝ) := by positivity
  have hc : 1 ≤ ⌈(2 ^ m : ℝ) * (s : ℝ)⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hx).ne'
  have h1 := Nat.ceil_lt_add_one hx.le
  have h2 := Nat.le_ceil ((2 ^ m : ℝ) * (s : ℝ))
  have he : cellIdx m s + 1 = ⌈(2 ^ m : ℝ) * (s : ℝ)⌉₊ := by unfold cellIdx; omega
  have hcast : ((cellIdx m s : ℕ) : ℝ) = (⌈(2 ^ m : ℝ) * (s : ℝ)⌉₊ : ℝ) - 1 := by
    rw [← he]; push_cast; ring
  rw [← NNReal.coe_lt_coe, ← NNReal.coe_le_coe, coe_dyadicGrid, coe_dyadicGrid, he,
    div_lt_iff₀ (by positivity), le_div_iff₀ (by positivity), hcast]
  constructor <;> linarith [mul_comm ((2 : ℝ) ^ m) (s : ℝ)]

theorem cellIdx_zero (m : ℕ) : cellIdx m 0 = 0 := by simp [cellIdx]

theorem cellIdx_refine (m d : ℕ) (s : ℝ≥0) : cellIdx (m + d) s / 2 ^ d = cellIdx m s := by
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ s) with hs | hs
  · subst hs
    simp [cellIdx_zero]
  obtain ⟨h1, h2⟩ := cellIdx_spec m hs
  obtain ⟨h1', h2'⟩ := cellIdx_spec (m + d) hs
  apply Nat.div_eq_of_lt_le
  · rw [← dyadicGrid_level_add m d] at h1
    have := (dyadicGrid_lt_iff _ _ _).mp (h1.trans_le h2')
    omega
  · rw [← dyadicGrid_level_add m d] at h2
    exact (dyadicGrid_lt_iff _ _ _).mp (h1'.trans_le h2)

theorem measurable_cellIdx (m : ℕ) : Measurable (cellIdx m) :=
  (measurable_from_nat (f := fun n : ℕ ↦ n - 1)).comp
    (measurable_const.mul measurable_coe_nnreal_real : Measurable fun s : ℝ≥0 ↦ (2 ^ m : ℝ) * (s : ℝ)).nat_ceil

/-- The step process with coefficients `ξ` at level `m`. -/
noncomputable def stepProc (m : ℕ) (ξ : ℕ → κ → Ω → ℝ) (i : κ) (s : ℝ≥0) (ω : Ω) : ℝ := ξ (cellIdx m s) i ω

/-- The coefficients of a level-`m` step process seen at level `m + d`. -/
def refineCoeff (d : ℕ) (ξ : ℕ → κ → Ω → ℝ) (k : ℕ) : κ → Ω → ℝ := ξ (k / 2 ^ d)

theorem stepProc_refine (m d : ℕ) (ξ : ℕ → κ → Ω → ℝ) :
    stepProc (m + d) (refineCoeff d ξ) = stepProc m ξ := by
  funext i s ω
  simp only [stepProc, refineCoeff, cellIdx_refine]

/-- A simple integrand at level `m` with at most `N` nonzero cells. -/
def IsSimple (ℱ : Filtration ℝ≥0 mΩ) (m N : ℕ) (ξ : ℕ → κ → Ω → ℝ) : Prop :=
  IsCellCoeff ℱ (dyadicGrid m) ξ ∧ ∀ k, N ≤ k → ∀ i ω, ξ k i ω = 0

theorem IsSimple.refine {m N : ℕ} {ξ : ℕ → κ → Ω → ℝ} (h : IsSimple ℱ m N ξ) (d : ℕ) :
    IsSimple ℱ (m + d) (N * 2 ^ d) (refineCoeff d ξ) := by
  obtain ⟨⟨hm, C, hC⟩, hz⟩ := h
  refine ⟨⟨fun k i ↦ ?_, C, fun k i ω ↦ hC _ i ω⟩, fun k hk i ω ↦ hz _ ?_ i ω⟩
  · have : dyadicGrid m (k / 2 ^ d) ≤ dyadicGrid (m + d) k := by
      rw [← dyadicGrid_level_add m d]
      exact dyadicGrid_mono _ (Nat.div_mul_le_self k _)
    exact (hm (k / 2 ^ d) i).mono (ℱ.mono this) le_rfl
  · exact (Nat.le_div_iff_mul_le (by positivity)).mpr hk

theorem IsSimple.mono {m N N' : ℕ} {ξ : ℕ → κ → Ω → ℝ} (h : IsSimple ℱ m N ξ) (hN : N ≤ N') :
    IsSimple ℱ m N' ξ :=
  ⟨h.1, fun k hk ↦ h.2 k (hN.trans hk)⟩

theorem IsSimple.lin {m N : ℕ} {ξ η : ℕ → κ → Ω → ℝ} (hξ : IsSimple ℱ m N ξ) (hη : IsSimple ℱ m N η)
    (a b : ℝ) : IsSimple ℱ m N (fun k i ω ↦ a * ξ k i ω + b * η k i ω) := by
  obtain ⟨⟨hm, C, hC⟩, hz⟩ := hξ
  obtain ⟨⟨hm', C', hC'⟩, hz'⟩ := hη
  refine ⟨⟨fun k i ↦ ((hm k i).const_mul a).add ((hm' k i).const_mul b), |a| * C + |b| * C',
    fun k i ω ↦ ?_⟩, fun k hk i ω ↦ by simp [hz k hk i ω, hz' k hk i ω]⟩
  calc |a * ξ k i ω + b * η k i ω| ≤ |a * ξ k i ω| + |b * η k i ω| := abs_add_le _ _
    _ ≤ |a| * C + |b| * C' := by
      rw [abs_mul, abs_mul]
      gcongr
      exacts [hC k i ω, hC' k i ω]

theorem stepProc_lin (m : ℕ) (ξ η : ℕ → κ → Ω → ℝ) (a b : ℝ) :
    stepProc m (fun k i ω ↦ a * ξ k i ω + b * η k i ω) =
      fun i s ω ↦ a * stepProc m ξ i s ω + b * stepProc m η i s ω := rfl

theorem cellInt_lin (g : ℕ → ℝ≥0) (N : ℕ) [Fintype κ] (ξ η : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ) (a b : ℝ)
    (t : ℝ≥0) (ω : Ω) :
    cellInt g N (fun k i ω ↦ a * ξ k i ω + b * η k i ω) B t ω = a * cellInt g N ξ B t ω + b * cellInt g N η B t ω := by
  simp only [cellInt, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

theorem cellInt_extend [Fintype κ] {m N N' : ℕ} {ξ : ℕ → κ → Ω → ℝ} (h : IsSimple ℱ m N ξ) (hN : N ≤ N')
    (B : κ → ℝ≥0 → Ω → ℝ) : cellInt (dyadicGrid m) N' ξ B = cellInt (dyadicGrid m) N ξ B := by
  funext t ω
  refine (Finset.sum_subset (Finset.range_subset_range.mpr hN) fun k _ hk ↦ ?_).symm
  have hk' : N ≤ k := by simpa using hk
  simp [h.2 k hk']

theorem cellInt_refine [Fintype κ] (m d N : ℕ) (ξ : ℕ → κ → Ω → ℝ) (B : κ → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    cellInt (dyadicGrid (m + d)) (N * 2 ^ d) (refineCoeff d ξ) B t ω = cellInt (dyadicGrid m) N ξ B t ω := by
  induction N with
  | zero => simp [cellInt]
  | succ N ih =>
    rw [show (N + 1) * 2 ^ d = N * 2 ^ d + 2 ^ d by ring]
    unfold cellInt at ih ⊢
    rw [Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have hdiv : ∀ j < 2 ^ d, (N * 2 ^ d + j) / 2 ^ d = N := fun j hj ↦
      Nat.div_eq_of_lt_le (by omega) (by rw [add_mul, one_mul]; omega)
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [refineCoeff, hdiv j (Finset.mem_range.mp hj)], Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum]
    congr 1
    have := Finset.sum_range_sub (fun j ↦ B i (min t (dyadicGrid (m + d) (N * 2 ^ d + j))) ω) (2 ^ d)
    simp only [add_zero] at this
    rw [show N * 2 ^ d + 2 ^ d = (N + 1) * 2 ^ d by ring, dyadicGrid_level_add, dyadicGrid_level_add] at this
    rw [← this]
    rfl

/-! ### Integrals of step functions -/

theorem integral_step_mul (m N : ℕ) (c : ℕ → ℝ) (hc : ∀ k, N ≤ k → c k = 0) {h : ℝ → ℝ} (t : ℝ≥0)
    (hh : IntervalIntegrable h volume 0 t) :
    ∫ s in (0 : ℝ)..t, c (cellIdx m s.toNNReal) * h s =
      ∑ k ∈ Finset.range N, c k * ∫ s in min (t : ℝ) (dyadicGrid m k)..min (t : ℝ) (dyadicGrid m (k + 1)), h s := by
  set a : ℕ → ℝ := fun k ↦ min (t : ℝ) (dyadicGrid m k) with ha
  set K := max N ⌈(2 ^ m : ℝ) * (t : ℝ)⌉₊
  have ha0 : a 0 = 0 := by simp [ha, dyadicGrid_zero]
  have haK : a K = t := by
    simp only [ha]
    exact min_eq_left (NNReal.coe_le_coe.mpr (le_dyadicGrid_ceil m t (le_max_right _ _)))
  have hamono : ∀ k, a k ≤ a (k + 1) := fun k ↦
    min_le_min_left _ (NNReal.coe_le_coe.mpr (dyadicGrid_mono m (Nat.le_succ k)))
  have hsub : ∀ k, Set.uIcc (a k) (a (k + 1)) ⊆ Set.uIcc 0 (t : ℝ) := by
    intro k
    rw [Set.uIcc_of_le (hamono k), Set.uIcc_of_le (NNReal.coe_nonneg t)]
    exact Set.Icc_subset_Icc (le_min (NNReal.coe_nonneg t) (NNReal.coe_nonneg _)) (min_le_left _ _)
  have heq : ∀ k, Set.EqOn (fun s ↦ c (cellIdx m s.toNNReal) * h s) (fun s ↦ c k * h s) (Set.Ioc (a k) (a (k + 1))) := by
    intro k s hs
    have hst : s ≤ t := hs.2.trans (min_le_left _ _)
    have hs1 : s ≤ dyadicGrid m (k + 1) := hs.2.trans (min_le_right _ _)
    have hs0 : (dyadicGrid m k : ℝ) < s := by
      rcases le_total (t : ℝ) (dyadicGrid m k) with h' | h'
      · exact absurd (hs.1.trans_le hst) (by simp [ha, min_eq_left h'])
      · simpa [ha, min_eq_right h'] using hs.1
    simp only
    rw [cellIdx_eq (Real.lt_toNNReal_iff_coe_lt.mpr hs0) (Real.toNNReal_le_iff_le_coe.mpr hs1)]
  have hint : ∀ k < K, IntervalIntegrable (fun s ↦ c (cellIdx m s.toNNReal) * h s) volume (a k) (a (k + 1)) := by
    intro k _
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hamono k)]
    have := ((hh.mono_set (hsub k)).const_mul (c k))
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (hamono k)] at this
    exact this.congr_fun (heq k).symm measurableSet_Ioc
  have key := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [ha0, haK] at key
  rw [← key]
  have hpiece : ∀ k, ∫ s in a k..a (k + 1), c (cellIdx m s.toNNReal) * h s = c k * ∫ s in a k..a (k + 1), h s := by
    intro k
    rw [intervalIntegral.integral_of_le (hamono k), intervalIntegral.integral_of_le (hamono k),
      setIntegral_congr_fun measurableSet_Ioc (heq k), integral_const_mul]
  simp only [hpiece]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (le_max_left _ _)) fun k _ hk ↦ ?_).symm
  simp [hc k (by simpa using hk)]

theorem integrableOn_step (m N : ℕ) (c : ℕ → ℝ) (hc : ∀ k, N ≤ k → c k = 0) (t : ℝ≥0) :
    IntegrableOn (fun s : ℝ ↦ c (cellIdx m s.toNNReal)) (Set.Icc 0 t) volume := by
  refine Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.range N, |c k|) (by simp)
    ((measurable_from_nat.comp ((measurable_cellIdx m).comp measurable_real_toNNReal)).aestronglyMeasurable)
    (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hk : cellIdx m s.toNNReal < N
  · exact Finset.single_le_sum (f := fun k ↦ |c k|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hk)
  · rw [hc _ (not_lt.mp hk), abs_zero]
    exact Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem cellQV_eq_integral [Fintype κ] {m N : ℕ} {ξ η : ℕ → κ → Ω → ℝ} (hξ : ∀ k, N ≤ k → ∀ i ω, ξ k i ω = 0)
    (t : ℝ≥0) (ω : Ω) :
    cellQV (dyadicGrid m) N ξ η t ω =
      ∫ s in (0 : ℝ)..t, ∑ i, stepProc m ξ i s.toNNReal ω * stepProc m η i s.toNNReal ω := by
  have := integral_step_mul m N (fun k ↦ ∑ i, ξ k i ω * η k i ω) (fun k hk ↦ by simp [hξ k hk])
    (h := fun _ ↦ 1) t intervalIntegrable_const
  simp only [mul_one, integral_one] at this
  simp only [stepProc]
  rw [this, cellQV]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul]

theorem measurable_stepProc_uncurry {m : ℕ} {ξ : ℕ → κ → Ω → ℝ} (hξ : ∀ k i, Measurable (ξ k i)) (i : κ) :
    Measurable fun p : ℝ × Ω ↦ stepProc m ξ i p.1.toNNReal p.2 := by
  have hG : Measurable fun q : ℕ × Ω ↦ ξ q.1 i q.2 := measurable_from_prod_countable_right fun k ↦ hξ k i
  exact hG.comp (((measurable_cellIdx m).comp measurable_fst.real_toNNReal).prodMk measurable_snd)

/-- The `L²` isometry for simple integrands. -/
theorem eLpNorm_cellInt_sq [Fintype κ] [DecidableEq κ] (hW : IsBrownianFamily P ℱ W) {m N : ℕ}
    {ξ : ℕ → κ → Ω → ℝ} (hξ : IsSimple ℱ m N ξ) (t : ℝ≥0) :
    eLpNorm (cellInt (dyadicGrid m) N ξ W t) 2 P ^ 2 = en P (Set.Icc 0 t) (stepProc m ξ) := by
  have := bm_prob hW
  have hM := martingale_cellInt_mul hW (dyadicGrid_mono m) N hξ.1 hξ.1
  have h0 : ∫ ω, (cellInt (dyadicGrid m) N ξ W t ω * cellInt (dyadicGrid m) N ξ W t ω -
      cellQV (dyadicGrid m) N ξ ξ t ω) ∂P = 0 := by
    rw [← setIntegral_univ, ← hM.setIntegral_eq (zero_le : (0 : ℝ≥0) ≤ t) MeasurableSet.univ, setIntegral_univ]
    simp [cellInt, cellQV]
  have hI := memLp_cellInt hW N hξ.1 t
  have hsq : Integrable (fun ω ↦ cellInt (dyadicGrid m) N ξ W t ω * cellInt (dyadicGrid m) N ξ W t ω) P := by
    simpa [sq] using hI.integrable_sq
  have hQ : Integrable (cellQV (dyadicGrid m) N ξ ξ t) P := by
    have := hsq.sub (hM.integrable t)
    refine this.congr (Eventually.of_forall fun ω ↦ ?_)
    simp
  have hE : ∫ ω, cellInt (dyadicGrid m) N ξ W t ω ^ 2 ∂P = ∫ ω, cellQV (dyadicGrid m) N ξ ξ t ω ∂P := by
    rw [integral_sub hsq hQ, sub_eq_zero] at h0
    simpa [sq] using h0
  have hmeas : ∀ i, Measurable fun p : ℝ × Ω ↦ stepProc m ξ i p.1.toNNReal p.2 :=
    measurable_stepProc_uncurry (fun k i ↦ (hξ.1.1 k i).mono (ℱ.le _) le_rfl)
  have hF : Measurable fun p : ℝ × Ω ↦ ENNReal.ofReal (∑ i, stepProc m ξ i p.1.toNNReal p.2 ^ 2) :=
    (Finset.measurable_sum _ fun i _ ↦ (hmeas i).pow_const 2).ennreal_ofReal
  have hpath : ∀ ω, ∫⁻ s in Set.Icc 0 (t : ℝ), ENNReal.ofReal (∑ i, stepProc m ξ i s.toNNReal ω ^ 2) =
      ENNReal.ofReal (cellQV (dyadicGrid m) N ξ ξ t ω) := by
    intro ω
    have hc : ∀ k, N ≤ k → (∑ i, ξ k i ω * ξ k i ω) = 0 := fun k hk ↦ by simp [hξ.2 k hk]
    have hint := integrableOn_step m N _ hc t
    rw [← ofReal_integral_eq_lintegral_ofReal (hint.congr_fun (fun s _ ↦ by simp [stepProc, sq]) measurableSet_Icc)
      (Eventually.of_forall fun s ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      cellQV_eq_integral hξ.2, intervalIntegral.integral_of_le (NNReal.coe_nonneg t), integral_Icc_eq_integral_Ioc]
    simp only [sq]
  rw [sq_eLpNorm_two_eq_integral hI, hE, en, tpm, lintegral_prod_symm' _ hF]
  simp only [hpath]
  rw [ofReal_integral_eq_lintegral_ofReal hQ (Eventually.of_forall fun ω ↦ ?_)]
  rw [cellQV_eq_integral hξ.2]
  exact intervalIntegral.integral_nonneg (NNReal.coe_nonneg t) fun s _ ↦ Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _

end QD.ItoIntegralExists
