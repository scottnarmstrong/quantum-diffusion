module

public import QD.Statements.M16.M16Partition
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Lemma 22.5 (Approximation by a partition): the proof

* `bump`, `sqSum`, `cell`: "Translate a nonnegative smooth function supported in the ball of radius one and positive on
  `[-1/2,1/2]^3` by all integer vectors, divide by the square root of the sum of the squares".
* `sum_cell_sq_le_one`, `sum_cell_sq_eq_one`: the retained family sums to at most one, and to one on the ball of radius `2R`.
* `abs_integral_sub_le`: the estimate of one test by the tail and the individual errors.
* `proof`: the rescaling and the count of the retained functions.
-/

public section

open MeasureTheory Function Metric
open scoped ContDiff Topology

namespace QD.M16Partition

/-! ### The smooth partition on the unit scale -/

/-- The integer vector `k` as a point of `ℝ³`. -/
noncomputable def intPoint (k : Fin 3 → ℤ) : R3 :=
  WithLp.toLp 2 fun i => (k i : ℝ)

/-- The smooth function supported in the unit ball and equal to one on the ball of radius `9/10`. -/
noncomputable def bump : ContDiffBump (0 : R3) :=
  ⟨9 / 10, 1, by norm_num, by norm_num⟩

/-- The sum of the squares of the integer translates of `bump`. -/
noncomputable def sqSum (x : R3) : ℝ :=
  ∑ᶠ k : Fin 3 → ℤ, bump (x - intPoint k) ^ 2

/-- The normalized function, whose integer translates have squares summing to one. -/
noncomputable def cell (x : R3) : ℝ :=
  bump x / Real.sqrt (sqSum x)

lemma intPoint_add (k l : Fin 3 → ℤ) : intPoint (k + l) = intPoint k + intPoint l := by
  ext i
  simp [intPoint]

lemma norm_lt_one_of_bump_ne_zero {y : R3} (h : bump y ≠ 0) : ‖y‖ < 1 := by
  have h' : y ∈ support bump := h
  rw [bump.support_eq] at h'
  simpa [bump] using h'

/-- Only finitely many translates are nonzero near a given point. -/
lemma exists_finset_translates (x₀ : R3) :
    ∃ F : Finset (Fin 3 → ℤ), ∀ x ∈ ball x₀ 1,
      support (fun k => bump (x - intPoint k) ^ 2) ⊆ ↑F := by
  refine ⟨Fintype.piFinset fun i => Finset.Icc (⌊x₀ i⌋ - 2) (⌊x₀ i⌋ + 3), fun x hx k hk => ?_⟩
  have h1 : ‖x - intPoint k‖ < 1 := norm_lt_one_of_bump_ne_zero (ne_zero_pow two_ne_zero hk)
  have h2 : ‖x - x₀‖ < 1 := by rwa [mem_ball, dist_eq_norm] at hx
  rw [Finset.mem_coe, Fintype.mem_piFinset]
  intro i
  have a1 : |x i - (k i : ℝ)| < 1 := by
    simpa [intPoint] using (PiLp.norm_apply_le (x - intPoint k) i).trans_lt h1
  have a2 : |x i - x₀ i| < 1 := by
    simpa using (PiLp.norm_apply_le (x - x₀) i).trans_lt h2
  rw [abs_lt] at a1 a2
  have b1 := Int.floor_le (x₀ i)
  have b2 := Int.lt_floor_add_one (x₀ i)
  rw [Finset.mem_Icc]
  constructor
  · have : ((⌊x₀ i⌋ - 3 : ℤ) : ℝ) < (k i : ℝ) := by
      push_cast
      linarith
    have := Int.cast_lt.mp this
    omega
  · have : (k i : ℝ) < ((⌊x₀ i⌋ + 4 : ℤ) : ℝ) := by
      push_cast
      linarith
    have := Int.cast_lt.mp this
    omega

lemma finite_support_translates (x : R3) : (support fun k => bump (x - intPoint k) ^ 2).Finite := by
  obtain ⟨F, hF⟩ := exists_finset_translates x
  exact F.finite_toSet.subset (hF x (mem_ball_self one_pos))

/-- Every point is within `9/10` of an integer point. -/
lemma one_le_sqSum (x : R3) : 1 ≤ sqSum x := by
  set k : Fin 3 → ℤ := fun i => round (x i) with hk
  have hnorm : ‖x - intPoint k‖ ≤ 9 / 10 := by
    have hi : ∀ i, ‖(x - intPoint k) i‖ ^ 2 ≤ 1 / 4 := by
      intro i
      have h := abs_sub_round (x i)
      have e : (x - intPoint k) i = x i - round (x i) := by simp [intPoint, hk]
      rw [e, Real.norm_eq_abs]
      nlinarith [abs_nonneg (x i - round (x i))]
    have hsq : ‖x - intPoint k‖ ^ 2 ≤ 3 / 4 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      linarith [hi 0, hi 1, hi 2]
    nlinarith [norm_nonneg (x - intPoint k)]
  have h1 : bump (x - intPoint k) = 1 :=
    bump.one_of_mem_closedBall (by simpa [bump] using hnorm)
  calc (1 : ℝ) = bump (x - intPoint k) ^ 2 := by rw [h1, one_pow]
    _ ≤ sqSum x := single_le_finsum k (finite_support_translates x) fun _ => sq_nonneg _

lemma sqSum_pos (x : R3) : 0 < sqSum x :=
  one_pos.trans_le (one_le_sqSum x)

lemma sqSum_sub_intPoint (x : R3) (l : Fin 3 → ℤ) : sqSum (x - intPoint l) = sqSum x := by
  unfold sqSum
  rw [← finsum_comp_equiv (Equiv.addRight l) (f := fun k => bump (x - intPoint k) ^ 2)]
  refine finsum_congr fun k => ?_
  rw [Equiv.coe_addRight, intPoint_add, sub_sub, add_comm (intPoint l)]

lemma contDiff_sqSum : ContDiff ℝ ∞ sqSum := by
  refine contDiff_iff_contDiffAt.mpr fun x₀ => ?_
  obtain ⟨F, hF⟩ := exists_finset_translates x₀
  have h : ContDiff ℝ ∞ fun x => ∑ k ∈ F, bump (x - intPoint k) ^ 2 :=
    ContDiff.sum fun k _ => (bump.contDiff.comp (contDiff_id.sub contDiff_const)).pow 2
  refine h.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds x₀ one_pos] with x hx
  exact finsum_eq_sum_of_support_subset _ (hF x hx)

lemma contDiff_cell : ContDiff ℝ ∞ cell :=
  bump.contDiff.div (contDiff_sqSum.sqrt fun x => (sqSum_pos x).ne')
    fun x => (Real.sqrt_pos.mpr (sqSum_pos x)).ne'

lemma hasCompactSupport_cell : HasCompactSupport cell := by
  have e : cell = fun x => bump x * (Real.sqrt (sqSum x))⁻¹ := funext fun x => div_eq_mul_inv _ _
  rw [e]
  exact bump.hasCompactSupport.mul_right

lemma norm_lt_one_of_cell_ne_zero {y : R3} (h : cell y ≠ 0) : ‖y‖ < 1 :=
  norm_lt_one_of_bump_ne_zero fun h0 => h (by rw [cell, h0, zero_div])

lemma abs_cell_le_one (x : R3) : |cell x| ≤ 1 := by
  have hs : 0 < Real.sqrt (sqSum x) := Real.sqrt_pos.mpr (sqSum_pos x)
  rw [cell, abs_div, abs_of_pos hs, abs_of_nonneg bump.nonneg, div_le_one hs]
  refine Real.le_sqrt_of_sq_le ?_
  have h := single_le_finsum (0 : Fin 3 → ℤ) (finite_support_translates x) fun _ => sq_nonneg _
  have e : intPoint 0 = 0 := by
    ext i
    simp [intPoint]
  rwa [e, sub_zero] at h

lemma sum_cell_sq (K : Finset (Fin 3 → ℤ)) (y : R3) :
    ∑ k ∈ K, cell (y - intPoint k) ^ 2 = (∑ k ∈ K, bump (y - intPoint k) ^ 2) / sqSum y := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [cell, div_pow, sqSum_sub_intPoint, Real.sq_sqrt (sqSum_pos y).le]

lemma sum_cell_sq_le_one (K : Finset (Fin 3 → ℤ)) (y : R3) : ∑ k ∈ K, cell (y - intPoint k) ^ 2 ≤ 1 := by
  rw [sum_cell_sq, div_le_one (sqSum_pos y)]
  have hfin := finite_support_translates y
  have h : sqSum y = ∑ k ∈ K ∪ hfin.toFinset, bump (y - intPoint k) ^ 2 :=
    finsum_eq_sum_of_support_subset _ (by
      rw [Finset.coe_union, hfin.coe_toFinset]
      exact Set.subset_union_right)
  rw [h]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun _ _ _ => sq_nonneg _

lemma sum_cell_sq_eq_one (K : Finset (Fin 3 → ℤ)) (y : R3) (hK : ∀ k, ‖y - intPoint k‖ < 1 → k ∈ K) :
    ∑ k ∈ K, cell (y - intPoint k) ^ 2 = 1 := by
  have h : sqSum y = ∑ k ∈ K, bump (y - intPoint k) ^ 2 :=
    finsum_eq_sum_of_support_subset _ fun k hk =>
      hK k (norm_lt_one_of_bump_ne_zero (ne_zero_pow two_ne_zero hk))
  rw [sum_cell_sq, ← h, div_self (sqSum_pos y).ne']

/-! ### The estimate of one test -/

/-- A bounded Lipschitz test is estimated by the tail of `μ'` and the errors on a finite family of nonnegative weights with
small supports, summing to at most one and to one on the ball of radius `ρ`. -/
lemma abs_integral_sub_le {ι : Type*} (K : Finset ι) (w : ι → R3 → ℝ) (c : ι → R3) {δ ρ m : ℝ}
    (hw : ∀ k, Continuous (w k)) (hw0 : ∀ k x, 0 ≤ w k x) (hle : ∀ x, ∑ k ∈ K, w k x ≤ 1)
    (hone : ∀ x : R3, ‖x‖ ≤ ρ → ∑ k ∈ K, w k x = 1) (hsupp : ∀ k x, w k x ≠ 0 → ‖x - c k‖ ≤ δ) (hδ : 0 ≤ δ)
    (μ μ' : Measure R3) [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    (hm : ∀ k ∈ K, |∫ x, w k x ∂μ - ∫ x, w k x ∂μ'| ≤ m)
    (f : R3 → ℝ) (hf1 : ∀ x, |f x| ≤ 1) (hfL : LipschitzWith 1 f) :
    |∫ x, f x ∂μ - ∫ x, f x ∂μ'| ≤ 2 * δ + 2 * (μ' {x | ρ < ‖x‖}).toReal + 2 * K.card * m := by
  set g : R3 → ℝ := fun x => ∑ k ∈ K, w k x with hg
  have hgc : Continuous g := continuous_finsetSum _ fun k _ => hw k
  have hg0 : ∀ x, 0 ≤ g x := fun x => Finset.sum_nonneg fun k _ => hw0 k x
  have hwle : ∀ k ∈ K, ∀ x, w k x ≤ 1 := fun k hk x =>
    (Finset.single_le_sum (fun j _ => hw0 j x) hk).trans (hle x)
  have hfc : Continuous f := hfL.continuous
  have bdd : ∀ (ν : Measure R3) [IsProbabilityMeasure ν] (h : R3 → ℝ), Continuous h → ∀ C : ℝ, (∀ x, |h x| ≤ C) →
      Integrable h ν := fun ν _ h hc C hC => Integrable.of_bound hc.aestronglyMeasurable C (.of_forall hC)
  have iw : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], ∀ k ∈ K, Integrable (w k) ν := fun ν _ k hk =>
    bdd ν _ (hw k) 1 fun x => (abs_of_nonneg (hw0 k x)).trans_le (hwle k hk x)
  have ifw : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], ∀ k ∈ K, Integrable (fun x => f x * w k x) ν :=
    fun ν _ k hk => bdd ν _ (hfc.mul (hw k)) 1 fun x => by
      rw [abs_mul, abs_of_nonneg (hw0 k x)]
      exact (mul_le_of_le_one_left (hw0 k x) (hf1 x)).trans (hwle k hk x)
  have ig : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], Integrable g ν := fun ν _ =>
    integrable_finsetSum _ fun k hk => iw ν k hk
  have if0 : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], Integrable f ν := fun ν _ => bdd ν _ hfc 1 hf1
  have ifg : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], Integrable (fun x => f x * g x) ν := fun ν _ => by
    have e : (fun x => f x * g x) = fun x => ∑ k ∈ K, f x * w k x := funext fun x => Finset.mul_sum _ _ _
    rw [e]
    exact integrable_finsetSum _ fun k hk => ifw ν k hk
  have hsum : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], ∫ x, g x ∂ν = ∑ k ∈ K, ∫ x, w k x ∂ν :=
    fun ν _ => integral_finsetSum _ fun k hk => iw ν k hk
  have hsplit : ∀ (ν : Measure R3) [IsProbabilityMeasure ν],
      ∫ x, f x ∂ν = (∫ x, (f x - f x * g x) ∂ν) + ∑ k ∈ K, ∫ x, f x * w k x ∂ν := by
    intro ν _
    have e : ∫ x, f x * g x ∂ν = ∑ k ∈ K, ∫ x, f x * w k x ∂ν := by
      rw [← integral_finsetSum _ fun k hk => ifw ν k hk]
      exact integral_congr_ae (.of_forall fun x => Finset.mul_sum _ _ _)
    rw [← e, integral_sub (if0 ν) (ifg ν)]
    ring
  -- the part outside the retained family
  have hout : ∀ (ν : Measure R3) [IsProbabilityMeasure ν],
      |∫ x, (f x - f x * g x) ∂ν| ≤ 1 - ∫ x, g x ∂ν := by
    intro ν _
    have e : 1 - ∫ x, g x ∂ν = ∫ x, (1 - g x) ∂ν := by
      rw [integral_sub (integrable_const 1) (ig ν)]
      simp
    rw [e, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((integrable_const 1).sub (ig ν)) (.of_forall fun x => ?_)
    have h1 : 0 ≤ 1 - g x := sub_nonneg.mpr (hle x)
    rw [Real.norm_eq_abs, ← mul_one_sub, abs_mul, abs_of_nonneg h1]
    exact mul_le_of_le_one_left h1 (hf1 x)
  have htail : 1 - ∫ x, g x ∂μ' ≤ (μ' {x | ρ < ‖x‖}).toReal := by
    have hS : MeasurableSet {x : R3 | ρ < ‖x‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
    have e : 1 - ∫ x, g x ∂μ' = ∫ x, (1 - g x) ∂μ' := by
      rw [integral_sub (integrable_const 1) (ig μ')]
      simp
    rw [e, ← measureReal_def, ← integral_indicator_one hS]
    refine integral_mono ((integrable_const 1).sub (ig μ')) ((integrable_const 1).indicator hS) fun x => ?_
    by_cases hx : ρ < ‖x‖
    · rw [Set.indicator_of_mem (show x ∈ {x : R3 | ρ < ‖x‖} from hx)]
      exact sub_le_self _ (hg0 x)
    · rw [Set.indicator_of_notMem (show x ∉ {x : R3 | ρ < ‖x‖} from hx), hg]
      exact (sub_eq_zero.mpr (hone x (not_lt.mp hx)).symm).le
  have hmass : 1 - ∫ x, g x ∂μ ≤ (1 - ∫ x, g x ∂μ') + K.card * m := by
    have h : ∑ k ∈ K, (∫ x, w k x ∂μ' - ∫ x, w k x ∂μ) ≤ ∑ _k ∈ K, m :=
      Finset.sum_le_sum fun k hk => (le_abs_self _).trans (by rw [abs_sub_comm]; exact hm k hk)
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hsum μ, ← hsum μ'] at h
    linarith
  -- one retained function
  have hloc : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], ∀ k ∈ K,
      |(∫ x, f x * w k x ∂ν) - f (c k) * ∫ x, w k x ∂ν| ≤ δ * ∫ x, w k x ∂ν := by
    intro ν _ k hk
    rw [← integral_const_mul, ← integral_sub (ifw ν k hk) ((iw ν k hk).const_mul _), ← integral_const_mul,
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le ((iw ν k hk).const_mul _) (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (hw0 k x)]
    by_cases h0 : w k x = 0
    · simp [h0]
    refine mul_le_mul_of_nonneg_right ?_ (hw0 k x)
    have h := hfL.dist_le_mul x (c k)
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at h
    exact h.trans (hsupp k x h0)
  have hcell : ∀ k ∈ K, |(∫ x, f x * w k x ∂μ) - ∫ x, f x * w k x ∂μ'|
      ≤ m + δ * (∫ x, w k x ∂μ) + δ * ∫ x, w k x ∂μ' := by
    intro k hk
    have h1 := abs_le.mp (hloc μ k hk)
    have h2 := abs_le.mp (hloc μ' k hk)
    have h3 : |f (c k) * (∫ x, w k x ∂μ) - f (c k) * ∫ x, w k x ∂μ'| ≤ m := by
      rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hf1 _)).trans (hm k hk)
    have h4 := abs_le.mp h3
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h4.1, h4.2]
  have hin : |(∑ k ∈ K, ∫ x, f x * w k x ∂μ) - ∑ k ∈ K, ∫ x, f x * w k x ∂μ'| ≤ K.card * m + 2 * δ := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hcell).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
      ← Finset.mul_sum, ← hsum μ, ← hsum μ']
    have hg1 : ∀ (ν : Measure R3) [IsProbabilityMeasure ν], ∫ x, g x ∂ν ≤ 1 := fun ν _ =>
      (integral_mono (ig ν) (integrable_const 1) hle).trans_eq (by simp)
    linarith [mul_le_of_le_one_right hδ (hg1 μ), mul_le_of_le_one_right hδ (hg1 μ')]
  have a := abs_le.mp (hout μ)
  have b := abs_le.mp (hout μ')
  have d := abs_le.mp hin
  rw [hsplit μ, hsplit μ', abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, d.1, d.2]

/-! ### The lemma -/

/-- **Lemma 22.5**: approximation by a partition. -/
theorem proof : Stmt := by
  refine ⟨250, cell, contDiff_cell, hasCompactSupport_cell, abs_cell_le_one, fun R hR => ?_⟩
  have hR0 : (0 : ℝ) < R := by linarith
  set N : ℤ := ⌊2 * R ^ 2 + 1⌋ with hN
  set K : Finset (Fin 3 → ℤ) :=
    (Fintype.piFinset fun _ : Fin 3 => Finset.Icc (-N) N).filter fun k => ‖intPoint k‖ ≤ 2 * R ^ 2 + 1 with hK
  have memK : ∀ k : Fin 3 → ℤ, ‖intPoint k‖ ≤ 2 * R ^ 2 + 1 → k ∈ K := by
    intro k hk
    rw [hK, Finset.mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, hk⟩
    have h : |(k i : ℝ)| ≤ 2 * R ^ 2 + 1 := by
      simpa [intPoint] using (PiLp.norm_apply_le (intPoint k) i).trans hk
    rw [abs_le] at h
    rw [Finset.mem_Icc, neg_le, hN, Int.le_floor, Int.le_floor, Int.cast_neg]
    exact ⟨by linarith [h.1], h.2⟩
  have hcard : (K.card : ℝ) ≤ 125 * R ^ 6 := by
    have hN0 : 0 ≤ N := Int.floor_nonneg.mpr (by positivity)
    have h1 : K.card ≤ (2 * N + 1).toNat ^ 3 := by
      refine (Finset.card_filter_le _ _).trans_eq ?_
      rw [Fintype.card_piFinset_const, Int.card_Icc]
      congr 2
      ring
    have h2 : (((2 * N + 1).toNat : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by
      have h : (((2 * N + 1).toNat : ℕ) : ℤ) = 2 * N + 1 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h
    have h3 : (N : ℝ) ≤ 2 * R ^ 2 + 1 := Int.floor_le _
    have h4 : 2 * (N : ℝ) + 1 ≤ 5 * R ^ 2 := by nlinarith
    have h5 : (0 : ℝ) ≤ 2 * (N : ℝ) + 1 := by
      have : (0 : ℝ) ≤ N := by exact_mod_cast hN0
      linarith
    calc (K.card : ℝ) ≤ (((2 * N + 1).toNat : ℕ) : ℝ) ^ 3 := by exact_mod_cast h1
      _ = (2 * (N : ℝ) + 1) ^ 3 := by rw [h2]
      _ ≤ (5 * R ^ 2) ^ 3 := pow_le_pow_left₀ h5 h4 3
      _ = 125 * R ^ 6 := by ring
  set u : (Fin 3 → ℤ) → R3 := fun k => R⁻¹ • intPoint k with hu
  have shift : ∀ (k : Fin 3 → ℤ) (x : R3), R • (x - u k) = R • x - intPoint k := fun k x => by
    rw [hu, smul_sub, smul_inv_smul₀ hR0.ne']
  have small : ∀ (k : Fin 3 → ℤ) (x : R3), cell (R • (x - u k)) ≠ 0 → ‖x - u k‖ ≤ R⁻¹ := fun k x h => by
    have h1 := (norm_lt_one_of_cell_ne_zero h).le
    rw [norm_smul, Real.norm_of_nonneg hR0.le] at h1
    rwa [← one_div, le_div_iff₀' hR0]
  refine ⟨K.image u, ?_, ?_, ?_⟩
  · have h : ((K.image u).card : ℝ) ≤ K.card := by exact_mod_cast Finset.card_image_le
    nlinarith [pow_nonneg hR0.le 6]
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hv
    refine closure_minimal (fun x hx => ?_) isClosed_closedBall
    rw [mem_closedBall_zero_iff]
    have h1 := small k x hx
    have h2 : ‖u k‖ ≤ 2 * R + R⁻¹ := by
      have h := (Finset.mem_filter.mp hk).2
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hR0.le, inv_mul_le_iff₀ hR0]
      exact h.trans_eq (by field_simp)
    have h3 : R⁻¹ ≤ 2⁻¹ := inv_anti₀ two_pos hR
    linarith [norm_le_norm_sub_add x (u k)]
  · intro μ μ' _ _ m hm
    have hmem : ∀ k ∈ K, u k ∈ K.image u := fun k hk => Finset.mem_image_of_mem u hk
    have h0K : (0 : Fin 3 → ℤ) ∈ K := by
      refine memK 0 ?_
      have e : intPoint 0 = 0 := by
        ext i
        simp [intPoint]
      rw [e, norm_zero]
      positivity
    have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm _ (hmem 0 h0K))
    have : Nonempty {f : R3 → ℝ // (∀ x, |f x| ≤ 1) ∧ LipschitzWith 1 f} :=
      ⟨⟨fun _ => 0, fun _ => by simp, LipschitzWith.const' 0⟩⟩
    refine ciSup_le fun f => ?_
    have key := abs_integral_sub_le K (fun k x => cell (R • (x - u k)) ^ 2) u (δ := R⁻¹) (ρ := 2 * R) (m := m)
      (fun k => (contDiff_cell.continuous.comp ((continuous_id.sub continuous_const).const_smul R)).pow 2)
      (fun k x => sq_nonneg _)
      (fun x => by
        simp only [shift]
        exact sum_cell_sq_le_one K (R • x))
      (fun x hx => by
        simp only [shift]
        refine sum_cell_sq_eq_one K (R • x) fun k hk => memK k ?_
        have h1 : ‖R • x‖ ≤ 2 * R ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hR0.le]
          exact (mul_le_mul_of_nonneg_left hx hR0.le).trans_eq (by ring)
        linarith [norm_le_norm_add_norm_sub (R • x) (intPoint k)])
      (fun k x h => small k x (ne_zero_pow two_ne_zero h))
      (inv_nonneg.mpr hR0.le) μ μ' (fun k hk => hm _ (hmem k hk)) f.1 f.2.1 f.2.2
    have h1 : (K.card : ℝ) * m ≤ 125 * R ^ 6 * m := mul_le_mul_of_nonneg_right hcard hm0
    have h2 : 0 ≤ R⁻¹ := inv_nonneg.mpr hR0.le
    linarith

end QD.M16Partition
