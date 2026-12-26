module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.MeasureTheory.Function.SimpleFuncDense
public import Mathlib.Analysis.Complex.Basic

/-!
# A monotone class theorem for bounded Borel functions

On a space where indicators of closed sets are pointwise limits of bounded continuous functions with values in `[0, 1]`
(`HasOuterApproxClosed`, e.g. every metric space), a property of complex functions that holds for bounded continuous
functions and is stable under sums, scalar multiples and bounded pointwise limits of sequences holds for every bounded
Borel function: closed sets, then open sets (complements), then Borel sets (`MeasurableSet.induction_on_open`: complements
and countable disjoint unions as limits of finite sums), then simple functions, then uniform limits (`SimpleFunc.approxOn`).
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace UnboundedSpectral.BorelCalculusExists

variable {X : Type*} [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X]
  {P : (X → ℂ) → Prop}

section Induction

variable (hcont : ∀ g : X → ℂ, Continuous g → (∃ C, ∀ x, ‖g x‖ ≤ C) → P g)
  (hadd : ∀ f g, P f → P g → P (f + g))
  (hsmul : ∀ (c : ℂ) f, P f → P (c • f))
  (hlim : ∀ (f : ℕ → X → ℂ) (g : X → ℂ) (C : ℝ), (∀ n, P (f n)) → (∀ n x, ‖f n x‖ ≤ C) →
    (∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) → P g)

omit [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] in
lemma norm_indicator_one_le (s : Set X) (x : X) : ‖s.indicator (1 : X → ℂ) x‖ ≤ 1 := by
  by_cases hx : x ∈ s
  · rw [Set.indicator_of_mem hx]; simp
  · rw [Set.indicator_of_notMem hx]; simp

omit [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] in
include hcont in
lemma monotoneClass_const (c : ℂ) : P (fun _ => c) :=
  hcont _ continuous_const ⟨‖c‖, fun _ => le_rfl⟩

omit [MeasurableSpace X] [BorelSpace X] in
include hcont hlim in
lemma monotoneClass_indicator_closed {F : Set X} (hF : IsClosed F) : P (F.indicator 1) := by
  refine hlim (fun n x => ((hF.apprSeq n x : ℝ) : ℂ)) _ 1 (fun n => hcont _ (by fun_prop) ⟨1, fun x => ?_⟩)
    (fun n x => ?_) (fun x => ?_)
  · simpa using HasOuterApproxClosed.apprSeq_apply_le_one hF n x
  · simpa using HasOuterApproxClosed.apprSeq_apply_le_one hF n x
  · have h := tendsto_pi_nhds.mp (HasOuterApproxClosed.tendsto_apprSeq hF) x
    have h2 := ((Complex.continuous_ofReal.comp NNReal.continuous_coe).tendsto _).comp h
    have e : (((F.indicator (fun _ => (1 : NNReal)) x : NNReal) : ℝ) : ℂ) = F.indicator 1 x := by
      by_cases hx : x ∈ F
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
    rw [← e]
    exact h2

omit [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] in
include hcont hadd hsmul in
lemma monotoneClass_indicator_compl {s : Set X} (hs : P (s.indicator 1)) : P (sᶜ.indicator 1) := by
  have h : sᶜ.indicator (1 : X → ℂ) = (fun _ => (1 : ℂ)) + (-1 : ℂ) • s.indicator 1 := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [h]
  exact hadd _ _ (monotoneClass_const hcont 1) (hsmul _ _ hs)

omit [HasOuterApproxClosed X] [MeasurableSpace X] [BorelSpace X] in
include hcont hadd hlim in
lemma monotoneClass_indicator_iUnion (f : ℕ → Set X) (hd : Pairwise (Function.onFun Disjoint f))
    (hf : ∀ i, P ((f i).indicator 1)) : P ((⋃ i, f i).indicator 1) := by
  have key : ∀ n a, ∑ i ∈ Finset.range n, (f i).indicator (1 : X → ℂ) a =
      (⋃ i ∈ Finset.range n, f i).indicator 1 a := by
    intro n a
    by_cases ha : ∃ i ∈ Finset.range n, a ∈ f i
    · obtain ⟨i, hi, hai⟩ := ha
      rw [Finset.sum_eq_single i (fun j _ hji => Set.indicator_of_notMem
          (fun haj => Set.disjoint_left.mp (hd hji) haj hai) _) (fun h => absurd hi h),
        Set.indicator_of_mem hai, Set.indicator_of_mem (Set.mem_iUnion₂.mpr ⟨i, hi, hai⟩)]
    · push Not at ha
      rw [Finset.sum_eq_zero (fun j hj => Set.indicator_of_notMem (ha j hj) _), Set.indicator_of_notMem]
      intro h
      obtain ⟨j, hj, haj⟩ := Set.mem_iUnion₂.mp h
      exact ha j hj haj
  have hS : ∀ n, P (fun a => ∑ i ∈ Finset.range n, (f i).indicator (1 : X → ℂ) a) := by
    intro n
    induction n with
    | zero => simpa using monotoneClass_const hcont 0
    | succ n ih =>
      have : (fun a => ∑ i ∈ Finset.range (n + 1), (f i).indicator (1 : X → ℂ) a) =
          (fun a => ∑ i ∈ Finset.range n, (f i).indicator (1 : X → ℂ) a) + (f n).indicator 1 := by
        ext a
        simp [Finset.sum_range_succ]
      rw [this]
      exact hadd _ _ ih (hf n)
  have hsum : ∀ n, P ((⋃ i ∈ Finset.range n, f i).indicator 1) := by
    intro n
    have e : (⋃ i ∈ Finset.range n, f i).indicator (1 : X → ℂ) =
        fun a => ∑ i ∈ Finset.range n, (f i).indicator (1 : X → ℂ) a := funext fun a => (key n a).symm
    rw [e]
    exact hS n
  refine hlim _ _ 1 hsum (fun n x => norm_indicator_one_le _ x) (fun x => ?_)
  by_cases hx : x ∈ ⋃ i, f i
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    refine tendsto_atTop_of_eventually_const (i₀ := i + 1) fun n hn => ?_
    have hxn : x ∈ ⋃ j ∈ Finset.range n, f j := Set.mem_iUnion₂.mpr ⟨i, Finset.mem_range.mpr (by omega), hi⟩
    rw [Set.indicator_of_mem hxn, Set.indicator_of_mem hx]
  · refine tendsto_atTop_of_eventually_const (i₀ := 0) fun n _ => ?_
    have hxn : x ∉ ⋃ j ∈ Finset.range n, f j := by
      intro h
      obtain ⟨j, -, hj⟩ := Set.mem_iUnion₂.mp h
      exact hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
    rw [Set.indicator_of_notMem hxn, Set.indicator_of_notMem hx]

include hcont hadd hsmul hlim in
lemma monotoneClass_indicator {s : Set X} (hs : MeasurableSet s) : P (s.indicator 1) := by
  induction s, hs using MeasurableSet.induction_on_open with
  | isOpen U hU =>
    have h := monotoneClass_indicator_compl hcont hadd hsmul
      (monotoneClass_indicator_closed hcont hlim hU.isClosed_compl)
    rwa [compl_compl] at h
  | compl t _ ht => exact monotoneClass_indicator_compl hcont hadd hsmul ht
  | iUnion f hd _ hf => exact monotoneClass_indicator_iUnion hcont hadd hlim f hd hf

include hcont hadd hsmul hlim in
lemma monotoneClass_simpleFunc (g : SimpleFunc X ℂ) : P g := by
  classical
  induction g using SimpleFunc.induction with
  | @const c t hs =>
    have h : ⇑(SimpleFunc.piecewise t hs (SimpleFunc.const X c) (SimpleFunc.const X 0)) =
        c • t.indicator 1 := by
      ext x
      simp only [SimpleFunc.coe_piecewise, SimpleFunc.coe_const, Pi.smul_apply, smul_eq_mul]
      by_cases hx : x ∈ t
      · rw [Set.piecewise_eq_of_mem _ _ _ hx, Set.indicator_of_mem hx]; simp
      · rw [Set.piecewise_eq_of_notMem _ _ _ hx, Set.indicator_of_notMem hx]; simp
    rw [h]
    exact hsmul _ _ (monotoneClass_indicator hcont hadd hsmul hlim hs)
  | add _ hf hg =>
    rw [SimpleFunc.coe_add]
    exact hadd _ _ hf hg

include hcont hadd hsmul hlim in
/-- **The monotone class theorem for bounded Borel functions.** -/
theorem monotoneClass_boundedBorel (f : X → ℂ) (hf : Measurable f) (hb : ∃ C, ∀ x, ‖f x‖ ≤ C) : P f := by
  obtain ⟨C, hC⟩ := hb
  set s : Set ℂ := Metric.closedBall 0 (max C 0)
  have h0 : (0 : ℂ) ∈ s := Metric.mem_closedBall_self (le_max_right _ _)
  refine hlim (fun n => SimpleFunc.approxOn f hf s 0 h0 n) f (max C 0)
    (fun n => monotoneClass_simpleFunc hcont hadd hsmul hlim _) (fun n x => ?_) (fun x => ?_)
  · have h := SimpleFunc.approxOn_mem hf h0 n x
    rw [Metric.mem_closedBall, dist_zero_right] at h
    exact h
  · refine SimpleFunc.tendsto_approxOn hf h0 (subset_closure ?_)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (hC x).trans (le_max_left _ _)

end Induction

end UnboundedSpectral.BorelCalculusExists
