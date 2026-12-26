/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/
module

/-
  Adapted from an unpublished Lean project of S. Armstrong (Apache 2.0).
-/

public import QD.Proofs.FollmerDrift.WienerGoodEvent
public import QD.Proofs.FollmerDrift.WienerSchauderKernel
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

/-!
# The Lévy–Ciesielski process: paths, measurability, integer times

For a family `ξ : Idx ι → Ω → ℝ` the process is
`B(t)_i = ∑_m [ξ_{(i,m,*)} clamp(t-m) + 1_G ∑_n ∑_k ξ_{(i,m,(n,k))} S_{n,k}(t-m)]`,
where `G = goodSet ξ` is the event of uniform convergence. The indicator `1_G` makes the path
continuous for *every* `ω` (off `G` the path is the linear part): for every `ω` the path is
continuous with `B(0) = 0`, each `B(t)` is measurable, and `B(j) = ∑_{m<j} ξ_{(·,m,*)}` at integer
times. Since `G` has probability one for i.i.d. `N(0,1)` families, the process is a modification
of the Schauder series.

**Credit.** Ported from the `elboim-sly` repository (`ElboimSly/Foundations/Brownian/LevyCiesielski.lean`, Scott Armstrong and Ahmed Bou-Rabee, commit `3191c5f`): rewritten to this project's namespace and module system, with the dimension `Fin d` generalized to an arbitrary finite index type `ι`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped NNReal Topology

namespace QD.FollmerDrift.Wiener.LevyCiesielski

variable {Ω : Type*} {ι : Type*}

/-- The level-`n` sum `F_{i,m,n}(t) = ∑_k ξ_{(i,m,(n,k))} S_{n,k}(t-m)` -/
noncomputable def levelSum (ξ : Idx ι → Ω → ℝ) (i : ι) (m n : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ∑ k : Fin (2 ^ n), ξ (i, m, some ⟨n, k⟩) ω * schauder n k (t - m)

/-- The `m`th summand of the modified Lévy–Ciesielski series in coordinate `i`.
Off `goodSet ξ`, the Schauder levels are dropped and only
`ξ (i, m, none) ω * clamp (t - m)` remains. This modification gives continuous paths
for the construction of `wienerMeasure`. Consumers use `wienerMeasure` and `IsWienerLaw`.
-/
noncomputable def lcTerm (ξ : Idx ι → Ω → ℝ) (i : ι) (m : ℕ) (t : ℝ) (ω : Ω) : ℝ :=
  ξ (i, m, none) ω * clamp (t - m) +
    (goodSet ξ).indicator (fun ω => ∑' n : ℕ, levelSum ξ i m n t ω) ω

/-- The continuous Lévy–Ciesielski construction for a family `ξ`.
On `goodSet ξ` this is the Schauder series. Off `goodSet ξ` it sums only the linear
terms `ξ (i, m, none) ω * clamp (t - m)`. The event has full measure for independent
standard Gaussian coordinates. This process constructs `wienerMeasure`, whose law
is characterized by `isWienerLaw_iff`. Consumers use `wienerMeasure` and `IsWienerLaw`. -/
noncomputable def levyCiesielski (ξ : Idx ι → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ι → ℝ :=
  fun i => ∑' m : ℕ, lcTerm ξ i m t ω

/-- The level sums vanish at times `t ≤ m`. -/
lemma levelSum_of_le (ξ : Idx ι → Ω → ℝ) (i : ι) (m n : ℕ) {t : ℝ} (ω : Ω)
    (h : t ≤ m) : levelSum ξ i m n t ω = 0 := by
  unfold levelSum
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [schauder_of_nonpos _ _ (by linarith), mul_zero]

private lemma lcTerm_of_le (ξ : Idx ι → Ω → ℝ) (i : ι) (m : ℕ) {t : ℝ} (ω : Ω) (h : t ≤ m) :
    lcTerm ξ i m t ω = 0 := by
  unfold lcTerm
  rw [clamp_of_nonpos (by linarith), mul_zero, zero_add]
  by_cases hω : ω ∈ goodSet ξ
  · rw [Set.indicator_of_mem hω]; simp [levelSum_of_le, h]
  · rw [Set.indicator_of_notMem hω]

/-- At times `t ≤ M` the Lévy–Ciesielski series is the finite sum over `m < M`. -/
lemma levyCiesielski_eq_sum (ξ : Idx ι → Ω → ℝ) {t : ℝ≥0} (M : ℕ) (ht : (t : ℝ) ≤ M) (ω : Ω)
    (i : ι) :
    levyCiesielski ξ t ω i = ∑ m ∈ Finset.range M, lcTerm ξ i m t ω := by
  unfold levyCiesielski
  refine tsum_eq_sum fun m hm => lcTerm_of_le ξ i m ω ?_
  rw [Finset.mem_range, not_lt] at hm
  exact ht.trans (by exact_mod_cast hm)

/-- The process starts at the origin, for every sample. -/
lemma levyCiesielski_zero (ξ : Idx ι → Ω → ℝ) (ω : Ω) : levyCiesielski ξ 0 ω = 0 := by
  funext i
  rw [levyCiesielski_eq_sum ξ (t := 0) 0 (by simp) ω i]
  simp

/-! ### Continuity of paths -/

/-- On the good event the level sums are summable in `n`. -/
lemma summable_levelSum {ξ : Idx ι → Ω → ℝ} {ω : Ω} (hω : ω ∈ goodSet ξ) (i : ι)
    (m : ℕ) (t : ℝ) : Summable fun n => levelSum ξ i m n t ω :=
  Summable.of_norm_bounded (summable_of_mem_goodSet hω i m) fun n => by
    rw [Real.norm_eq_abs]
    exact abs_sum_schauder_le n (t - m) (fun k => ξ (i, m, some ⟨n, k⟩) ω)
      (levelMax_nonneg ξ i m n ω) (fun k => abs_le_levelMax ξ i m n ω k)

private lemma continuous_levelSum (ξ : Idx ι → Ω → ℝ) (i : ι) (m n : ℕ) (ω : Ω) :
    Continuous fun t : ℝ => levelSum ξ i m n t ω := by
  unfold levelSum
  have := continuous_schauder
  fun_prop

private lemma continuous_lcTerm (ξ : Idx ι → Ω → ℝ) (i : ι) (m : ℕ) (ω : Ω) :
    Continuous fun t : ℝ => lcTerm ξ i m t ω := by
  unfold lcTerm
  refine Continuous.add (by have := continuous_clamp; fun_prop) ?_
  by_cases hω : ω ∈ goodSet ξ
  · simp only [Set.indicator_of_mem hω]
    refine continuous_tsum (u := fun n => schauderAmp n * levelMax ξ i m n ω)
      (continuous_levelSum ξ i m · ω) (summable_of_mem_goodSet hω i m) fun n t => ?_
    rw [Real.norm_eq_abs]
    exact abs_sum_schauder_le n (t - m) (fun k => ξ (i, m, some ⟨n, k⟩) ω)
      (levelMax_nonneg ξ i m n ω) (fun k => abs_le_levelMax ξ i m n ω k)
  · simp only [Set.indicator_of_notMem hω]
    exact continuous_const

/-- Every path of the Lévy–Ciesielski process is continuous. -/
lemma continuous_levyCiesielski (ξ : Idx ι → Ω → ℝ) (ω : Ω) :
    Continuous fun t : ℝ≥0 => levyCiesielski ξ t ω := by
  refine continuous_pi fun i => ?_
  refine continuous_iff_continuousAt.2 fun t₀ => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (t₀ : ℝ)
  have hev : ∀ᶠ t : ℝ≥0 in 𝓝 t₀, (t : ℝ) ≤ M := by
    have : IsOpen {t : ℝ≥0 | (t : ℝ) < M} := isOpen_lt NNReal.continuous_coe continuous_const
    filter_upwards [this.mem_nhds hM] with t ht using le_of_lt ht
  have hc : Continuous fun t : ℝ≥0 => ∑ m ∈ Finset.range M, lcTerm ξ i m t ω :=
    continuous_finsetSum _ fun m _ => (continuous_lcTerm ξ i m ω).comp NNReal.continuous_coe
  refine hc.continuousAt.congr ?_
  filter_upwards [hev] with t ht
  exact (levyCiesielski_eq_sum ξ M ht ω i).symm

/-! ### Measurability -/

variable [MeasurableSpace Ω]

private lemma measurable_lcTerm [Finite ι] {ξ : Idx ι → Ω → ℝ} (hξ : ∀ α, Measurable (ξ α)) (i : ι) (m : ℕ)
    (t : ℝ) : Measurable (lcTerm ξ i m t) := by
  unfold lcTerm
  refine Measurable.add ((hξ _).mul_const _) ?_
  have hG := measurableSet_goodSet hξ
  have hpart : ∀ N : ℕ, Measurable fun ω => ∑ n ∈ Finset.range N, levelSum ξ i m n t ω := by
    intro N
    refine Finset.measurable_sum _ fun n _ => ?_
    unfold levelSum
    exact Finset.measurable_sum _ fun k _ => (hξ _).mul_const _
  refine measurable_of_tendsto_metrizable (f := fun N ω =>
    (goodSet ξ).indicator (fun ω => ∑ n ∈ Finset.range N, levelSum ξ i m n t ω) ω)
    (fun N => (hpart N).indicator hG) (tendsto_pi_nhds.2 fun ω => ?_)
  by_cases hω : ω ∈ goodSet ξ
  · simp only [Set.indicator_of_mem hω]
    exact (summable_levelSum hω i m t).hasSum.tendsto_sum_nat
  · simp only [Set.indicator_of_notMem hω]
    exact tendsto_const_nhds

/-- Each `B(t)` is measurable. -/
lemma measurable_levyCiesielski [Finite ι] {ξ : Idx ι → Ω → ℝ} (hξ : ∀ α, Measurable (ξ α)) (t : ℝ≥0) :
    Measurable (levyCiesielski ξ t) := by
  refine measurable_pi_iff.2 fun i => ?_
  obtain ⟨M, hM⟩ := exists_nat_gt (t : ℝ)
  have : (fun ω => levyCiesielski ξ t ω i) = fun ω => ∑ m ∈ Finset.range M, lcTerm ξ i m t ω :=
    funext fun ω => levyCiesielski_eq_sum ξ M hM.le ω i
  rw [this]
  exact Finset.measurable_sum _ fun m _ => measurable_lcTerm hξ i m t

end QD.FollmerDrift.Wiener.LevyCiesielski
