module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform grids and pathwise Riemann sums

Helpers for `QD.ItoFormula.proof` (`ItoFormula`).

`QD.ItoFormula.grid s₀ t n k` is the uniform grid of `[s₀, t]` with `n + 1` steps (constant `t` after the last one). This file
proves the deterministic facts used along a sample path: the mesh goes to `0`, a continuous path has uniformly small increments
(`QD.ItoFormula.exists_modulus`), Riemann sums `∑ₖ ∫_{tₖ}^{tₖ₊₁} F(tₖ, s) ds` converge to `∫ F(s, s) ds`
(`QD.ItoFormula.tendsto_riemann`), and the absolute increments of a primitive sum to at most the integral of the norm
(`QD.ItoFormula.sum_norm_integral_le`).
-/

@[expose] public section

open MeasureTheory Filter Topology Set Finset intervalIntegral
open scoped NNReal

namespace QD.ItoFormula

/-- The uniform grid of `[s₀, t]` with `n + 1` steps. -/
noncomputable def grid (s₀ t : ℝ≥0) (n k : ℕ) : ℝ≥0 :=
  s₀ + ((min k (n + 1) : ℕ) : ℝ≥0) / ((n : ℝ≥0) + 1) * (t - s₀)

variable {s₀ t : ℝ≥0}

lemma grid_coe (hst : s₀ ≤ t) (n k : ℕ) :
    (grid s₀ t n k : ℝ) = s₀ + ((min k (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) * ((t : ℝ) - s₀) := by
  simp [grid, NNReal.coe_sub hst]

lemma grid_zero (n : ℕ) : grid s₀ t n 0 = s₀ := by simp [grid]

lemma grid_last (hst : s₀ ≤ t) (n : ℕ) : grid s₀ t n (n + 1) = t := by
  apply NNReal.coe_injective
  rw [grid_coe hst, min_self]
  have : ((n + 1 : ℕ) : ℝ) / ((n : ℝ) + 1) = 1 := by push_cast; exact div_self (by positivity)
  rw [this, one_mul, add_sub_cancel]

lemma grid_mono (n : ℕ) : Monotone (grid s₀ t n) := by
  intro k l hkl
  unfold grid
  gcongr

lemma grid_ge (n k : ℕ) : s₀ ≤ grid s₀ t n k := le_self_add

lemma grid_le (hst : s₀ ≤ t) (n k : ℕ) : grid s₀ t n k ≤ t := by
  rw [← NNReal.coe_le_coe, grid_coe hst]
  have hts : (0 : ℝ) ≤ (t : ℝ) - s₀ := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have h1 : ((min k (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : min k (n + 1) ≤ n + 1 := min_le_right _ _
    exact_mod_cast this
  calc (s₀ : ℝ) + ((min k (n + 1) : ℕ) : ℝ) / ((n : ℝ) + 1) * ((t : ℝ) - s₀) ≤ s₀ + 1 * ((t : ℝ) - s₀) := by
        gcongr
    _ = t := by ring

lemma grid_succ_sub (hst : s₀ ≤ t) (n k : ℕ) :
    (grid s₀ t n (k + 1) : ℝ) - grid s₀ t n k ≤ ((t : ℝ) - s₀) / ((n : ℝ) + 1) := by
  rw [grid_coe hst, grid_coe hst]
  have hts : (0 : ℝ) ≤ (t : ℝ) - s₀ := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
  have hmin : ((min (k + 1) (n + 1) : ℕ) : ℝ) ≤ ((min k (n + 1) : ℕ) : ℝ) + 1 := by
    have : min (k + 1) (n + 1) ≤ min k (n + 1) + 1 := by omega
    exact_mod_cast this
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  rw [add_sub_add_left_eq_sub, ← sub_mul, ← sub_div]
  calc ((((min (k + 1) (n + 1) : ℕ) : ℝ) - ((min k (n + 1) : ℕ) : ℝ)) / ((n : ℝ) + 1)) * ((t : ℝ) - s₀)
      ≤ (1 / ((n : ℝ) + 1)) * ((t : ℝ) - s₀) := by
        gcongr
        linarith
    _ = ((t : ℝ) - s₀) / ((n : ℝ) + 1) := by ring

lemma grid_mem (hst : s₀ ≤ t) (n k : ℕ) : grid s₀ t n k ∈ Icc s₀ t := ⟨grid_ge n k, grid_le hst n k⟩

lemma eventually_mesh_le (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop, ((t : ℝ) - s₀) / ((n : ℝ) + 1) ≤ δ := by
  have h : Tendsto (fun n : ℕ => ((t : ℝ) - s₀) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (((t : ℝ) - s₀) * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul _
  rw [mul_zero] at h
  filter_upwards [(tendsto_order.1 h).2 δ hδ] with n hn
  rw [mul_one_div] at hn
  exact hn.le

/-- A path continuous on `[s₀, t]` has a uniform modulus there. -/
lemma exists_modulus {α : Type*} [PseudoMetricSpace α] {f : ℝ≥0 → α} (hf : ContinuousOn f (Icc s₀ t)) {ε : ℝ}
    (hε : 0 < ε) : ∃ δ > 0, ∀ r ∈ Icc s₀ t, ∀ s ∈ Icc s₀ t, |(r : ℝ) - s| ≤ δ → dist (f r) (f s) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) ε hε
  exact ⟨δ, hδ, fun r hr s hs hrs => h r hr s hs (by rw [NNReal.dist_eq]; exact hrs)⟩

/-- Increments of a continuous path along the grid become uniformly small. -/
lemma eventually_dist_grid_le {α : Type*} [PseudoMetricSpace α] (hst : s₀ ≤ t) {f : ℝ≥0 → α}
    (hf : ContinuousOn f (Icc s₀ t)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k, dist (f (grid s₀ t n (k + 1))) (f (grid s₀ t n k)) ≤ ε := by
  obtain ⟨δ, hδ, h⟩ := exists_modulus hf hε
  filter_upwards [eventually_mesh_le δ hδ] with n hn k
  refine h _ (grid_mem hst n _) _ (grid_mem hst n _) ?_
  rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (grid_mono n (Nat.le_succ k))))]
  exact (grid_succ_sub hst n k).trans hn

lemma intervalIntegrable_grid {E : Type*} [NormedAddCommGroup E] {g : ℝ → E} (hst : s₀ ≤ t)
    (hg : IntervalIntegrable g volume s₀ t) (n k : ℕ) :
    IntervalIntegrable g volume (grid s₀ t n k) (grid s₀ t n (k + 1)) := by
  refine hg.mono_set ?_
  rw [uIcc_of_le (NNReal.coe_le_coe.2 hst)]
  exact uIcc_subset_Icc ⟨NNReal.coe_le_coe.2 (grid_ge n k), NNReal.coe_le_coe.2 (grid_le hst n k)⟩
    ⟨NNReal.coe_le_coe.2 (grid_ge n _), NNReal.coe_le_coe.2 (grid_le hst n _)⟩

lemma sum_integral_grid {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} (hst : s₀ ≤ t)
    (hg : IntervalIntegrable g volume s₀ t) (n : ℕ) :
    ∑ k ∈ range (n + 1), ∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), g s = ∫ s in (s₀ : ℝ)..t, g s := by
  rw [sum_integral_adjacent_intervals fun k _ => intervalIntegrable_grid hst hg n k, grid_zero, grid_last hst]

/-- The absolute increments of a primitive along the grid sum to at most the integral of the norm. -/
lemma sum_norm_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℝ → E} (hst : s₀ ≤ t)
    (hg : IntervalIntegrable g volume s₀ t) (n : ℕ) :
    ∑ k ∈ range (n + 1), ‖∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), g s‖ ≤ ∫ s in (s₀ : ℝ)..t, ‖g s‖ := by
  rw [← sum_integral_grid hst hg.norm n]
  exact Finset.sum_le_sum fun k _ =>
    norm_integral_le_integral_norm (NNReal.coe_le_coe.2 (grid_mono n (Nat.le_succ k)))

/-- **Riemann sums.** -/
theorem tendsto_riemann (hst : s₀ ≤ t) (F : ℝ≥0 → ℝ → ℝ) (F' H : ℝ → ℝ)
    (hF : ∀ r, IntervalIntegrable (F r) volume s₀ t) (hF' : IntervalIntegrable F' volume s₀ t)
    (hH : IntervalIntegrable H volume s₀ t)
    (hmod : ∀ ε > 0, ∃ δ > 0, ∀ r ∈ Icc s₀ t, ∀ s ∈ Icc (s₀ : ℝ) t, |(r : ℝ) - s| ≤ δ → |F r s - F' s| ≤ ε * H s) :
    Tendsto (fun n : ℕ => ∑ k ∈ range (n + 1),
      ∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), F (grid s₀ t n k) s) atTop
      (𝓝 (∫ s in (s₀ : ℝ)..t, F' s)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set I := ∫ s in (s₀ : ℝ)..t, H s
  obtain ⟨δ, hδ, hmodδ⟩ := hmod (ε / (2 * (|I| + 1))) (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_mesh_le (s₀ := s₀) (t := t) δ hδ)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, ← sum_integral_grid hst hF' n, ← Finset.sum_sub_distrib]
  have hk : ∀ k ∈ range (n + 1), |(∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), F (grid s₀ t n k) s) -
      ∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), F' s| ≤
      ∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), ε / (2 * (|I| + 1)) * H s := by
    intro k _
    have hle : (grid s₀ t n k : ℝ) ≤ grid s₀ t n (k + 1) := NNReal.coe_le_coe.2 (grid_mono n (Nat.le_succ k))
    rw [← integral_sub (intervalIntegrable_grid hst (hF _) n k) (intervalIntegrable_grid hst hF' n k),
      ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le hle (ae_of_all _ fun s hs => ?_)
      ((intervalIntegrable_grid hst hH n k).const_mul _)
    rw [Real.norm_eq_abs]
    have hs0 : (s₀ : ℝ) ≤ s := (NNReal.coe_le_coe.2 (grid_ge n k)).trans hs.1.le
    have hst' : s ≤ t := hs.2.trans (NNReal.coe_le_coe.2 (grid_le hst n _))
    refine hmodδ _ (grid_mem hst n k) s ⟨hs0, hst'⟩ ?_
    rw [abs_sub_comm, abs_of_nonneg (by linarith [hs.1])]
    calc s - grid s₀ t n k ≤ (grid s₀ t n (k + 1) : ℝ) - grid s₀ t n k := by linarith [hs.2]
      _ ≤ _ := grid_succ_sub hst n k
      _ ≤ δ := hN n hn
  calc |∑ k ∈ range (n + 1), ((∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), F (grid s₀ t n k) s) -
        ∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), F' s)|
      ≤ ∑ k ∈ range (n + 1), ∫ s in (grid s₀ t n k : ℝ)..(grid s₀ t n (k + 1) : ℝ), ε / (2 * (|I| + 1)) * H s :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hk)
    _ = ε / (2 * (|I| + 1)) * I := by rw [sum_integral_grid hst (hH.const_mul _), intervalIntegral.integral_const_mul]
    _ ≤ ε / (2 * (|I| + 1)) * |I| := mul_le_mul_of_nonneg_left (le_abs_self I) (by positivity)
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [abs_nonneg I]

end QD.ItoFormula
