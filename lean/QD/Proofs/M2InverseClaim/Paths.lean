module

public import QD.Lib.Ito

/-!
# The pathwise product rule for `(1 - s) g_s`

The finite-variation part of a semimartingale path `g` is integrated by parts, and the martingale part is read from the
identity of `QD.Lib.Ito.exists_itoIntegral_one_sub`.
-/

public section

open MeasureTheory
open scoped NNReal

namespace QD.M2InverseClaim

open QD.Lib.Ito

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pathwise product rule for `(1 - s) g_s` where `g = g_{s₀} + (N - N_{s₀}) + ∫ D`. -/
lemma one_sub_smul_path {g N D : ℝ≥0 → V} {C : ℝ≥0 → V} {s₀ t : ℝ≥0} (hst : s₀ ≤ t) (hN : Continuous N)
    (hD : IntervalIntegrable (fun s : ℝ => D s.toNNReal) volume s₀ t)
    (hg : ∀ u : ℝ≥0, s₀ ≤ u → u ≤ t → g u = g s₀ + (N u - N s₀) + timeIntegral D s₀ u)
    (hC : ∀ u : ℝ≥0, (1 - (u : ℝ)) • N u = N 0 + C u - timeIntegral N 0 u) :
    IntervalIntegrable (fun s : ℝ => g s.toNNReal) volume s₀ t ∧
      (1 - (t : ℝ)) • g t - (1 - (s₀ : ℝ)) • g s₀ =
        (C t - C s₀) - timeIntegral (fun s => g s - (1 - (s : ℝ)) • D s) s₀ t := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have hst' : (s₀ : ℝ) ≤ t := hst
  have hNc : Continuous fun s : ℝ => N s.toNNReal := hN.comp continuous_real_toNNReal
  set c := g s₀ - N s₀ with hc
  set G : ℝ → V := fun u => ∫ r in (s₀ : ℝ)..u, D r.toNNReal with hG
  have hGint : IntervalIntegrable G volume s₀ t :=
    (intervalIntegral.continuousOn_primitive_interval' hD Set.left_mem_uIcc).intervalIntegrable
  have hcst : IntervalIntegrable (fun _ : ℝ => c) volume s₀ t := intervalIntegrable_const
  have hcN : IntervalIntegrable (fun u : ℝ => c + N u.toNNReal) volume s₀ t := hcst.add (hNc.intervalIntegrable _ _)
  have hsum : IntervalIntegrable (fun u : ℝ => c + N u.toNNReal + G u) volume s₀ t := hcN.add hGint
  have heq : Set.EqOn (fun u : ℝ => c + N u.toNNReal + G u) (fun u : ℝ => g u.toNNReal) (Set.uIcc (s₀ : ℝ) t) := by
    intro u hu
    rw [Set.uIcc_of_le hst'] at hu
    have hu0 : 0 ≤ u := s₀.coe_nonneg.trans hu.1
    have h1 : s₀ ≤ u.toNNReal := by
      rw [← NNReal.coe_le_coe, Real.coe_toNNReal u hu0]
      exact hu.1
    have h2 : u.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hu.2
    have h := hg _ h1 h2
    rw [timeIntegral, Real.coe_toNNReal u hu0] at h
    change c + N u.toNNReal + G u = g u.toNNReal
    rw [h, hc, hG]
    abel
  have hgint : IntervalIntegrable (fun s : ℝ => g s.toNNReal) volume s₀ t :=
    hsum.congr (heq.mono Set.uIoc_subset_uIcc)
  refine ⟨hgint, ?_⟩
  have hDs : IntervalIntegrable (fun s : ℝ => (1 - s) • D s.toNNReal) volume s₀ t :=
    hD.continuousOn_smul (by fun_prop : Continuous fun u : ℝ => 1 - u).continuousOn
  have hI : timeIntegral (fun s => g s - (1 - (s : ℝ)) • D s) s₀ t =
      (((t : ℝ) - s₀) • c + (∫ u in (s₀ : ℝ)..t, N u.toNNReal) + ∫ u in (s₀ : ℝ)..t, G u) -
        ∫ u in (s₀ : ℝ)..t, (1 - u) • D u.toNNReal := by
    have h1 : timeIntegral (fun s => g s - (1 - (s : ℝ)) • D s) s₀ t =
        ∫ u in (s₀ : ℝ)..t, (g u.toNNReal - (1 - u) • D u.toNNReal) := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hst'] at hu
      simp only [Real.coe_toNNReal u (s₀.coe_nonneg.trans hu.1)]
    rw [h1, intervalIntegral.integral_sub hgint hDs, ← intervalIntegral.integral_congr heq,
      intervalIntegral.integral_add hcN hGint, intervalIntegral.integral_add hcst (hNc.intervalIntegrable _ _),
      intervalIntegral.integral_const]
  have hNsub : timeIntegral N 0 t - timeIntegral N 0 s₀ = ∫ u in (s₀ : ℝ)..t, N u.toNNReal :=
    intervalIntegral.integral_interval_sub_left (hNc.intervalIntegrable _ _) (hNc.intervalIntegrable _ _)
  have hibp : (1 - (t : ℝ)) • G t = (∫ u in (s₀ : ℝ)..t, (1 - u) • D u.toNNReal) - ∫ u in (s₀ : ℝ)..t, G u :=
    one_sub_smul_integral hD
  have hgt : g t = c + N t + G t := by
    rw [hg t hst le_rfl, hc, hG, timeIntegral]
    abel
  have hgs : g s₀ = c + N s₀ := by rw [hc]; abel
  rw [hI, ← hNsub, hgt, hgs]
  simp only [smul_add]
  rw [hC t, hC s₀, hibp]
  module

end QD.M2InverseClaim
