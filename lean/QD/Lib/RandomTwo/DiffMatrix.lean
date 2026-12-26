module

public import QD.Lib.RandomLocalCore
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The diffusion matrix, extended outside `I'`

§4.1: `D_M = (2v_*/ρ_M) a_M` is built on `I'` by `QD.Lib.RandomLocalCore`. The statement
only reads `D` on `I`; to integrate against spectral measures and to form the kernel `λ ↦ N(0, 2D(λ))` we extend it from `I'`
by constants (`D(max a' (min s b'))`). The extension is continuous, measurable and positive semidefinite everywhere, and equals
`D` on `I'`, so every property on `I'` (bounds, `IsDiffusionMatrix`) is kept.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace QD.Lib.RandomTwo

/-- A Hölder continuous matrix function is continuous. -/
theorem continuousOn_of_isHolderMatOn {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {S : Set ℝ} (hD : IsHolderMatOn D S) :
    ContinuousOn D S := by
  obtain ⟨C, α, hα, -, hC⟩ := hD
  have hclm : ContinuousOn (fun s => Matrix.toEuclideanCLM (𝕜 := ℝ) (D s)) S := by
    rw [Metric.continuousOn_iff]
    intro s hs ε hε
    have hlim : Tendsto (fun d : ℝ => |C| * d ^ α) (𝓝[≥] 0) (𝓝 (|C| * 0 ^ α)) :=
      ((Real.continuousAt_rpow_const 0 α (Or.inr hα.le)).tendsto.mono_left nhdsWithin_le_nhds).const_mul _
    rw [Real.zero_rpow hα.ne', mul_zero] at hlim
    obtain ⟨δ, hδ, hδε⟩ := Metric.mem_nhdsWithin_iff.1 (hlim (Iio_mem_nhds hε))
    refine ⟨δ, hδ, fun t ht hts => ?_⟩
    rw [dist_eq_norm, ← map_sub]
    have h1 := hC t ht s hs
    have h2 : |C| * |t - s| ^ α < ε := hδε ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_abs]; rwa [Real.dist_eq] at hts, abs_nonneg _⟩
    have h3 : C * |t - s| ^ α ≤ |C| * |t - s| ^ α :=
      mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg (abs_nonneg _) _)
    exact lt_of_le_of_lt (h1.trans h3) h2
  have hent : ∀ i j : Fin 3, ContinuousOn (fun s => D s i j) S := fun i j => by
    have e : (fun s => D s i j) =
        fun s => (WithLp.ofLp (Matrix.toEuclideanCLM (𝕜 := ℝ) (D s) (WithLp.toLp 2 (Pi.single j 1)))) i := by
      funext s
      rw [Matrix.toEuclideanCLM_toLp, Matrix.mulVec_single]
      simp
    rw [e]
    exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp_continuousOn (hclm.clm_apply continuousOn_const)
  exact continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => hent i j

/-- The extension of `D` from `[a', b']` by constants. -/
def clampD (a' b' : ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (s : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  D (max a' (min s b'))

theorem clamp_mem {a' b' : ℝ} (h : a' ≤ b') (s : ℝ) : max a' (min s b') ∈ Set.Icc a' b' :=
  ⟨le_max_left _ _, max_le h (min_le_right _ _)⟩

theorem clampD_eq {a' b' : ℝ} (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) {s : ℝ} (hs : s ∈ Set.Icc a' b') :
    clampD a' b' D s = D s := by
  rw [clampD, min_eq_left hs.2, max_eq_right hs.1]

theorem continuous_clampD {a' b' : ℝ} (h : a' ≤ b') {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hD : ContinuousOn D (Set.Icc a' b')) : Continuous (clampD a' b' D) :=
  hD.comp_continuous (continuous_const.max (continuous_id.min continuous_const)) (clamp_mem h)

/-- A symmetric real matrix above `lo ≥ 0` in the Loewner order is positive semidefinite. -/
theorem posSemidef_of_loewner {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsSymm) {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hL : IsLoewnerBetween lo hi A) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  · rw [star_trivial]
    exact (mul_nonneg hlo (QD.Lib.RandomLocalCore.dotProduct_self_nonneg' x)).trans (hL x).1

theorem posSemidef_clampD {a' b' : ℝ} (h : a' ≤ b') {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {lo hi : ℝ} (hlo : 0 ≤ lo)
    (hsym : ∀ E ∈ Set.Icc a' b', (D E).IsSymm) (hL : ∀ E ∈ Set.Icc a' b', IsLoewnerBetween lo hi (D E)) (s : ℝ) :
    (clampD a' b' D s).PosSemidef :=
  posSemidef_of_loewner (hsym _ (clamp_mem h s)) hlo (hL _ (clamp_mem h s))

end QD.Lib.RandomTwo
