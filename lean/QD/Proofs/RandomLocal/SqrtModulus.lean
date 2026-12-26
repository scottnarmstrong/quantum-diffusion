module

public import QD.Defs.Observables.Laws
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Theorem 3: a uniform modulus for `λ ↦ √(c D(λ))`

Source: ("Since `D_M` is continuous and positive definite on `I'`, the last term tends to zero
as `δ → 0`, uniformly in `E ∈ I`"). For `c ≥ 0`, `√(c S) = √c √S`; the matrix square root is continuous on positive
semidefinite matrices, so `λ ↦ √D(λ)` is uniformly continuous on a compact interval.
-/

@[expose] public section

open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

theorem sqrt_smul_matrix {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    CFC.sqrt (c • S) = Real.sqrt c • CFC.sqrt S := by
  have hS' : 0 ≤ S := Matrix.nonneg_iff_posSemidef.2 hS
  refine CFC.sqrt_unique ?_ (smul_nonneg (Real.sqrt_nonneg c) (CFC.sqrt_nonneg S))
  rw [smul_mul_smul_comm, CFC.sqrt_mul_sqrt_self S hS', ← sq, Real.sq_sqrt hc]

theorem norm_sqrt_smul_sub {A B : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) {c : ℝ}
    (hc : 0 ≤ c) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c • A)) - Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c • B))‖ =
      Real.sqrt c * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt A) - Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B)‖ := by
  rw [sqrt_smul_matrix hA hc, sqrt_smul_matrix hB hc, ← map_sub, ← smul_sub, map_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg c), map_sub]

theorem continuous_toEuclideanCLM :
    Continuous fun A : Matrix (Fin 3) (Fin 3) ℝ => Matrix.toEuclideanCLM (𝕜 := ℝ) A :=
  (LipschitzWith.of_dist_le_mul fun A B => by
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, Matrix.l2_opNorm_toEuclideanCLM, NNReal.coe_one, one_mul]).continuous

/-- **Uniform modulus of the square root** on a compact interval, for every factor `c ∈ [0, 2]`. -/
theorem exists_sqrt_modulus {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hD : Continuous D) (hpsd : ∀ s, (D s).PosSemidef)
    (a' b' : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η > 0, ∀ E ∈ Set.Icc a' b', ∀ s ∈ Set.Icc a' b', |s - E| ≤ η → ∀ c : ℝ, 0 ≤ c → c ≤ 2 →
      2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c • D s)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c • D E))‖ ≤ ε := by
  have hcont : Continuous fun s => Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (D s)) :=
    continuous_toEuclideanCLM.comp
      (CFC.continuousOn_sqrt.comp_continuous hD fun s => Matrix.nonneg_iff_posSemidef.2 (hpsd s))
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (s := Set.Icc a' b') hcont.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at huc
  obtain ⟨η, hη, hη'⟩ := huc (ε / 4) (by positivity)
  refine ⟨η, hη, fun E hE s hs hsE c hc0 hc2 => ?_⟩
  have h1 := hη' s hs E hE (by rw [Real.dist_eq]; exact hsE)
  rw [dist_eq_norm] at h1
  rw [norm_sqrt_smul_sub (hpsd s) (hpsd E) hc0]
  have h2 : Real.sqrt c ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h3 := norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (D s)) -
    Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (D E)))
  nlinarith [Real.sqrt_nonneg c]

end QD.RandomLocal
