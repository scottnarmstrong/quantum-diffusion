module

public import QD.Defs.M12.Coefficients
public import QD.Defs.M12.Packets

/-!
# Examples for the definitions of §17 (`QD/Defs/M12`)

Each definition is exhibited on a small object. `QD.IsDiffusionMatrixJ` and `QD.IsCoeffLimit` are exhibited under the zero
law, where every `a_J` and every `ρ_J` vanish (weak: the coefficients are not tested on a probability law). `QD.packetAverage` and
`QD.packetObservation` are exhibited with the zero profile (weak).
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped Matrix

namespace QD

example (a : Matrix (Fin 3) (Fin 3) ℝ) : diffusionMatrixOf 1 2 a = a := by
  simp [diffusionMatrixOf]

/-- Weak (zero law): `𝒟_{M,J} = 0`, from `a_J = 0` and `ρ_J = 0`. -/
example (sol : UpperSolMap 1) (E J : ℝ) : IsDiffusionMatrixJ 0 sol E J 0 :=
  ⟨0, ⟨Matrix.isSymm_zero, fun ξ => by simp [coeffQuadJ, stEnergy, stInner]⟩, by simp [diffusionMatrixOf]⟩

example (M : ℕ) (B E : ℝ) : IsCoeffLimit 0 M B E 0 0 := by
  intro sol _
  refine ⟨fun j => ⟨0, Matrix.isSymm_zero, fun ξ => by simp [coeffQuadJ, stEnergy, stInner, inputLaw]⟩, fun A hA => ?_⟩
  have h0 : ∀ j, A j = 0 := fun j => by
    obtain ⟨hs, hq⟩ := hA j
    have hq' : ∀ ξ, dotProduct ξ (A j *ᵥ ξ) = 0 := fun ξ => by
      rw [hq ξ]
      simp [coeffQuadJ, stEnergy, stInner, inputLaw]
    ext i k
    have h1 := hq' (Pi.single i 1)
    have h2 := hq' (Pi.single k 1)
    have h3 := hq' (Pi.single i 1 + Pi.single k 1)
    have hsym : A j k i = A j i k := by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hs i) k
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply] at h1 h2 h3
    simp [add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq'] at h1 h2 h3
    simp only [Matrix.zero_apply]
    linarith
  refine ⟨?_, ?_⟩
  · rw [show A = fun _ => 0 from funext h0]
    exact tendsto_const_nhds
  · simp only [massJ, inputLaw, Measure.zero_prod, integral_zero_measure]
    exact tendsto_const_nhds

example : InCoeffRange 1 1 ((1 / 2 : ℝ) • 1) := by
  refine ⟨by norm_num, by norm_num, ?_, fun ξ => ⟨?_, ?_⟩⟩
  · simp [Matrix.IsSymm]
  · simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    nlinarith [dotProduct_self_star_nonneg ξ, show 0 ≤ dotProduct ξ ξ from by
      simpa using dotProduct_self_star_nonneg ξ]
  · simp [Matrix.smul_mulVec]

example : IsM12Pair 1 1 0 0 Complex.I (-Complex.I) :=
  ⟨0, 0, 1, by simp, by simp, by norm_num, by norm_num, by norm_num⟩

example : responseSymbol 1 1 0 0 = 1 := by simp [responseSymbol]

example : packetFrequency 0 = 0 := rfl

example (ξ : EuclideanSpace ℝ (Fin 3)) : wavePacket (fun _ => 1) ξ 1 0 = 1 := by simp [wavePacket]

example (vstar R ρ : ℝ) (a : Matrix (Fin 3) (Fin 3) ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    packetAverage vstar 0 R ρ a ξ = 0 := by
  simp [packetAverage, fourierR3]

example (f₂ f₁ : EuclideanSpace ℝ (Fin 3) → ℂ) : testPairing (Λ := {0}) 1 f₂ 1 f₁ = f₂ 0 * f₁ 0 := by
  simp [testPairing, sampleScaled, Site.toE]
  rfl

example (r R : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) (X : Matrix ({0} : Finset Site) ({0} : Finset Site) ℂ) :
    packetObservation r 0 ξ R X = 0 := by
  simp [packetObservation, testPairing, wavePacket, sampleScaled]

end QD
