module

public import QD.Lib.Lattice
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Library: the law of the coordinates of a cube at time `t`

The coordinates `W_ι(t)` of the directions of a cube are independent centred Gaussians of variance `t`
(§14.7, proof of Lemma 14.10).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace QD.Lib.CoordLaw

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The law of the coordinates at time `t`. -/
noncomputable def coordLaw (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (t : ℝ≥0) : Measure (CubeDirection Λ M → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 t

instance instIsProbabilityMeasureCoordLaw (t : ℝ≥0) : IsProbabilityMeasure (coordLaw Λ M t) := by
  unfold coordLaw; infer_instance

lemma map_coords {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (t : ℝ≥0) :
    Measurable (fun ω (ι : CubeDirection Λ M) => W ι.toLattice t ω) ∧
      P.map (fun ω (ι : CubeDirection Λ M) => W ι.toLattice t ω) = coordLaw Λ M t := by
  obtain ⟨hP, hB, hi, hm, -⟩ := hW
  have hmeas : ∀ ι : CubeDirection Λ M, Measurable (W ι.toLattice t) := fun ι => (hm _ t).mono (ℱ.le t) le_rfl
  refine ⟨Measurable.of_eval hmeas, ?_⟩
  have h1 : iIndepFun (fun (ι : CubeDirection Λ M) ω => W ι.toLattice t ω) P :=
    (hi.precomp QD.Lib.toLattice_injective).comp (fun _ (f : ℝ≥0 → ℝ) => f t) fun _ => measurable_pi_apply t
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun ι => (hmeas ι).aemeasurable).1 h1, coordLaw]
  congr 1
  funext ι
  exact ((hB ι.toLattice).toIsPreBrownianReal.hasLaw_eval t).map_eq

end QD.Lib.CoordLaw
