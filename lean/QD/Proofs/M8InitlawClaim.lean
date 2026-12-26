module

public import QD.Statements.M8.M8InitlawClaim
public import QD.Statements.Background.FollmerDrift
public import QD.Lib.CoordLaw
public import QD.Lib.M6Path
public import QD.Lib.InitialMeasurable

/-!
# `M8InitlawClaim`: the initial input has the same law in every Brownian family

At one time `s₀` the input `H^Λ_{s₀}` is a continuous function of the finitely many coordinates `(W_ι(s₀))_ι`, whose joint law is
that of independent centred Gaussians of variance `s₀` in every Brownian family (§13, (13.5)). The initial estimate
is a Borel event of the input (`QD.Lib.InitialMeasurable.measurableSet_initialEstimate`), so its probability carries over.

The input `FollmerDrift` is not used.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace QD.M8InitlawClaim

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The law of `H^Λ_t` is the image of the coordinate law by the input map. -/
lemma measure_hermitianBM_mem {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W) (S : Matrix Λ Λ ℝ) (t : ℝ≥0)
    {B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)} (hB : MeasurableSet B) :
    P {ω | hermitianBM S W t ω ∈ B} =
      QD.Lib.CoordLaw.coordLaw Λ M t ((QD.Lib.M6Path.input S) ⁻¹' B) := by
  obtain ⟨hm, hlaw⟩ := QD.Lib.CoordLaw.map_coords (Λ := Λ) hW t
  have hin : Measurable fun v : CubeDirection Λ M → ℝ => QD.Lib.M6Path.input S v := by
    refine Measurable.of_eval_matrix _ fun a b => ?_
    exact ((QD.Lib.M6Path.continuous_input S).matrix_elem a b).measurable
  rw [← hlaw, Measure.map_apply hm (hin hB)]
  rfl

/-- **`M8InitlawClaim`**. -/
theorem proof : QD.FollmerDrift.Stmt → QD.M8InitlawClaim.Stmt := by
  intro _ n Λ _ c M Ω Ω' mΩ mΩ' P P' ℱ ℱ' W What hW hWhat s₀ S
  have h : ∀ B : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ), MeasurableSet B →
      P' {ω | hermitianBM S What s₀ ω ∈ B} = P {ω | hermitianBM S W s₀ ω ∈ B} := fun B hB =>
    (measure_hermitianBM_mem hWhat S s₀ hB).trans (measure_hermitianBM_mem hW S s₀ hB).symm
  refine ⟨h, fun 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs _ h9 => ?_⟩
  have hm : MeasurableSet {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ |
      M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs H} :=
    QD.Lib.InitialMeasurable.measurableSet_initialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs
  exact h9.trans_eq (h _ hm).symm

end QD.M8InitlawClaim
