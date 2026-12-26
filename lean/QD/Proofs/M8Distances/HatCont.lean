module

public import QD.Defs.M8.Law
public import QD.Lib.BranchRegularity.PathRight

/-!
# Lemma 13.8, the assembly: the paths of `Ĥ` are continuous only almost surely

The open question of the plan: do the hypotheses give continuous paths `s ↦ Ĥ_s = hermitianBM S Ŵ s` for every sample? No.
`M8.IsLawDrift` makes `Ŵ` a Brownian family under `P'` (`IsBrownianFamily`), whose motions are Mathlib's `IsBrownianReal`:
the finite-dimensional laws and `∀ᵐ ω ∂P', Continuous (Ŵ_ι · ω)` (the field `cont`), nothing for every sample. So the
assembly
removes a `P'`-null set: the cube has finitely many directions, so almost every sample has all of them continuous
(`ae_all_iff`), and then `Ĥ` is continuous (`QD.Lib.BranchRegularity.continuous_hermitianBM`): `ae_continuous_hat`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Almost every path of `Ĥ` is continuous** (as a function of real time `s ↦ Ĥ_{s⁺}`). -/
lemma ae_continuous_hat {Ω : Type*} {mΩ : MeasurableSpace Ω} {P' : Measure Ω} {ℱ ℱ' : MeasureTheory.Filtration ℝ≥0 mΩ}
    {S : Matrix Λ Λ ℝ} {W What : LatticeDirection M → ℝ≥0 → Ω → ℝ} {Hdot : ℝ → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {sF : ℝ≥0} (hlaw : M8.IsLawDrift P' ℱ ℱ' S W What Hdot sF) :
    ∀ᵐ ω ∂P', Continuous fun s : ℝ => hermitianBM S What s.toNNReal ω := by
  have hcont : ∀ᵐ ω ∂P', ∀ ι : CubeDirection Λ M, Continuous fun t => What ι.toLattice t ω :=
    ae_all_iff.2 fun ι => (hlaw.2.1.2.1 ι.toLattice).cont
  filter_upwards [hcont] with ω hω
  exact (QD.Lib.BranchRegularity.continuous_hermitianBM (S := S) hω).comp continuous_real_toNNReal

end QD.M8Distances
