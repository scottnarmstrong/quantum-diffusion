module

public import QD.Defs.M1.Shifted
public import QD.Defs.M5.Linear

/-!
# Two small facts shared by Lemma 14.5

* `shiftedResolvent_one` from `QD.Proofs.M9Imaginary.Uses`: at time one the shifted resolvent is the resolvent.
* `mem_orbitalsOf` from `QD.Proofs.Count.Paths` and `QD.Proofs.M5Directions.Inv`: the orbitals of a set of sites.
-/

@[expose] public section

namespace QD.Lib.M9CellsTools

lemma shiftedResolvent_one {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ} (H : Matrix (σ × Fin M) (σ × Fin M) ℂ)
    (S : Matrix σ σ ℝ) (z : ℂ) (g : σ → ℂ) : shiftedResolvent H S 1 z g = matResolvent H z := by
  simp [shiftedResolvent, shiftedArg, matResolvent]

lemma mem_orbitalsOf {σ : Type*} {M : ℕ} {Ω : Finset σ} {p : σ × Fin M} : p ∈ orbitalsOf M Ω ↔ p.1 ∈ Ω := by
  simp [orbitalsOf]

end QD.Lib.M9CellsTools
