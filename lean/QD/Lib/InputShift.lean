module

public import QD.Defs.M11.Inputs

/-!
# Library: the translations of the inputs of §16 are measurable and form an action

`τ_z = QD.inputShift z` is measurable, `τ_0` is the identity and `τ_x (τ_y ω) = τ_{x+y} ω` (§16.1, "A stationary field
evaluated at `x` is a function of the inputs translated by `x`"). `measurable_inputShift` is the lemma of the proof of
`ExistStatEnergy` (`QD.Proofs.ExistStatEnergy`), here for every proof that reads stationary fields (the old copy stays).
-/

@[expose] public section

open MeasureTheory

namespace QD.Lib.InputShift

variable {M : ℕ}

lemma measurable_inputShift (z : Site) : Measurable (inputShift z : Input M → Input M) := by
  refine Measurable.prodMk ?_ (Measurable.of_eval fun ι => ?_)
  · exact (show Measurable (translate z) from Measurable.of_eval fun x => measurable_pi_apply (x + z)).comp measurable_fst
  · exact (measurable_pi_apply (LatticeDirection.shift z ι)).comp measurable_snd

/-- Translating a lattice direction by `y` and then by `x` is translating it by `x + y`. -/
lemma latticeDirection_shift_add (x y : Site) (ι : LatticeDirection M) :
    LatticeDirection.shift x (LatticeDirection.shift y ι) = LatticeDirection.shift (x + y) ι := by
  rcases ι with ⟨z, a⟩ | ⟨⟨⟨z, a, b⟩, h⟩, r⟩ | ⟨⟨z, j⟩, a, b, r⟩ <;>
    simp only [LatticeDirection.shift, add_comm x y, add_assoc]

/-- `τ_x (τ_y ω) = τ_{x+y} ω`. -/
lemma inputShift_inputShift (x y : Site) (ω : Input M) : inputShift x (inputShift y ω) = inputShift (x + y) ω := by
  refine Prod.ext ?_ (funext fun ι => ?_)
  · funext z j
    simp only [inputShift, translate, add_assoc]
  · simp only [inputShift, latticeDirection_shift_add, add_comm x y]

/-- `τ_0` is the identity. -/
lemma inputShift_zero (ω : Input M) : inputShift 0 ω = ω := by
  refine Prod.ext ?_ (funext fun ι => ?_)
  · funext z j
    simp only [inputShift, translate, add_zero]
  · rcases ι with ⟨z, a⟩ | ⟨⟨⟨z, a, b⟩, h⟩, r⟩ | ⟨⟨z, j⟩, a, b, r⟩ <;> simp [inputShift, LatticeDirection.shift]

end QD.Lib.InputShift
