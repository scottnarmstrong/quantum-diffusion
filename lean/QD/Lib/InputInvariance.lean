module

public import QD.Defs.M11.Inputs
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Library: translation invariance of the law of the inputs of §16

proof of Lemma 16.4 and the proof of Lemma 17.5 ("By (C1) and the conditional law (H), the expectation of the boundary trace
is the same at every site"): for a stationary law `μ` of the conductances, `μ ⊗ N(0,1)^⊗` is invariant under `QD.inputShift`
((C1) for the conductances, and a reindexing of the independent Gaussians).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory

namespace QD.Lib.InputInvariance

variable {M : ℕ}

lemma shift_shift_neg (z : Site) (ι : LatticeDirection M) :
    LatticeDirection.shift (-z) (LatticeDirection.shift z ι) = ι := by
  rcases ι with ⟨x, a⟩ | ⟨⟨⟨x, a, b⟩, h⟩, r⟩ | ⟨⟨x, j⟩, a, b, r⟩ <;> simp [LatticeDirection.shift]

/-- **Translation invariance** of the law of the inputs: (C1) for the conductances, and a reindexing of the motions. -/
lemma map_inputShift {μ : Measure Cond} [IsProbabilityMeasure μ] (hμ : IsStationary μ) (z : Site) :
    (inputLaw μ : Measure (Input M)).map (inputShift z) = inputLaw μ := by
  have hT : Measurable (translate z) := Measurable.of_eval fun x => measurable_pi_apply (x + z)
  have hinj : Function.Injective (LatticeDirection.shift (M := M) z) :=
    Function.LeftInverse.injective (g := LatticeDirection.shift (-z)) (shift_shift_neg z)
  have hr : Measurable fun (w : LatticeDirection M → ℝ) ι => w (LatticeDirection.shift z ι) :=
    Measurable.of_eval fun ι => measurable_pi_apply _
  have e : (inputShift z : Input M → Input M) = Prod.map (translate z) fun w ι => w (LatticeDirection.shift z ι) := rfl
  rw [inputLaw, e, ← Measure.map_prod_map _ _ hT hr, hμ z, Measure.map_infinitePi_infinitePi_of_inj hinj]

end QD.Lib.InputInvariance
