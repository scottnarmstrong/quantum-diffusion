module

public import QD.Defs.M10.Coupling
public import QD.Lib.ExtendCube

/-!
# Library: the extension by zero is finitely supported

Proposition 15.1, §19.1 ("We extend vectors by zero"): `QD.extendCubeVec w` lies in `finSupp M`, the domain
of `QD.hamOp`.
-/

public section

namespace QD.Lib.ExtendCubeMem

open QD.Lib.ExtendCube

variable {M : ℕ} {Λ : Finset Site}

lemma extendCubeVec_mem (w : Λ × Fin M → ℂ) : extendCubeVec w ∈ finSupp M := by
  change (Function.support (extendCubeVec w : Site × Fin M → ℂ)).Finite
  refine (Λ ×ˢ (Finset.univ : Finset (Fin M))).finite_toSet.subset fun a ha => ?_
  by_contra h
  refine ha ?_
  rw [extendCubeVec_apply, dite_eq_right]
  exact fun k => h (Finset.mem_product.2 ⟨k, Finset.mem_univ _⟩)

end QD.Lib.ExtendCubeMem
