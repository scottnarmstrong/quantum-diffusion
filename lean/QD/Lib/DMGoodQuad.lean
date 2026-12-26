module

public import QD.Lib.DMGood
public import QD.Defs.M13.Solution

/-!
# Library: the quadratic form of a good diffusion matrix

For `𝒟` with `QD.Lib.DMGood.GoodDM 𝒟`: `0 ≤ q·𝒟q ≤ 3|q|²` in the `quadForm` of §15. Used by Proposition 22.3
(proof of Proposition 22.2) and Proposition 21.1 (`QD.Blocks.quadForm_le`, `QD.Blocks.quadForm_nonneg`).
-/

@[expose] public section

namespace QD.Lib.DMGoodQuad

open QD.Lib.DMGood

/-- `ξ ⬝ᵥ ξ = ‖ξ‖²` on `ℝ³`. -/
lemma dotProduct_self_eq_norm_sq (ξ : R3) : dotProduct (WithLp.ofLp ξ) (WithLp.ofLp ξ) = ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  simp [dotProduct, Real.norm_eq_abs, sq]

lemma quadForm_le {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) (ξ : R3) : quadForm D ξ ≤ 3 * ‖ξ‖ ^ 2 := by
  rw [quadForm, ← dotProduct_self_eq_norm_sq]
  exact (hD.2 _).2

lemma quadForm_nonneg {D : Matrix (Fin 3) (Fin 3) ℝ} (hD : GoodDM D) (ξ : R3) : 0 ≤ quadForm D ξ :=
  (hD.2 _).1

end QD.Lib.DMGoodQuad
