module

public import QD.Statements.Exist.ExistResidualDrift
public import QD.Lib.Walk
public import QD.Lib.ResidualAlgebra

/-!
# Proof of `ExistResidualDrift`

The drift of the trace field is linear in `Υ⁰`, so the drift of a resolvent over a set of roots is the sum of the root drifts. The
product of the two uncorrected noise terms `-G V_ι G`, summed over `ι ∈ 𝗋`, is `X S_𝗋 X`.
-/

public section

open scoped Matrix
open QD.Lib.Direction QD.Lib.ResidualAlgebra

namespace QD.ExistResidualDrift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

theorem proof : QD.ExistResidualDrift.Stmt := by
  intro cstar hc0 _ n Λ _ c hlow hdeg M _ S s G₁ G₂
  have hc : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hlow x j)
  have hS : ∀ x y : Λ, 0 ≤ S x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  have hsymm : ∀ x y : Λ, S x y = S y x := QD.Lib.Walk.walkMatrix_symm
  have h1 : ∀ 𝒮 : Finset (Root Λ),
      M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b := by
    intro 𝒮
    simp only [M3.residualDrift, M3.pairDriftOn, resolventDriftOn_eq_sum, twoRes_sum_left, twoRes_sum_right,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [pairRootDrift, resolventNoise, twoRes_neg_neg, Finset.sum_sub_distrib,
      sum_twoRes_direction S hS hsymm]
    abel
  have h2 : M7.remainderDrift S s G₁ G₂ = M3.residualDrift S s G₁ G₂ Finset.univ := (h1 _).symm
  refine ⟨h1, h2, ?_⟩
  have h3 : ∑ b : Root Λ, rootMatrix S b = S :=
    sum_rootMatrix c S fun x y hxy => ite_eq_right hxy
  have h4 : cplx S = ∑ b : Root Λ, cplx (rootMatrix S b) := by
    conv_lhs => rw [← h3]
    ext x y
    simp [cplx, Matrix.sum_apply]
  rw [h2, M3.residualDrift, h4, Matrix.mul_sum, Matrix.sum_mul]
  abel

end QD.ExistResidualDrift
