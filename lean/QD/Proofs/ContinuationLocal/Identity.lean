module

public import QD.Lib.TraceCalculus
public import QD.Lib.DirectionContraction
public import QD.Lib.ResidualAlgebra
public import QD.Defs.M7.Continuation

/-!
# Lemma 11.3: the root generator of one resolvent

The drift `𝒲_b = G Υ_b G` of `G` at the root `b` and that of its trace field are the
derivative in the root variation `u` (shift `τS - uS_b`) plus half the sum over `ι ∈ 𝒜(b)` of the second derivatives in the
directions `V_ι`, since `∑_{ι∈𝒜} V_ι G V_ι = diag(S_b g)`.
-/

@[expose] public section

open scoped Matrix
open QD.Lib.TraceCalculus

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The root generator of the trace field and of the resolvent. -/
theorem rootGenerator (S : Matrix Λ Λ ℝ) (hS : ∀ x y, 0 ≤ S x y) (hsymm : ∀ x y, S x y = S y x) (s : ℝ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b : Root Λ) (fu : Λ → ℂ)
    (hfu : fu = -(traceSolve S s G *ᵥ siteTraces (G * orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces G) * G)))
    (f2 : CubeDirection Λ M → Λ → ℂ)
    (hf2 : ∀ ι, f2 ι = traceSolve S s G *ᵥ ((2 : ℝ) • siteTraces (G * modDirection S s G (direction S ι) * G *
      modDirection S s G (direction S ι) * G))) :
    rootTraceDrift S s G b = fu + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, f2 ι ∧
      rootDrift S s G b = -(G * (orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces G) -
          ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ fu)) * G) +
        (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, ((2 : ℝ) • (G * modDirection S s G (direction S ι) * G *
          modDirection S s G (direction S ι) * G) + ((1 - s : ℝ) : ℂ) • (G * orbDiag (cplx S *ᵥ f2 ι) * G)) := by
  set I := traceSolve S s G
  set D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces G) with hD
  set W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ι =>
    modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) with hW
  have hU0 : upsilonZero S s G b = ∑ ι ∈ M7.directionSet b, W ι - D := by
    rw [upsilonZero, Finset.sum_sub_distrib, hD,
      ← QD.Lib.DirectionContraction.sum_direction_mul_mul S hS hsymm b G]
    rfl
  have hT : siteTraces (G * upsilonZero S s G b * G) =
      -siteTraces (G * D * G) + ∑ ι ∈ M7.directionSet b, siteTraces (G * W ι * G) := by
    rw [hU0]
    change traceL _ = -traceL _ + ∑ ι ∈ M7.directionSet b, traceL _
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, map_sub, map_sum]
    abel
  have hfdr : rootTraceDrift S s G b = fu + (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, f2 ι := by
    rw [rootTraceDrift, hT, hfu]
    simp only [hf2]
    have e : ∀ ι, G * modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) * G = G * W ι * G :=
      fun ι => by simp only [hW, Matrix.mul_assoc]
    simp only [e, Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_neg, ← Finset.smul_sum, smul_smul,
      Matrix.mulVec_sum]
    norm_num
    rfl
  refine ⟨hfdr, ?_⟩
  rw [rootDrift, upsilon, hfdr, hU0]
  change G * (∑ ι ∈ M7.directionSet b, W ι - D + ((1 - s : ℝ) : ℂ) • diagL S (fu + (1 / 2 : ℝ) •
      ∑ ι ∈ M7.directionSet b, f2 ι)) * G = -(G * (D - ((1 - s : ℝ) : ℂ) • diagL S fu) * G) +
    (1 / 2 : ℝ) • ∑ ι ∈ M7.directionSet b, ((2 : ℝ) • (G * modDirection S s G (direction S ι) * G *
      modDirection S s G (direction S ι) * G) + ((1 - s : ℝ) : ℂ) • (G * diagL S (f2 ι) * G))
  have e : ∀ ι, G * modDirection S s G (direction S ι) * G * modDirection S s G (direction S ι) * G = G * W ι * G :=
    fun ι => by simp only [hW, Matrix.mul_assoc]
  simp only [e, map_add, map_smul, map_sum, Finset.smul_sum, smul_add, smul_smul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, neg_sub,
    Finset.sum_add_distrib]
  norm_num
  rw [Finset.sum_congr rfl fun ι _ => smul_comm ((1 - (s : ℂ)) : ℂ) ((1 / 2 : ℝ))
    (G * diagL (M := M) S (f2 ι) * G)]
  abel

end QD.ContinuationLocal
