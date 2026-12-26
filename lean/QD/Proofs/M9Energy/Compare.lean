module

public import QD.Proofs.M9Energy.Weights
public import QD.Statements.M1.M1Variational
public import QD.Lib.CellAverage
public import QD.Lib.DirichletForms
public import QD.Lib.SiteTrace
public import QD.Lib.WardContinuation
public import QD.Lib.WardIdentity
public import QD.Lib.SmoothCompare

/-!
# The difference `𝒞⁰ - Φ`

proof of Lemma 14.11: the range of the transform. The zero row and column sums of `𝒞 - Φ` (Ward identity) and
its bound in the `Φ` norms are in the library module `QD.Lib.SmoothCompare` (namespace `QD.Lib.Smooth`), moved there unchanged
and shared with Lemma 14.12.
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator ENNReal

open QD.Lib.RelNormForms
open QD.Lib.Smooth hiding sq

namespace QD.M9Energy

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ}

/-- A transform `1 + diag(c) 𝒬` on a grid with cells of diameter at most `D` has range `D`. -/
lemma transform_local (𝒢 : Finpartition Λ) {D : ℝ} (hD : 0 ≤ D)
    (h𝒢 : ∀ Q ∈ 𝒢.parts, ∀ x ∈ Q, ∀ y ∈ Q, (supDist x y : ℝ) ≤ D) (c : Λ → ℂ) (u v : Λ → ℂ) (x : Λ)
    (h : ∀ y : Λ, (supDist x.1 y.1 : ℝ) ≤ D → u y = v y) :
    ((1 + Matrix.diagonal c * cellAverage 𝒢) *ᵥ u) x = ((1 + Matrix.diagonal c * cellAverage 𝒢) *ᵥ v) x := by
  have h1 : u x = v x := h x (by simpa [QD.Lib.Walk.supDist_self] using hD)
  have h2 : (cellAverage 𝒢 *ᵥ u) x = (cellAverage 𝒢 *ᵥ v) x := by
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : 𝒢.part x.1 = 𝒢.part y.1
    · have hmem : y.1 ∈ 𝒢.part x.1 := hy ▸ 𝒢.mem_part y.2
      rw [h y (h𝒢 _ (𝒢.part_mem.2 x.2) _ (𝒢.mem_part x.2) _ hmem)]
    · simp [cellAverage, hy]
  simp only [Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pi.add_apply, Matrix.mulVec_diagonal,
    h1, h2]

end QD.M9Energy
