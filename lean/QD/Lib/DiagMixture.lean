module

public import QD.Lib.QuadOpNorm
public import QD.Defs.Observables.Laws

/-!
# Library: diagonal entries of real `3 × 3` matrices; Gaussian mixtures depend only on the matrix on the interval

`|A i i| ≤ ‖A‖` and `lo ≤ A i i` under `lo Id ⪯ A`, by testing the quadratic form on a basis vector; and
`gaussianMixture μ I D` depends only on `D` on `I` (Theorem 1, §4.1, "`𝒟_M(E) = d_M(E) Id_3`").
-/

@[expose] public section

open MeasureTheory Matrix

namespace QD.Lib.DiagMixture

theorem dotProduct_single_mulVec_single {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i : n) :
    dotProduct (Pi.single i 1) (A *ᵥ Pi.single i 1) = A i i := by
  simp

theorem dotProduct_single_single {n : Type*} [Fintype n] [DecidableEq n] (i : n) :
    dotProduct (Pi.single i (1 : ℝ)) (Pi.single i 1) = 1 := by
  simp

theorem abs_apply_self_le_matOpNorm {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) (i : n) :
    |A i i| ≤ matOpNorm A := by
  have h := QD.Lib.QuadOpNorm.abs_dotProduct_mulVec_le_matOpNorm A (Pi.single i 1)
  rwa [dotProduct_single_mulVec_single, dotProduct_single_single, mul_one] at h

theorem le_apply_self_of_isLoewnerBetween {lo hi : ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ} (h : IsLoewnerBetween lo hi A)
    (i : Fin 3) : lo ≤ A i i := by
  have h1 := (h (Pi.single i 1)).1
  rwa [dotProduct_single_mulVec_single, dotProduct_single_single, mul_one] at h1

theorem gaussianMixture_congr {μ : Measure ℝ} {I : Set ℝ} (hI : MeasurableSet I) {D D' : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (h : ∀ s ∈ I, D s = D' s) : gaussianMixture μ I D = gaussianMixture μ I D' := by
  unfold gaussianMixture Measure.bind
  congr 1
  refine Measure.map_congr ((ae_restrict_iff' hI).2 (Filter.Eventually.of_forall fun s hs => ?_))
  simp only [h s hs]

end QD.Lib.DiagMixture
