module

public import QD.Proofs.M9Locality.Path
public import QD.Lib.CoordLaw
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Lemma 14.10: invariance of the law of the coordinates under rotation

"Each fixed angle has the original law" (proof of Lemma 14.10). The law `coordLaw` of the coordinates is in
the
library module `QD.Lib.CoordLaw`, moved there unchanged and shared with Lemma 14.12.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

open QD.Lib.CoordLaw

namespace QD.M9Locality

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma map_rot_gaussian (t : ℝ≥0) (u : ℝ) :
    MeasurePreserving (fun p : ℝ × ℝ => Real.cos u * p.1 + Real.sin u * p.2)
      ((gaussianReal 0 t).prod (gaussianReal 0 t)) (gaussianReal 0 t) := by
  refine ⟨by fun_prop, ?_⟩
  have e : (fun p : ℝ × ℝ => Real.cos u * p.1 + Real.sin u * p.2) =
      (fun q : ℝ × ℝ => q.1 + q.2) ∘ Prod.map (Real.cos u * ·) (Real.sin u * ·) := rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop)]
  change Measure.conv (Measure.map (Real.cos u * ·) (gaussianReal 0 t))
    (Measure.map (Real.sin u * ·) (gaussianReal 0 t)) = _
  rw [gaussianReal_map_const_mul, gaussianReal_map_const_mul, gaussianReal_conv_gaussianReal]
  congr 1
  · ring
  · refine NNReal.coe_injective ?_
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    linear_combination (t : ℝ) * Real.cos_sq_add_sin_sq u

/-- The rotated coordinates have the original law. -/
lemma map_rotC (t : ℝ≥0) (Q : Finset (Fin 3 → ℤ)) (u : ℝ) :
    MeasurePreserving (fun p : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => rotC Q u p.1 p.2)
      ((coordLaw Λ M t).prod (coordLaw Λ M t)) (coordLaw Λ M t) := by
  have h1 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (CubeDirection Λ M) (fun _ => gaussianReal 0 t)
    (fun _ => gaussianReal 0 t)).symm
  have h2 : MeasurePreserving (fun (z : CubeDirection Λ M → ℝ × ℝ) (ι : CubeDirection Λ M) =>
        if (ι.root.site).1 ∈ Q then Real.cos u * (z ι).1 + Real.sin u * (z ι).2 else (z ι).1)
      (Measure.pi fun _ => (gaussianReal 0 t).prod (gaussianReal 0 t)) (coordLaw Λ M t) := by
    refine measurePreserving_pi _ _ (f := fun (ι : CubeDirection Λ M) (p : ℝ × ℝ) =>
      if (ι.root.site).1 ∈ Q then Real.cos u * p.1 + Real.sin u * p.2 else p.1) fun ι => ?_
    split_ifs
    · exact map_rot_gaussian t u
    · exact measurePreserving_fst
  exact h2.comp h1

end QD.M9Locality
