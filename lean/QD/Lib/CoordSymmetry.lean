module

public import QD.Defs.M9.Replacement
public import QD.Lib.CoordHerm
public import QD.Lib.CoordLaw
public import QD.Lib.ConjDirection
public import QD.Lib.PairIncrement
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Library: conjugation and independent replacement of the coordinates of a cube

Conjugating the Hermitian input changes the sign of the imaginary directions (proof of Lemma 14.12), which preserves
the law of the coordinates; replacing the coordinates rooted in a set by an independent copy also preserves it
(proof of Lemma 14.10).
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory QD.Lib.PairIncrement QD.Lib.CoordLaw QD.Lib.ConjDirection
open scoped Matrix NNReal ComplexConjugate ENNReal ComplexOrder

namespace QD.Lib.CoordSymmetry

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- Conjugation on the coordinates. -/
def sigma (w : CubeDirection Λ M → ℝ) : CubeDirection Λ M → ℝ :=
  fun ι => if isImag ι then -w ι else w ι

lemma sigma_sigma (w : CubeDirection Λ M → ℝ) : sigma (sigma w) = w := by
  funext ι
  unfold sigma
  split_ifs <;> simp

lemma measurePreserving_sigma (t : ℝ≥0) :
    MeasurePreserving (sigma (Λ := Λ) (M := M)) (coordLaw Λ M t) (coordLaw Λ M t) := by
  unfold coordLaw
  refine measurePreserving_pi (fun _ => gaussianReal 0 t) (fun _ => gaussianReal 0 t)
    (f := fun ι (x : ℝ) => if isImag (Λ := Λ) (M := M) ι then -x else x) fun ι => ?_
  split_ifs
  · exact ⟨measurable_neg, by
      have h := gaussianReal_map_neg (μ := 0) (v := t)
      rwa [neg_zero] at h⟩
  · exact MeasurePreserving.id _

lemma coordMatrix_sigma (S : Matrix Λ Λ ℝ) (w : CubeDirection Λ M → ℝ) :
    coordMatrix S (sigma w) = (coordMatrix S w)ᵀ := by
  have h : (coordMatrix S w).map (starRingEnd ℂ) = (coordMatrix S w)ᵀ := by
    ext i j
    have h := congrFun (congrFun (QD.Lib.CoordHerm.coordMatrix_herm S w).eq j) i
    rw [conjTranspose_apply] at h
    rw [map_apply, transpose_apply, ← h]
    rfl
  rw [← h]
  ext i j
  simp only [coordMatrix, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul,
    Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun ι _ => ?_
  have e := congrFun (congrFun (map_conj_direction S ι) i) j
  rw [map_apply] at e
  rw [e, sigma]
  split_ifs <;> simp

lemma measM_coordMatrix (S : Matrix Λ Λ ℝ) : MeasM fun w : CubeDirection Λ M → ℝ => coordMatrix S w := by
  intro i j
  simp only [coordMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact Finset.measurable_sum _ fun ι _ =>
    (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply ι)).mul measurable_const

lemma measurable_replaceCoords (A : Finset (Fin 3 → ℤ)) :
    Measurable fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A z.1 z.2 := by
  refine Measurable.of_eval fun i => ?_
  unfold replaceCoords
  split_ifs
  · exact (measurable_pi_apply i).comp measurable_snd
  · exact (measurable_pi_apply i).comp measurable_fst

lemma measurePreserving_replaceCoords (A : Finset (Fin 3 → ℤ)) (t : ℝ≥0) :
    MeasurePreserving (fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A z.1 z.2)
      ((coordLaw Λ M t).prod (coordLaw Λ M t)) (coordLaw Λ M t) := by
  refine ⟨measurable_replaceCoords A, ?_⟩
  unfold coordLaw
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : (fun z : (CubeDirection Λ M → ℝ) × (CubeDirection Λ M → ℝ) => replaceCoords A z.1 z.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun i => if (i.root.site).1 ∈ A then Set.univ else s i) ×ˢ
        (Set.univ.pi fun i => if (i.root.site).1 ∈ A then s i else Set.univ) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod, ← forall_and]
    refine forall_congr' fun i => ?_
    unfold replaceCoords
    split_ifs <;> simp
  rw [Measure.map_apply (measurable_replaceCoords A) (MeasurableSet.univ_pi hs), e, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

section Meas

variable {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] {A : α → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
lemma measurable_entries (hA : MeasM A) : Measurable fun a => fun i j => A a i j :=
  Measurable.of_eval fun i => Measurable.of_eval fun j => hA i j

lemma measurable_matOpNorm (hA : MeasM A) : Measurable fun a => matOpNorm (A a) := by
  let L : (n → n → ℂ) →ₗ[ℂ] (EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n) :=
    { toFun := fun p => toEuclideanCLM (𝕜 := ℂ) (Matrix.of p)
      map_add' := fun p q => map_add (toEuclideanCLM (𝕜 := ℂ)) (Matrix.of p) (Matrix.of q)
      map_smul' := fun c p => map_smul (toEuclideanCLM (𝕜 := ℂ)) c (Matrix.of p) }
  have hL : Continuous fun p => ‖L p‖ := continuous_norm.comp L.continuous_of_finiteDimensional
  exact hL.measurable.comp (measurable_entries hA)

lemma measurableSet_isUnit (hA : MeasM A) : MeasurableSet {a | IsUnit (A a)} := by
  have hd : Measurable fun a => (A a).det := by
    simp only [det_apply]
    exact Finset.measurable_sum _ fun σ _ => (Finset.measurable_prod _ fun i _ => hA _ _).const_smul _
  have e : {a | IsUnit (A a)} = (fun a => (A a).det) ⁻¹' {0}ᶜ := by
    ext a
    rw [Set.mem_ofPred_eq, isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    rfl
  rw [e]
  exact hd (measurableSet_singleton 0).compl

end Meas

end QD.Lib.CoordSymmetry
