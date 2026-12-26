module

public import QD.Defs.M9.Replacement
public import QD.Lib.CoordHerm
public import QD.Lib.CoordLaw
public import QD.Lib.ConjDirection
public import QD.Lib.RangeOne
public import QD.Lib.PairIncrement
public import QD.Lib.DistOppLimit
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Conjugation of the coordinates, and measurability

"Conjugating the Hermitian input transposes the shifted resolvent" and "`Y` and `-Y` have the same law"
(proof of Lemma 14.12): on the coordinates, conjugation changes the sign of the imaginary directions, which preserves
their centred Gaussian law. The measurability facts used to treat the real event as a Borel set of coordinates.
-/

@[expose] public section

open Matrix MeasureTheory ProbabilityTheory QD.Lib.PairIncrement QD.Lib.CoordLaw QD.Lib.ConjDirection
open scoped Matrix NNReal ComplexConjugate ENNReal ComplexOrder

namespace QD.M9Smoothing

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

section Meas

variable {α n : Type*} [MeasurableSpace α] [Fintype n] [DecidableEq n] {A B : α → Matrix n n ℂ}

omit [Fintype n] [DecidableEq n] in
lemma measM_transpose (hA : MeasM A) : MeasM fun a => (A a)ᵀ := fun i j => hA j i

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

omit [DecidableEq n] in
lemma lsc_relNorm_entries :
    LowerSemicontinuous fun p : (n → n → ℂ) × (n → n → ℂ) => relNorm (Matrix.of p.1) (Matrix.of p.2) := by
  have h := QD.Lib.DistOppLimit.lowerSemicontinuous_relNorm (σ := n)
  rw [lowerSemicontinuous_iff_isOpen_preimage] at h ⊢
  intro y
  have c : Continuous fun p : (n → n → ℂ) × (n → n → ℂ) => (Matrix.of p.1, Matrix.of p.2) :=
    (continuous_matrix fun i j => (continuous_apply_apply i j).comp continuous_fst).prodMk
      (continuous_matrix fun i j => (continuous_apply_apply i j).comp continuous_snd)
  exact (h y).preimage c

omit [Fintype n] [DecidableEq n] in
/-- A lower semicontinuous function of the entries of two matrices is measurable along measurable matrices. -/
lemma measurable_of_lsc_entries (F : Matrix n n ℂ → Matrix n n ℂ → ℝ≥0∞) [Finite n]
    (hF : LowerSemicontinuous fun p : (n → n → ℂ) × (n → n → ℂ) => F (Matrix.of p.1) (Matrix.of p.2))
    (hA : MeasM A) (hB : MeasM B) : Measurable fun a => F (A a) (B a) :=
  hF.measurable.comp ((measurable_entries hA).prodMk (measurable_entries hB))

omit [DecidableEq n] in
lemma measurable_relNorm (hA : MeasM A) (hB : MeasM B) : Measurable fun a => relNorm (A a) (B a) :=
  measurable_of_lsc_entries relNorm lsc_relNorm_entries hA hB

omit [DecidableEq n] in
/-- Positive semidefiniteness is a closed condition. -/
lemma measurableSet_posSemidef (hA : MeasM A) : MeasurableSet {a | (A a).PosSemidef} := by
  have c : Continuous fun p : n → n → ℂ => (Matrix.of p : Matrix n n ℂ) :=
    continuous_matrix fun i j => continuous_apply_apply i j
  have h : IsClosed {p : n → n → ℂ | (Matrix.of p : Matrix n n ℂ).PosSemidef} := by
    have e : {p : n → n → ℂ | (Matrix.of p : Matrix n n ℂ).PosSemidef} =
        {p | (Matrix.of p : Matrix n n ℂ)ᴴ = Matrix.of p} ∩
          ⋂ x : n → ℂ, {p | 0 ≤ (star x ⬝ᵥ ((Matrix.of p : Matrix n n ℂ) *ᵥ x)).re} ∩
            {p | (star x ⬝ᵥ ((Matrix.of p : Matrix n n ℂ) *ᵥ x)).im = 0} := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, posSemidef_iff_dotProduct_mulVec,
        IsHermitian, Complex.nonneg_iff, eq_comm (a := (0 : ℝ))]
    rw [e]
    refine (isClosed_eq c.matrix_conjTranspose c).inter (isClosed_iInter fun x => ?_)
    have d : Continuous fun p : n → n → ℂ => star x ⬝ᵥ ((Matrix.of p : Matrix n n ℂ) *ᵥ x) :=
      continuous_const.dotProduct (c.matrix_mulVec continuous_const)
    exact (isClosed_le continuous_const (Complex.continuous_re.comp d)).inter
      (isClosed_eq (Complex.continuous_im.comp d) continuous_const)
  exact h.measurableSet.preimage (measurable_entries hA)

end Meas

end QD.M9Smoothing
