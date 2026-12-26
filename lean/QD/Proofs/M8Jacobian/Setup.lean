module

public import QD.Defs.M8.Count
public import QD.Proofs.M8Jacobian.Rational
public import QD.Lib.Direction
public import QD.Lib.SchurComplement
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Instances.Matrix

/-!
# Lemma 13.12: the bad inputs for one choice of pivots, coordinates, projections and intervals

proof of Lemma 13.12.
-/

public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Jacobian

variable {N p : ℕ} {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The input as a function of the variables of the directions. -/
@[expose] noncomputable def inputOf (S : Matrix Λ Λ ℝ) (x : CubeDirection Λ M → ℝ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι, (x ι : ℂ) • direction S ι

/-- The resolvent of the input. -/
@[expose] noncomputable def resOf (S : Matrix Λ Λ ℝ) (z : ℂ) (x : CubeDirection Λ M → ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  matResolvent (inputOf S x) z

/-- The pivot matrix `Φ'_{·𝓔₀}`. -/
@[expose] noncomputable def pivOf (S : Matrix Λ Λ ℝ) (z : ℂ) (η : ℝ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)
    (𝓔 : Fin p → Λ × Fin M) (x : CubeDirection Λ M → ℝ) : Matrix (Fin p) (Fin p) ℂ :=
  (A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x)).submatrix Fin.castSucc 𝓔

/-- The standard deviation of the diagonal entry at the coordinate `q`. -/
@[expose] noncomputable def scOf (S : Matrix Λ Λ ℝ) (q : Λ × Fin M) : ℝ :=
  √(S q.1 q.1 / M)

/-- The real Jacobian of the projected row in the diagonal variables. -/
@[expose] noncomputable def jacOf (S : Matrix Λ Λ ℝ) (z : ℂ) (η : ℝ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)
    (𝓔 : Fin p → Λ × Fin M) (e e' : Fin N → Λ × Fin M) (σ : Fin N → Bool) (x : CubeDirection Λ M → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k => part (σ i) (-((scOf S (e k) : ℝ) : ℂ) * M8.interpRow η (resOf S z x) A 𝓔 (e k) *
    M8.interpResolvent η (resOf S z x) A 𝓔 (e k) (e' i))

/-- The bad inputs for one choice. -/
@[expose] noncomputable def badSet (S : Matrix Λ Λ ℝ) (z : ℂ) (η : ℝ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)
    (𝓔 : Fin p → Λ × Fin M) (e e' : Fin N → Λ × Fin M) (σ : Fin N → Bool) (lam : ℝ) (d : Fin N → ℝ) :
    Set (CubeDirection Λ M → ℝ) :=
  {x | Function.Injective e ∧ (pivOf S z η A 𝓔 x).det ≠ 0 ∧ lam ≤ |(jacOf S z η A 𝓔 e e' σ x).det| ∧
    ∀ i, |part (σ i) (M8.interpRow η (resOf S z x) A 𝓔 (e' i))| ≤ 2 * d i}

lemma isHermitian_inputOf (S : Matrix Λ Λ ℝ) (x : CubeDirection Λ M → ℝ) : (inputOf S x).IsHermitian :=
  isSelfAdjoint_sum _ fun ι _ => IsSelfAdjoint.smul (Complex.conj_ofReal _) (QD.Lib.Direction.isHermitian_direction S ι)

lemma det_inputOf_ne_zero (S : Matrix Λ Λ ℝ) {z : ℂ} (hz : 0 < z.im) (x : CubeDirection Λ M → ℝ) :
    (inputOf S x - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1
    (QD.Lib.SchurComplement.isUnit_sub_smul (isHermitian_inputOf S x) hz)).ne_zero

lemma continuous_resOf (S : Matrix Λ Λ ℝ) {z : ℂ} (hz : 0 < z.im) : Continuous (resOf (M := M) S z) := by
  have hA : Continuous fun x => inputOf (M := M) S x - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :=
    (continuous_finsetSum _ fun ι _ =>
      (Complex.continuous_ofReal.comp (continuous_apply ι)).smul continuous_const).sub continuous_const
  refine continuous_iff_continuousAt.2 fun x => (continuousAt_matrix_inv _ ?_).comp
    (f := fun x => inputOf S x - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) hA.continuousAt
  rw [show (Ring.inverse : ℂ → ℂ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ (det_inputOf_ne_zero S hz x)

lemma measurableSet_badSet (S : Matrix Λ Λ ℝ) {z : ℂ} (hz : 0 < z.im) (η : ℝ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)
    (𝓔 : Fin p → Λ × Fin M) (e e' : Fin N → Λ × Fin M) (σ : Fin N → Bool) (lam : ℝ) (d : Fin N → ℝ) :
    MeasurableSet (badSet S z η A 𝓔 e e' σ lam d) := by
  have hG : Continuous (resOf (M := M) S z) := continuous_resOf S hz
  have hΦ : Continuous fun x => A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x) :=
    continuous_const.matrix_mul ((continuous_const_smul ((Real.sqrt η : ℝ) : ℂ)).comp hG)
  have hPc : Continuous (pivOf S z η A 𝓔) := hΦ.matrix_submatrix _ _
  have hGe : ∀ a b, Measurable fun x => resOf S z x a b := fun a b => (hG.matrix_elem a b).measurable
  have hΦe : ∀ (a : Fin (p + 1)) (b : Λ × Fin M), Measurable fun x => ((A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x) : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)) a b := fun a b =>
    (hΦ.matrix_elem a b).measurable
  have hinv : ∀ a b, Measurable fun x => (pivOf S z η A 𝓔 x)⁻¹ a b := by
    intro a b
    simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    exact hPc.matrix_det.measurable.inv.mul (hPc.matrix_adjugate.matrix_elem a b).measurable
  have hwm : ∀ q, Measurable fun x => M8.interpRow η (resOf S z x) A 𝓔 q := by
    intro q
    have e : (fun x => M8.interpRow η (resOf S z x) A 𝓔 q) = fun x =>
        (A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x)) (Fin.last p) q -
        ∑ j, (∑ k, (A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x)) (Fin.last p) (𝓔 k) * (pivOf S z η A 𝓔 x)⁻¹ k j) *
          (A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x)) j.castSucc q := rfl
    rw [e]
    exact (hΦe _ _).sub (Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun k _ => (hΦe _ _).mul (hinv k j)).mul (hΦe _ _))
  have hGm : ∀ r q, Measurable fun x => M8.interpResolvent η (resOf S z x) A 𝓔 r q := by
    intro r q
    have e : (fun x => M8.interpResolvent η (resOf S z x) A 𝓔 r q) = fun x => resOf S z x r q -
        ∑ j, (∑ k, resOf S z x r (𝓔 k) * (pivOf S z η A 𝓔 x)⁻¹ k j) *
          (A * (((Real.sqrt η : ℝ) : ℂ) • resOf S z x)) j.castSucc q := rfl
    rw [e]
    exact (hGe _ _).sub (Finset.measurable_sum _ fun j _ =>
      (Finset.measurable_sum _ fun k _ => (hGe _ _).mul (hinv k j)).mul (hΦe _ _))
  have hJm : Measurable fun x => (jacOf S z η A 𝓔 e e' σ x).det := by
    simp only [Matrix.det_apply]
    refine Finset.measurable_sum _ fun τ _ => Measurable.const_smul (Finset.measurable_prod _ fun i _ => ?_) _
    exact (part _).continuous.measurable.comp ((measurable_const.mul (hwm _)).mul (hGm _ _))
  refine (MeasurableSet.const _).inter ((hPc.matrix_det.measurable (measurableSet_singleton 0).compl).inter
    ((measurableSet_le measurable_const (continuous_abs.measurable.comp hJm)).inter ?_))
  refine MeasurableSet.congr (MeasurableSet.iInter fun i => measurableSet_le
    (continuous_abs.measurable.comp ((part (σ i)).continuous.measurable.comp (hwm (e' i))))
    (measurable_const (a := 2 * d i))) ?_
  ext x
  exact Set.mem_iInter

end QD.M8Jacobian
