module

public import QD.Defs.M7.ContinuationIto
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Lemma 11.3: `C°_{τ'}` is a smooth function of `(v, 𝒴)`

The map `(v, 𝒴) ↦ 𝒮ᵗ(1 - τ'𝒴S)T - α_{τ'} diag(Tᵗ𝟙)` is polynomial (§11.1), hence `C²`; and the row
and column sums as continuous linear maps.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Operator

namespace QD.ContinuationLocal

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Reading entries as a matrix, as a continuous real linear map. -/
noncomputable def siteOfL : (Λ → Λ → ℂ) →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).toLinearMap

/-- Reading a matrix in the Pi type, as a continuous real linear map. -/
noncomputable def siteToPiL : Matrix Λ Λ ℂ →L[ℝ] (Λ → Λ → ℂ) :=
  LinearMap.toContinuousLinearMap (Matrix.ofLinearEquiv ℝ).symm.toLinearMap

/-- `v ↦ diag v`, as a continuous real linear map. -/
noncomputable def diagonalL : (Λ → ℂ) →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap Λ ℝ ℂ)

/-- `T ↦ diag(Tᵗ𝟙)`, as a continuous real linear map. -/
noncomputable def colDiagL : Matrix Λ Λ ℂ →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun T => Matrix.diagonal (Tᵀ *ᵥ fun _ => 1)
      map_add' := fun A B => by rw [Matrix.transpose_add, Matrix.add_mulVec, Matrix.diagonal_add]; rfl
      map_smul' := fun c A => by
        ext i j
        by_cases h : i = j
        · subst h
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
        · simp [h] }

/-- The transpose, as a continuous real linear map. -/
noncomputable def transposeL : Matrix Λ Λ ℂ →L[ℝ] Matrix Λ Λ ℂ :=
  LinearMap.toContinuousLinearMap (Matrix.transposeLinearEquiv Λ Λ ℝ ℂ).toLinearMap

/-- The row sum at `x`. -/
noncomputable def rowSumL (x : Λ) : (Λ → Λ → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => ∑ y, K x y
      map_add' := fun A B => Finset.sum_add_distrib
      map_smul' := fun c A => by simp [Finset.smul_sum] }

/-- The column sum at `y`. -/
noncomputable def colSumL (y : Λ) : (Λ → Λ → ℂ) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun K => ∑ x, K x y
      map_add' := fun A B => Finset.sum_add_distrib
      map_smul' := fun c A => by simp [Finset.smul_sum] }

lemma contDiff_transformT (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) :
    ContDiff ℝ 2 fun v : Λ → ℂ => transformT 𝒬 τ Δ vs v := by
  unfold transformT
  refine contDiff_const.add (ContDiff.const_smul _ ?_)
  have h : ContDiff ℝ 2 fun v : Λ → ℂ => (Matrix.diagonal (fun x => v x - vs) : Matrix Λ Λ ℂ) :=
    diagonalL.contDiff.comp (contDiff_id.sub (contDiff_const (c := fun _ : Λ => vs)))
  exact h.mul contDiff_const

/-- `C°_{τ'}` as a function of `(v, 𝒴)` is `C²`. -/
lemma contDiff_centredCircMap (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (Δ vs : ℂ) :
    ContDiff ℝ 2 (M7.centredCircMap S 𝒬 τ Δ vs) := by
  have hT : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => transformT 𝒬 τ Δ vs p.1 :=
    (contDiff_transformT 𝒬 τ Δ vs).comp contDiff_fst
  have hX : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => (Matrix.of p.2 : Matrix Λ Λ ℂ) :=
    siteOfL.contDiff.comp contDiff_snd
  have hS : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => transformS S (transformT 𝒬 τ Δ vs p.1) :=
    contDiff_const.add (contDiff_const.mul (hT.sub contDiff_const))
  have hC : ContDiff ℝ 2 fun p : (Λ → ℂ) × (Λ → Λ → ℂ) =>
      centredCirc S τ Δ vs (Matrix.of p.2) (transformT 𝒬 τ Δ vs p.1) := by
    unfold centredCirc centredC
    refine ((((transposeL.contDiff.comp hS).mul (contDiff_const.sub (ContDiff.const_smul _ (hX.mul contDiff_const)))).mul
      hT).sub (ContDiff.const_smul _ (colDiagL.contDiff.comp hT)))
  exact siteToPiL.contDiff.comp hC

end QD.ContinuationLocal
