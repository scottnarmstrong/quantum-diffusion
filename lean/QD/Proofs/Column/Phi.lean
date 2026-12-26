module

public import QD.Lib.FourthTools
public import QD.Proofs.Column.Calculus
public import QD.Lib.Displacement
public import QD.Lib.Resolvent
public import QD.Defs.M2.Displacement

/-!
# Lemma 8.19: the column test as a quadratic form

 .
-/

public section

open scoped Matrix ComplexOrder NNReal InnerProductSpace Matrix.Norms.L2Operator
open QD.Lib QD.Lib.Resolvent

namespace QD.Column

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The column test as a real linear map of the entries: `Z ↦ (√W_x (Z^{(k)} u)_{x,a})`. -/
noncomputable def colT (W : Λ → ℝ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (u : Λ × Fin M → ℂ) :
    ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] EuclideanSpace ℂ (Λ × Fin M) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => WithLp.toLp 2 fun j => ((√(W j.1) : ℝ) : ℂ) * (orbDisplaceNorm γ k (Matrix.of Z) *ᵥ u) j
      map_add' := fun Z Z' => by
        rw [← WithLp.toLp_add]
        congr 1
        funext j
        have e : orbDisplaceNorm γ k (Matrix.of (Z + Z')) =
            orbDisplaceNorm γ k (Matrix.of Z) + orbDisplaceNorm γ k (Matrix.of Z') := by
          ext a' b'
          simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
            smul_eq_mul]
          ring
        rw [e, Matrix.add_mulVec, Pi.add_apply, Pi.add_apply, mul_add]
      map_smul' := fun r Z => by
        rw [RingHom.id_apply, ← WithLp.toLp_smul]
        congr 1
        funext j
        have e : orbDisplaceNorm γ k (Matrix.of (r • Z)) = r • orbDisplaceNorm γ k (Matrix.of Z) := by
          ext a' b'
          simp only [orbDisplaceNorm, orbDisplace, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
            Complex.real_smul]
          ring
        rw [e, Matrix.smul_mulVec, Pi.smul_apply, Pi.smul_apply, mul_smul_comm] }

/-- The square norm of the column test is the weighted column sum. -/
lemma norm_colT_sq {W : Λ → ℝ} (hW0 : ∀ x, 0 ≤ W x) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (u : Λ × Fin M → ℂ)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ‖colT W γ k u (Matrix.of.symm A)‖ ^ 2 = ∑ y, W y * nsq y (orbDisplaceNorm γ k A *ᵥ u) := by
  rw [EuclideanSpace.norm_sq_eq]
  have e : ∀ j, (colT W γ k u (Matrix.of.symm A)) j = ((√(W j.1) : ℝ) : ℂ) * (orbDisplaceNorm γ k A *ᵥ u) j :=
    fun j => rfl
  simp only [e, norm_mul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (hW0 _)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold nsq
  rw [Finset.mul_sum]

/-- The inner product of two column tests. -/
lemma inner_colT {W : Λ → ℝ} (hW0 : ∀ x, 0 ≤ W x) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) (u : Λ × Fin M → ℂ)
    (G N : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ⟪colT W γ k u (Matrix.of.symm G), colT W γ k u (Matrix.of.symm N)⟫_ℝ =
      (star (fun j : Λ × Fin M => (W j.1 : ℂ) * (orbDisplaceNorm γ k G *ᵥ u) j) ⬝ᵥ
        (orbDisplaceNorm γ k N *ᵥ u)).re := by
  have hi : ∀ a' b' : EuclideanSpace ℂ (Λ × Fin M), ⟪a', b'⟫_ℝ = ∑ i, (star (a' i) * b' i).re := by
    intro a' b'
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ => by
      rw [Complex.inner, mul_comm]
      rfl
  rw [hi, dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      (colT W γ k u (Matrix.of.symm A)) j = ((√(W j.1) : ℝ) : ℂ) * (orbDisplaceNorm γ k A *ᵥ u) j := fun A => rfl
  have hs : ((√(W j.1) : ℝ) : ℂ) * ((√(W j.1) : ℝ) : ℂ) = (W j.1 : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hW0 _)]
  rw [e, e]
  congr 1
  simp only [Pi.star_apply, star_mul', Complex.star_def, Complex.conj_ofReal]
  rw [← hs]
  ring

/-- `Φ` is `γ_{|k|}²` times the square norm of the column test. -/
lemma columnSum_eq_colT {W : Λ → ℝ} (hW0 : ∀ x, 0 ≤ W x) {γ : ℕ → ℝ} (k : Fin 3 → ℕ) (hγk : γ (multiIndexAbs k) ≠ 0)
    (x₀ : Λ) (ψ : Fin M → ℂ) :
    (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ => ∑ x, W x * M3.columnWeight (orbDisplace k (Matrix.of Z)) x₀ ψ x) =
      fun Z => γ (multiIndexAbs k) ^ 2 * ‖colT W γ k (embed x₀ ψ) Z‖ ^ 2 := by
  funext Z
  have h8 := norm_colT_sq hW0 γ k (embed x₀ ψ) (Matrix.of Z)
  rw [Equiv.symm_apply_apply] at h8
  rw [h8, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have e0 : orbDisplace k (Matrix.of Z) = ((γ (multiIndexAbs k) : ℝ) : ℂ) • orbDisplaceNorm γ k (Matrix.of Z) := by
    rw [orbDisplaceNorm, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 hγk), one_smul]
  rw [e0, ← columnWeight_eq_nsq]
  have e : M3.columnWeight (((γ (multiIndexAbs k) : ℝ) : ℂ) • orbDisplaceNorm γ k (Matrix.of Z)) x₀ ψ x =
      γ (multiIndexAbs k) ^ 2 * M3.columnWeight (orbDisplaceNorm γ k (Matrix.of Z)) x₀ ψ x := by
    rw [M3.columnWeight, M3.columnWeight, euclidNormSq_eq, euclidNormSq_eq]
    have e2 : block (((γ (multiIndexAbs k) : ℝ) : ℂ) • orbDisplaceNorm γ k (Matrix.of Z)) x x₀ =
        ((γ (multiIndexAbs k) : ℝ) : ℂ) • block (orbDisplaceNorm γ k (Matrix.of Z)) x x₀ := rfl
    rw [e2, Matrix.smul_mulVec, WithLp.toLp_smul, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [e]
  ring

end QD.Column
