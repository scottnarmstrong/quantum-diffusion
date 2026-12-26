module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Lib.MomentForcing
public import QD.Lib.Walk
public import QD.Lib.VStarConj

/-!
# Library: the reference pair `(v_* 𝟙, K_s)` is a Ward pair

§5.4: "The reference pair `(v_* 𝟙, K_s)` satisfies (5.19) since `λ = 1 + Δ/v_*`." With `S𝟙 = 𝟙` and `S = Sᵗ`,
`K_s(Δ𝟙 + τ S v_*𝟙) = K_sᵗ(Δ𝟙 + τ S v_*𝟙) = v_*𝟙` for `τ = 1 - s` (`wardPair_ref`).
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.WardRef

open QD.Lib.Moment QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)}

/-- A real symmetric matrix with unit row sums maps the constants to themselves. -/
lemma cplx_mulVec_const {S : Matrix Λ Λ ℝ} (hrow : ∀ x, ∑ y, S x y = 1) (a : ℂ) :
    cplx S *ᵥ (fun _ => a) = fun _ => a := by
  funext x
  simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hrow, Complex.ofReal_one, one_mul]

/-- **The reference is a Ward pair**: `K⁺_s(Δ𝟙 + τ S v_*𝟙) = K⁺_sᵗ(Δ𝟙 + τ S v_*𝟙) = v_*𝟙` with `τ = 1 - s`, from
`|m|⁻² = 1 + η/Im m`. -/
lemma wardPair_ref {S : Matrix Λ Λ ℝ} (hrow : ∀ x, ∑ y, S x y = 1) (hsym : ∀ x y, S x y = S y x) {m : ℂ} {η s : ℝ}
    (hm : (‖m‖ ^ 2)⁻¹ = 1 + η / m.im) (him : 0 < m.im)
    (hu : IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S)) :
    WardPair S (1 - s) (η : ℂ) (fun _ => vStarPair m (conj m)) (walkKernel S s m (conj m)) := by
  set A := walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S with hA
  have hlam : walkLambda m (conj m) = ((1 + η / m.im : ℝ) : ℂ) := by
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← hm]
    push_cast
    rfl
  have hv : (fun x => (η : ℂ) + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ fun _ => vStarPair m (conj m))) x) =
      A *ᵥ (fun _ => vStarPair m (conj m)) := by
    rw [cplx_mulVec_const hrow, hA, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      cplx_mulVec_const hrow, hlam, vStarPair_conj]
    funext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have him' : (m.im : ℂ) ≠ 0 := by exact_mod_cast him.ne'
    push_cast
    field_simp
    ring
  have hT : Aᵀ = A := by
    rw [hA, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one]
    congr 2
    ext x y
    simp [cplx, hsym]
  have hK : walkKernel S s m (conj m) = A⁻¹ := rfl
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).1 hu
  have hKA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A hdet
  refine ⟨?_, ?_⟩
  · rw [hK, hv, Matrix.mulVec_mulVec, hKA, Matrix.one_mulVec]
  · rw [hK, hv, Matrix.transpose_nonsing_inv, hT, Matrix.mulVec_mulVec, hKA, Matrix.one_mulVec]

end QD.Lib.WardRef
