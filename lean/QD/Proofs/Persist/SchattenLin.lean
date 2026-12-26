module

public import QD.Proofs.Persist.Partial
public import QD.Defs.M4.Tests
public import QD.Statements.M2.M2Schatten

/-!
# Persistence: the linear map of the Schatten test

Proposition 8.11 (the Schatten test through the integrated form of (6.23)). The Schatten
test of Lemma 8.18 is `Φ(Z) = ‖P_l W^{1/2} Z^{[k]} W^{1/2} P_r‖²_{2q}`, `W = S Im g_{s₀}` known at `s_in`. Its inner map
`(Z, w) ↦ P_l diag(w) Z^{[k]} diag(w) P_r` (`QD.Persist.schMap`) is smooth in both variables and real-linear in `Z`, so for
Itô's formula with the parameter `w = W^{1/2}` its first derivative in the direction `(V, 0)` is its value at `(V, w)` and its
second derivative there vanishes; `Φ = ‖·‖²_{2q} ∘ schMap(·, w)` (`QD.Persist.schatten_eq_sqSchatten`).
-/

public section

open scoped Matrix

namespace QD.Persist

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The inner map of the Schatten test: `P_l diag(w) Z^{[k]} diag(w) P_r`, on the entry functions. -/
@[expose] noncomputable def schMap (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ)
    (q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × (Λ → ℂ)) : (Λ × Fin M) → (Λ × Fin M) → ℂ :=
  Matrix.of.symm (Pl * (orbDiag q.2 * orbDisplace k (Matrix.of q.1) * orbDiag q.2) * Pr)

lemma schMap_apply (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ)
    (q : ((Λ × Fin M) → (Λ × Fin M) → ℂ) × (Λ → ℂ)) (i j : Λ × Fin M) :
    schMap Pl Pr k q i j = ∑ y, (∑ x, Pl i x * (q.2 x.1 * ((displacementMonomial k (x.1.1 - y.1.1) : ℂ) * q.1 x y) *
      q.2 y.1)) * Pr y j := by
  change (Pl * (orbDiag q.2 * orbDisplace k (Matrix.of q.1) * orbDiag q.2) * Pr :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ) i j = _
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [orbDiag, Matrix.mul_diagonal, Matrix.diagonal_mul, orbDisplace, Matrix.of_apply]

/-- **The inner map is smooth.** -/
lemma contDiff_schMap (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (schMap Pl Pr k) := by
  have h : schMap Pl Pr k = fun q i j => ∑ y, (∑ x, Pl i x * (q.2 x.1 *
      ((displacementMonomial k (x.1.1 - y.1.1) : ℂ) * q.1 x y) * q.2 y.1)) * Pr y j := by
    funext q i j
    exact schMap_apply Pl Pr k q i j
  rw [h]
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ContDiff.sum fun y _ => ContDiff.mul ?_ contDiff_const
  refine ContDiff.sum fun x _ => contDiff_const.mul (ContDiff.mul (ContDiff.mul ?_ ?_) ?_)
  · exact (contDiff_apply ℝ ℂ x.1).comp contDiff_snd
  · exact contDiff_const.mul ((contDiff_apply_apply ℝ ℂ x y).comp contDiff_fst)
  · exact (contDiff_apply ℝ ℂ y.1).comp contDiff_snd

/-- The inner map at a fixed parameter, as a continuous real-linear map. -/
@[expose] noncomputable def schLin (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (w : Λ → ℂ) :
    ((Λ × Fin M) → (Λ × Fin M) → ℂ) →L[ℝ] ((Λ × Fin M) → (Λ × Fin M) → ℂ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => schMap Pl Pr k (Z, w)
      map_add' := fun Z Z' => by
        funext i j
        simp only [schMap_apply, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r Z => by
        funext i j
        simp only [schMap_apply, Pi.smul_apply, Complex.real_smul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring }

lemma schLin_apply (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (w : Λ → ℂ)
    (Z : (Λ × Fin M) → (Λ × Fin M) → ℂ) : schLin Pl Pr k w Z = schMap Pl Pr k (Z, w) := rfl

lemma schMap_partial (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (w : Λ → ℂ) :
    (fun Z => schMap Pl Pr k (Z, w)) = ⇑(schLin Pl Pr k w) := rfl

/-- The first derivative in the direction `(V, 0)` is the value at `(V, w)`. -/
lemma fderiv_schMap (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ) (X V : (Λ × Fin M) → (Λ × Fin M) → ℂ)
    (w : Λ → ℂ) : fderiv ℝ (schMap Pl Pr k) (X, w) (V, 0) = schMap Pl Pr k (V, w) := by
  rw [← fderiv_partial_apply ((contDiff_schMap Pl Pr k (n := 1)).differentiable (by norm_num) _), schMap_partial,
    ContinuousLinearMap.fderiv, schLin_apply]

/-- The second derivative in the directions `(V, 0)`, `(V', 0)` vanishes. -/
lemma fderiv_fderiv_schMap (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (k : Fin 3 → ℕ)
    (X V V' : (Λ × Fin M) → (Λ × Fin M) → ℂ) (w : Λ → ℂ) :
    fderiv ℝ (fderiv ℝ (schMap Pl Pr k)) (X, w) (V, 0) (V', 0) = 0 := by
  rw [← fderiv_fderiv_partial_apply (contDiff_schMap Pl Pr k (n := 2)).contDiffAt, schMap_partial]
  have h : (fderiv ℝ ⇑(schLin Pl Pr k w)) = fun _ => schLin Pl Pr k w := by
    funext Y
    exact ContinuousLinearMap.fderiv _
  rw [h]
  simp

/-- The square roots of the weights `S Im g_{s₀}`, as complex numbers. -/
@[expose] noncomputable def sqrtW (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) : Λ → ℂ :=
  fun x => ((√(M4.weightField S g₀ x) : ℝ) : ℂ)

lemma continuous_sqrtW (S : Matrix Λ Λ ℝ) : Continuous (sqrtW S) := by
  refine continuous_pi fun x => Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp ?_)
  have h : (fun g₀ : Λ → ℂ => M4.weightField S g₀ x) = fun g₀ => ∑ y, S x y * (g₀ y).im := by
    funext g₀
    simp only [M4.weightField, Matrix.mulVec, dotProduct]
  rw [h]
  exact continuous_finsetSum _ fun y _ => continuous_const.mul (Complex.continuous_im.comp (continuous_apply y))

/-- The restricted weighted displaced matrix with `γ ≡ 1` is the inner map at `w = W^{1/2}`. -/
lemma weightedDisplaced_eq_schMap (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ)
    (k : Fin 3 → ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k Z * Pr = Matrix.of (schMap Pl Pr k (Matrix.of.symm Z, sqrtW S g₀)) := by
  simp only [M4.weightedDisplaced, orbDisplaceNorm, inv_one, Complex.ofReal_one, one_smul, schMap,
    Equiv.apply_symm_apply]
  rfl

/-- **The Schatten test of Lemma 8.18 is the squared Schatten norm of the inner map.** -/
lemma schatten_eq_sqSchatten (Pl Pr : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ)
    (k : Fin 3 → ℕ) (q : ℕ) :
    (fun Z : (Λ × Fin M) → (Λ × Fin M) → ℂ =>
      schattenNorm (2 * q) (Pl * M4.weightedDisplaced S g₀ (fun _ => 1) k (Matrix.of Z) * Pr) ^ 2) =
      QD.M2Schatten.sqSchatten q ∘ schLin Pl Pr k (sqrtW S g₀) := by
  funext Z
  simp only [Function.comp_apply, schLin_apply, QD.M2Schatten.sqSchatten, weightedDisplaced_eq_schMap,
    Equiv.symm_apply_apply]

end QD.Persist
