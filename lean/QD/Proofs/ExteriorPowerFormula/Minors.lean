module

public import QD.Proofs.ExteriorPowerFormula.Spectral
public import QD.Defs.M5.Linear

/-!
# Squared minors of `Z M` and of `Z`, bounded by the leading singular values

* `gramSum (Z M) = ∑_f ∏_i eig Z (f i) |det (evec Zᴴ M)_{f,·}|²`, hence `gramSum (Z M) ≤ (∏_{j<k} s_j)² gramSum M`;
* equality `gramSum (Z V) = k! (∏_{j<k} s_j)²` for the isometry `V` of the `k` leading eigenvectors of `Zᴴ Z`;
* `∑_{f,g} |det Z_{f,g}|² = k! ∑_f ∏_i eig Z (f i) ≥ (k!)² (∏_{j<k} s_j)²`;
* `ς(Z) = ∏_{j < card} max(1, s_j)`.
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.ExteriorPowerFormula

variable {l m : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] {k : ℕ}

/-- The sum of the squared minors of `Z M`, in the eigenbasis of `Zᴴ Z`. -/
lemma gramSum_mul_eq (hCB : QD.CauchyBinet.Stmt) (Z : Matrix l m ℂ) (M : Matrix m (Fin k) ℂ) :
    gramSum (Z * M) =
      ∑ f : Fin k ↪ m, (∏ i, eig Z (f i)) * ‖((star (evec Z) * M).submatrix f id).det‖ ^ 2 := by
  have hD : (Matrix.diagonal (fun i => ((√(eig Z i) : ℝ) : ℂ)))ᴴ * Matrix.diagonal (fun i => ((√(eig Z i) : ℝ) : ℂ)) =
      Matrix.diagonal (fun i => (eig Z i : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (eig_nonneg Z i)]
  have hG : (Z * M)ᴴ * (Z * M) =
      (Matrix.diagonal (fun i => ((√(eig Z i) : ℝ) : ℂ)) * (star (evec Z) * M))ᴴ *
        (Matrix.diagonal (fun i => ((√(eig Z i) : ℝ) : ℂ)) * (star (evec Z) * M)) := by
    calc (Z * M)ᴴ * (Z * M) = Mᴴ * (Zᴴ * Z) * M := by
          simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Mᴴ * (evec Z * ((Matrix.diagonal (fun i => ((√(eig Z i) : ℝ) : ℂ)))ᴴ *
            Matrix.diagonal (fun i => ((√(eig Z i) : ℝ) : ℂ))) * star (evec Z)) * M := by
          rw [hD, ← gram_eq_evec]
      _ = _ := by
          simp only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose,
            Matrix.mul_assoc]
  rw [gramSum_eq_of_gram hCB hG, gramSum_diagonal_mul]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (eig_nonneg Z _)]

/-- `gramSum (Z M) ≤ (∏_{j<k} s_j(Z))² gramSum M`. -/
lemma gramSum_mul_le (hCB : QD.CauchyBinet.Stmt) (Z : Matrix l m ℂ) (M : Matrix m (Fin k) ℂ) :
    gramSum (Z * M) ≤ svProd Z k ^ 2 * gramSum M := by
  have hM : gramSum (star (evec Z) * M) = gramSum M := by
    refine gramSum_eq_of_gram hCB ?_
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (star (evec Z))ᴴ,
      ← Matrix.star_eq_conjTranspose, star_star, evec_mul_star_evec, Matrix.one_mul]
  rw [gramSum_mul_eq hCB, ← hM, gramSum_def, Finset.mul_sum, svProd, ← Finset.prod_pow]
  exact Finset.sum_le_sum fun f _ => mul_le_mul_of_nonneg_right (prod_eig_le Z f) (by positivity)

/-- The indices of the `k` largest eigenvalues of `Zᴴ Z`. -/
noncomputable def topEmb (m : Type) [Fintype m] (hk : k ≤ Fintype.card m) : Fin k ↪ m :=
  (Fin.castLEEmb hk).trans (eigEquiv m).toEmbedding

lemma prod_eig_topEmb (Z : Matrix l m ℂ) (hk : k ≤ Fintype.card m) :
    ∏ i, eig Z (topEmb m hk i) = svProd Z k ^ 2 := by
  rw [svProd, ← Finset.prod_pow,
    ← Fin.prod_univ_eq_prod_range (fun j => (Matrix.toEuclideanLin Z).singularValues j ^ 2) k]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := eig_eigEquiv Z (Fin.castLE hk i)
  simpa [topEmb] using h

omit [DecidableEq m] in
lemma conjTranspose_submatrix_mul_mul {o : Type} (A X : Matrix m m ℂ) (e : o → m) :
    (A.submatrix id e)ᴴ * X * A.submatrix id e = (Aᴴ * X * A).submatrix e e := by
  ext i j
  simp [Matrix.mul_apply]

omit [DecidableEq l] in
lemma isometry_submatrix (Z : Matrix l m ℂ) (e : Fin k ↪ m) :
    ((evec Z).submatrix id e)ᴴ * (evec Z).submatrix id e = 1 := by
  have h := conjTranspose_submatrix_mul_mul (evec Z) 1 e
  rw [Matrix.mul_one, Matrix.mul_one] at h
  rw [h, ← Matrix.star_eq_conjTranspose, star_evec_mul_evec, Matrix.submatrix_one_embedding]

/-- The leading eigenvectors of `Zᴴ Z` attain `gramSum (Z V) = k! (∏_{j<k} s_j)²`. -/
lemma exists_isometry_gramSum_eq (hCB : QD.CauchyBinet.Stmt) (Z : Matrix l m ℂ) (hk : k ≤ Fintype.card m) :
    ∃ V : Matrix m (Fin k) ℂ, Vᴴ * V = 1 ∧ gramSum (Z * V) = k.factorial * svProd Z k ^ 2 := by
  refine ⟨(evec Z).submatrix id (topEmb m hk), isometry_submatrix Z _, ?_⟩
  have h1 : (Z * (evec Z).submatrix id (topEmb m hk))ᴴ * (Z * (evec Z).submatrix id (topEmb m hk)) =
      Matrix.diagonal (fun i => ((eig Z (topEmb m hk i) : ℝ) : ℂ)) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Zᴴ, ← Matrix.mul_assoc,
      conjTranspose_submatrix_mul_mul, ← Matrix.star_eq_conjTranspose, star_evec_mul_gram_mul_evec,
      Matrix.submatrix_diagonal_embedding]
    rfl
  have h2 : (gramSum (Z * (evec Z).submatrix id (topEmb m hk)) : ℂ) = ((k.factorial * svProd Z k ^ 2 : ℝ) : ℂ) := by
    rw [gramSum_coe hCB, h1, Matrix.det_diagonal, ← prod_eig_topEmb Z hk]
    push_cast
    rfl
  exact_mod_cast h2

/-- `∑_{f,g} |det Z_{f,g}|² = k! ∑_f ∏_i eig Z (f i)`. -/
lemma sum_sum_norm_det_sq (hCB : QD.CauchyBinet.Stmt) (Z : Matrix l m ℂ) :
    ∑ f : Fin k ↪ l, ∑ g : Fin k ↪ m, ‖(Z.submatrix f g).det‖ ^ 2 =
      k.factorial * ∑ f : Fin k ↪ m, ∏ i, eig Z (f i) := by
  rw [Finset.sum_comm]
  have hg : ∀ g : Fin k ↪ m, ∑ f : Fin k ↪ l, ‖(Z.submatrix f g).det‖ ^ 2 =
      ∑ f' : Fin k ↪ m, (∏ i, eig Z (f' i)) * ‖((evec Z).submatrix g f').det‖ ^ 2 := by
    intro g
    have h1 : Z * (1 : Matrix m m ℂ).submatrix id g = Z.submatrix id g := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    have h2 := gramSum_mul_eq hCB Z ((1 : Matrix m m ℂ).submatrix id g)
    rw [h1, gramSum_def] at h2
    rw [show ∑ f : Fin k ↪ l, ‖(Z.submatrix f g).det‖ ^ 2 =
      ∑ f : Fin k ↪ l, ‖((Z.submatrix id g).submatrix f id).det‖ ^ 2 from rfl, h2]
    refine Finset.sum_congr rfl fun f' _ => ?_
    have h3 : (star (evec Z) * (1 : Matrix m m ℂ).submatrix id g).submatrix f' id =
        ((evec Z).submatrix g f')ᴴ := by
      ext i j
      simp [Matrix.mul_apply, Matrix.one_apply]
    rw [h3, Matrix.det_conjTranspose, norm_star]
  simp only [hg]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun f' _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  have h := gramSum_of_isometry hCB (isometry_submatrix Z f')
  rw [gramSum_def] at h
  exact h

/-- `∑_f ∏_i eig Z (f i) ≥ k! (∏_{j<k} s_j)²`: the orderings of the `k` leading indices. -/
lemma factorial_mul_le_sum_prod_eig (Z : Matrix l m ℂ) (hk : k ≤ Fintype.card m) :
    (k.factorial : ℝ) * svProd Z k ^ 2 ≤ ∑ f : Fin k ↪ m, ∏ i, eig Z (f i) := by
  let φ : Equiv.Perm (Fin k) ↪ (Fin k ↪ m) :=
    ⟨fun σ => σ.toEmbedding.trans (topEmb m hk), fun σ τ h => Equiv.ext fun i => (topEmb m hk).injective (congrArg (fun f : Fin k ↪ m => f i) h)⟩
  have hφ : ∀ σ : Equiv.Perm (Fin k), ∏ i, eig Z (φ σ i) = svProd Z k ^ 2 := fun σ => by
    rw [← prod_eig_topEmb Z hk]
    exact Equiv.prod_comp σ (fun i => eig Z (topEmb m hk i))
  calc (k.factorial : ℝ) * svProd Z k ^ 2 = ∑ σ : Equiv.Perm (Fin k), ∏ i, eig Z (φ σ i) := by
        simp [hφ, Fintype.card_perm]
    _ = ∑ f ∈ Finset.univ.map φ, ∏ i, eig Z (f i) := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun f _ _ => Finset.prod_nonneg fun i _ => eig_nonneg Z _

/-- `ς(Z) = ∏_{j < card} max(1, s_j(Z))`. -/
lemma varsigma_eq (Z : Matrix l m ℂ) :
    varsigma Z = ∏ j ∈ Finset.range (Fintype.card m), max 1 ((Matrix.toEuclideanLin Z).singularValues j) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j => max 1 ((Matrix.toEuclideanLin Z).singularValues j)), varsigma,
    ← Equiv.prod_comp (eigEquiv m)]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [show (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues (eigEquiv m j) = eig Z (eigEquiv m j) from rfl,
    eig_eigEquiv, Real.sqrt_sq (LinearMap.singularValues_nonneg _ _)]

end QD.ExteriorPowerFormula
