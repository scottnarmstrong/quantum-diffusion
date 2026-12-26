module

public import QD.Proofs.ExteriorPowerFormula.Gram
public import QD.Lib.SingularEig
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Finset.Sort

/-!
# The eigenvalues of `Zᴴ Z`, the singular values of `Z`, and the sums of squared minors of `Z M`

`eig Z` are the eigenvalues of `Zᴴ Z` (indexed by the columns), `evec Z` a unitary matrix of eigenvectors. Mathlib's
`eigenvalues₀` of `Zᴴ Z` are the squares of the singular values of `toEuclideanLin Z`; the product of `eig Z` over any `k`
distinct indices is at most `∏_{j<k} s_j²`. Then `gramSum (Z M) = ∑_f ∏_i eig Z (f i) |det (evec Zᴴ M)_{f,·}|²`, which gives
`gramSum (Z M) ≤ (∏_{j<k} s_j)² gramSum M`, with equality `k! (∏_{j<k} s_j)²` at the leading eigenvectors.
-/

public section

open scoped Matrix ComplexConjugate
open Module QD.Lib.SingularEig

namespace QD.ExteriorPowerFormula

variable {l m : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m] {k : ℕ}

/-- The eigenvalues of `Zᴴ Z`, indexed by the columns of `Z`. -/
noncomputable abbrev eig (Z : Matrix l m ℂ) : m → ℝ :=
  (Matrix.isHermitian_conjTranspose_mul_self Z).eigenvalues

/-- A unitary matrix whose columns are eigenvectors of `Zᴴ Z`. -/
noncomputable abbrev evec (Z : Matrix l m ℂ) : Matrix m m ℂ :=
  ((Matrix.isHermitian_conjTranspose_mul_self Z).eigenvectorUnitary : Matrix m m ℂ)

/-- The product of the `k` leading singular values. -/
noncomputable abbrev svProd (Z : Matrix l m ℂ) (k : ℕ) : ℝ :=
  ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j

/-- The order of the eigenvalues: `Fin (card m) ≃ m`. -/
noncomputable abbrev eigEquiv (m : Type) [Fintype m] : Fin (Fintype.card m) ≃ m :=
  Fintype.equivOfCardEq (Fintype.card_fin _)

omit [DecidableEq l] in
lemma eig_nonneg (Z : Matrix l m ℂ) (i : m) : 0 ≤ eig Z i :=
  Matrix.eigenvalues_conjTranspose_mul_self_nonneg Z i

omit [DecidableEq l] in
lemma svProd_nonneg (Z : Matrix l m ℂ) (k : ℕ) : 0 ≤ svProd Z k :=
  Finset.prod_nonneg fun j _ => LinearMap.singularValues_nonneg _ j

omit [DecidableEq l] in
lemma svProd_eq_zero (Z : Matrix l m ℂ) {k : ℕ} (hk : Fintype.card m < k) : svProd Z k = 0 := by
  refine Finset.prod_eq_zero (i := Fintype.card m) (Finset.mem_range.2 hk) ?_
  exact LinearMap.singularValues_of_finrank_le _ (by rw [finrank_euclideanSpace])

lemma eig_eigEquiv (Z : Matrix l m ℂ) (j : Fin (Fintype.card m)) :
    eig Z (eigEquiv m j) = (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  rw [← eigenvalues₀_eq_sq]
  simp [Matrix.IsHermitian.eigenvalues]

omit [DecidableEq l] in
lemma star_evec_mul_evec (Z : Matrix l m ℂ) : star (evec Z) * evec Z = 1 :=
  Unitary.coe_star_mul_self _

omit [DecidableEq l] in
lemma evec_mul_star_evec (Z : Matrix l m ℂ) : evec Z * star (evec Z) = 1 :=
  Unitary.coe_mul_star_self _

omit [DecidableEq l] in
lemma star_evec_mul_gram_mul_evec (Z : Matrix l m ℂ) :
    star (evec Z) * (Zᴴ * Z) * evec Z = Matrix.diagonal (fun i => (eig Z i : ℂ)) := by
  have h := (Matrix.isHermitian_conjTranspose_mul_self Z).conjStarAlgAut_star_eigenvectorUnitary
  simpa [Function.comp_def] using h

omit [DecidableEq l] in
lemma gram_eq_evec (Z : Matrix l m ℂ) :
    Zᴴ * Z = evec Z * Matrix.diagonal (fun i => (eig Z i : ℂ)) * star (evec Z) := by
  rw [← star_evec_mul_gram_mul_evec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, evec_mul_star_evec, Matrix.one_mul,
    Matrix.mul_assoc, evec_mul_star_evec, Matrix.mul_one]

/-- `i ≤ o i` for an order embedding `o : Fin k ↪o Fin N`. -/
lemma le_orderEmbedding {N : ℕ} (o : OrderEmbedding (Fin k) (Fin N)) (i : Fin k) : (i : ℕ) ≤ (o i : ℕ) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 : o ⟨n, by omega⟩ < o ⟨n + 1, hi⟩ := o.strictMono (Fin.mk_lt_mk.2 (by omega))
    rw [Fin.lt_def] at h2
    simp only at h1 ⊢
    omega

/-- The product of the eigenvalues of `Zᴴ Z` at `k` distinct indices is at most `∏_{j<k} s_j²`. -/
lemma prod_eig_le (Z : Matrix l m ℂ) (f : Fin k ↪ m) :
    ∏ i, eig Z (f i) ≤ ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Z).singularValues j ^ 2 := by
  set hP := Matrix.isHermitian_conjTranspose_mul_self Z
  set h : Fin k ↪ Fin (Fintype.card m) := f.trans (eigEquiv m).symm.toEmbedding
  have hkN : k ≤ Fintype.card m := by simpa using Fintype.card_le_of_embedding h
  have h1 : ∏ i, eig Z (f i) = ∏ x ∈ Finset.univ.map h, hP.eigenvalues₀ x := by
    rw [Finset.prod_map]
    rfl
  set S := Finset.univ.map h
  have hS : S.card = k := by simp [S]
  set o := S.orderEmbOfFin hS
  have h2 : ∏ x ∈ S, hP.eigenvalues₀ x = ∏ i, hP.eigenvalues₀ (o i) := by
    conv_lhs => rw [← Finset.map_orderEmbOfFin_univ S hS]
    rw [Finset.prod_map]
    rfl
  rw [h1, h2, ← Fin.prod_univ_eq_prod_range (fun j => (Matrix.toEuclideanLin Z).singularValues j ^ 2) k]
  refine Finset.prod_le_prod₀ (fun i _ => ?_) (fun i _ => ?_)
  · rw [eigenvalues₀_eq_sq]
    positivity
  · have hi : (i : ℕ) < Fintype.card m := by omega
    rw [show (Matrix.toEuclideanLin Z).singularValues (i : ℕ) ^ 2 = hP.eigenvalues₀ ⟨i, hi⟩ from
      (eigenvalues₀_eq_sq Z ⟨i, hi⟩).symm]
    exact hP.eigenvalues₀_antitone (Fin.mk_le_mk.2 (le_orderEmbedding o i) |>.trans_eq rfl)

end QD.ExteriorPowerFormula
