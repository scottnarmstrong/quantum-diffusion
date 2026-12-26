module

public import QD.Statements.M5.M5SumClaim
public import QD.Statements.Background.ExteriorPowerFormula
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Proof of `QD.M5SumClaim.Stmt` (`M5SumClaim`)

§9.5: `ς` is the largest product of leading singular values, so Horn's inequality gives
`ς(Z₁Z₂) ≤ ς(Z₁)ς(Z₂)`. A sum factors through `Z₁ ⊕ Z₂` by duplicating the input and adding the outputs; the outer maps have
norm `√2`, and `ς(Z₁ ⊕ Z₂) = ς(Z₁)ς(Z₂)`.
-/

public section

open scoped Matrix

namespace QD.M5SumClaim

section Basic

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

omit [DecidableEq m] in
lemma one_le_varsigma (Z : Matrix m n ℂ) : 1 ≤ varsigma Z :=
  Finset.prod_induction _ (fun x : ℝ => 1 ≤ x) (fun _ _ ha hb => one_le_mul_of_one_le_of_one_le ha hb) le_rfl
    fun _ _ => le_max_left _ _

/-- If `(MᴴM)² = 2 MᴴM`, then every singular value of `M` is at most `√2`. -/
lemma singularValues_le_sqrt_two (M : Matrix m n ℂ) (hM : (Mᴴ * M) * (Mᴴ * M) = (2 : ℂ) • (Mᴴ * M)) (j : ℕ) :
    (Matrix.toEuclideanLin M).singularValues j ≤ √2 := by
  by_cases hj : j < Module.finrank ℂ (EuclideanSpace ℂ n)
  swap
  · rw [LinearMap.singularValues_of_finrank_le _ (not_lt.1 hj)]
    positivity
  set T := Matrix.toEuclideanLin M with hT
  have hop : LinearMap.adjoint T ∘ₗ T = Matrix.toEuclideanLin (Mᴴ * M) := by
    rw [hT, Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2), ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  obtain ⟨v, hv⟩ := (T.hasEigenvalue_adjoint_comp_self_sq_singularValues hj).exists_hasEigenvector
  have h1 := hv.apply_eq_smul
  rw [hop] at h1
  have h2 : Matrix.toEuclideanLin ((Mᴴ * M) * (Mᴴ * M)) v =
      Matrix.toEuclideanLin (Mᴴ * M) (Matrix.toEuclideanLin (Mᴴ * M) v) := by
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul (q := 2)]
    rfl
  rw [hM, map_smul, LinearMap.smul_apply, h1, map_smul, h1, smul_smul, smul_smul] at h2
  have h3 := smul_left_injective ℂ hv.2 h2
  have h4 : 2 * T.singularValues j ^ 2 = T.singularValues j ^ 2 * T.singularValues j ^ 2 := by
    exact Complex.ofReal_inj.1 (by push_cast at h3 ⊢; linear_combination h3)
  apply Real.le_sqrt_of_sq_le
  nlinarith only [h4, sq_nonneg (T.singularValues j)]

lemma prod_singularValues_le_sqrt_two_pow (M : Matrix m n ℂ) (hM : (Mᴴ * M) * (Mᴴ * M) = (2 : ℂ) • (Mᴴ * M))
    (k : ℕ) : ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin M).singularValues j ≤ √2 ^ k := by
  refine (Finset.prod_le_prod₀ (s := Finset.range k) (g := fun _ => √2)
    (fun j _ => LinearMap.singularValues_nonneg _ j) fun j _ => singularValues_le_sqrt_two M hM j).trans_eq ?_
  rw [Finset.prod_const, Finset.card_range]

end Basic

section DirectSum

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma map_eigenvalues_fromBlocks [DecidableEq m] [DecidableEq n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : (Matrix.fromBlocks A 0 0 B).IsHermitian) :
    Finset.univ.val.map h.eigenvalues =
      Finset.univ.val.map hA.eigenvalues + Finset.univ.val.map hB.eigenvalues := by
  have key := h.roots_charpoly_eq_eigenvalues
  rw [Matrix.charpoly_fromBlocks_zero₁₂, Polynomial.roots_mul
    (mul_ne_zero A.charpoly_monic.ne_zero B.charpoly_monic.ne_zero), hA.roots_charpoly_eq_eigenvalues,
    hB.roots_charpoly_eq_eigenvalues] at key
  have := congrArg (Multiset.map Complex.re) key
  simpa [Multiset.map_add, Multiset.map_map, Function.comp_def] using this.symm

lemma varsigma_fromBlocks {m₂ n₂ : Type*} [Fintype m₂] [Fintype n₂] [DecidableEq n₂] (Z₁ : Matrix m n ℂ)
    (Z₂ : Matrix m₂ n₂ ℂ) : varsigma (Matrix.fromBlocks Z₁ 0 0 Z₂) = varsigma Z₁ * varsigma Z₂ := by
  classical
  have hgram : (Matrix.fromBlocks Z₁ 0 0 Z₂)ᴴ * Matrix.fromBlocks Z₁ 0 0 Z₂ =
      Matrix.fromBlocks (Z₁ᴴ * Z₁) 0 0 (Z₂ᴴ * Z₂) := by
    simp [Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply]
  have key : ∀ (C : Matrix (n ⊕ n₂) (n ⊕ n₂) ℂ) (hC : C.IsHermitian),
      C = Matrix.fromBlocks (Z₁ᴴ * Z₁) 0 0 (Z₂ᴴ * Z₂) →
      (Finset.univ.val.map hC.eigenvalues) =
        Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self Z₁).eigenvalues +
          Finset.univ.val.map (Matrix.isHermitian_conjTranspose_mul_self Z₂).eigenvalues := by
    rintro C hC rfl
    exact map_eigenvalues_fromBlocks _ _ hC
  have h := congrArg (fun s => (s.map fun x : ℝ => max 1 √x).prod)
    (key _ (Matrix.isHermitian_conjTranspose_mul_self (Matrix.fromBlocks Z₁ 0 0 Z₂)) hgram)
  simpa only [Multiset.map_add, Multiset.prod_add, Multiset.map_map, Function.comp_def, varsigma,
    Finset.prod_eq_multiset_prod] using h

end DirectSum

theorem proof : QD.ExteriorPowerFormula.Stmt → QD.M5SumClaim.Stmt := by
  intro hE
  constructor
  · intro m l n _ _ _ _ _ _ Z₁ Z₂
    obtain ⟨k, hk⟩ := ((hE m m n).2.2.2 (Z₁ * Z₂ : Matrix m n ℂ)).2
    rw [← hk]
    exact ((hE m l n).1 k Z₁ Z₂).trans <| mul_le_mul (((hE m m l).2.2.2 Z₁).1 k) (((hE l l n).2.2.2 Z₂).1 k)
      (Finset.prod_nonneg fun j _ => LinearMap.singularValues_nonneg _ j)
      (zero_le_one.trans (one_le_varsigma Z₁))
  · intro m n _ _ _ _ Z₁ Z₂
    set P : Matrix m (m ⊕ m) ℂ := Matrix.fromCols 1 1 with hP
    set D : Matrix (m ⊕ m) (n ⊕ n) ℂ := Matrix.fromBlocks Z₁ 0 0 Z₂ with hD
    set Q : Matrix (n ⊕ n) n ℂ := Matrix.fromRows 1 1 with hQ
    have hfac : Z₁ + Z₂ = P * D * Q := by
      simp [hP, hD, hQ, Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
    have hPP : P * Pᴴ = (2 : ℂ) • 1 := by
      simp [hP, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose, Matrix.fromCols_mul_fromRows, two_smul]
    have hQQ : Qᴴ * Q = (2 : ℂ) • 1 := by
      simp [hQ, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.fromCols_mul_fromRows, two_smul]
    have hP2 : (Pᴴ * P) * (Pᴴ * P) = (2 : ℂ) • (Pᴴ * P) := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc P, hPP, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]
    have hQ2 : (Qᴴ * Q) * (Qᴴ * Q) = (2 : ℂ) • (Qᴴ * Q) := by
      conv_lhs => arg 1; rw [hQQ]
      rw [Matrix.smul_mul, Matrix.one_mul]
    obtain ⟨k, hk⟩ := ((hE m m n).2.2.2 (Z₁ + Z₂)).2
    have hkq : k ≤ min (Fintype.card m) (Fintype.card n) := by
      by_contra hlt
      have h0 : ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin (Z₁ + Z₂)).singularValues j = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_range.2 (not_le.1 hlt)) ?_
        rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range]
        refine le_min ?_ ?_
        · exact (Submodule.finrank_le _).trans_eq finrank_euclideanSpace
        · exact (LinearMap.finrank_range_le _).trans_eq finrank_euclideanSpace
      rw [h0] at hk
      exact absurd (one_le_varsigma (Z₁ + Z₂)) (by rw [← hk]; norm_num)
    have hD' : ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin D).singularValues j ≤ varsigma Z₁ * varsigma Z₂ :=
      (((hE (m ⊕ m) (m ⊕ m) (n ⊕ n)).2.2.2 D).1 k).trans_eq (varsigma_fromBlocks Z₁ Z₂)
    have hP' := prod_singularValues_le_sqrt_two_pow P hP2 k
    have hQ' := prod_singularValues_le_sqrt_two_pow Q hQ2 k
    have hnn : ∀ {a b : Type} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b] (A : Matrix a b ℂ),
        0 ≤ ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin A).singularValues j := fun A =>
      Finset.prod_nonneg fun j _ => LinearMap.singularValues_nonneg _ j
    have hς : 0 ≤ varsigma Z₁ * varsigma Z₂ :=
      mul_nonneg (zero_le_one.trans (one_le_varsigma Z₁)) (zero_le_one.trans (one_le_varsigma Z₂))
    calc varsigma (Z₁ + Z₂)
        = ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin (P * D * Q)).singularValues j := by rw [← hk, hfac]
      _ ≤ (∏ j ∈ Finset.range k, (Matrix.toEuclideanLin (P * D)).singularValues j) *
            ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Q).singularValues j := (hE m (n ⊕ n) n).1 k _ _
      _ ≤ ((∏ j ∈ Finset.range k, (Matrix.toEuclideanLin P).singularValues j) *
            ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin D).singularValues j) *
            ∏ j ∈ Finset.range k, (Matrix.toEuclideanLin Q).singularValues j :=
          mul_le_mul_of_nonneg_right ((hE m (m ⊕ m) (n ⊕ n)).1 k _ _) (hnn Q)
      _ ≤ (√2 ^ k * (varsigma Z₁ * varsigma Z₂)) * √2 ^ k :=
          mul_le_mul (mul_le_mul hP' hD' (hnn D) (by positivity)) hQ' (hnn Q) (mul_nonneg (by positivity) hς)
      _ = 2 ^ k * (varsigma Z₁ * varsigma Z₂) := by
          rw [mul_right_comm, ← mul_pow, Real.mul_self_sqrt (by norm_num)]
      _ ≤ 2 ^ min (Fintype.card m) (Fintype.card n) * (varsigma Z₁ * varsigma Z₂) :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hkq) hς
      _ = 2 ^ min (Fintype.card m) (Fintype.card n) * varsigma Z₁ * varsigma Z₂ := (mul_assoc _ _ _).symm

end QD.M5SumClaim
