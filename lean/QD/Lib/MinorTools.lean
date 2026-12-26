module

public import QD.Defs.M5.Linear
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Library: Jacobi's identity for principal minors, monotonicity of the determinant, the positive part off an invariant
isometry, and the coefficient of a matching monomial in a generic minor

proof of Proposition 9.9: used by Proposition 9.1 and Proposition 9.9.
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

namespace QD.Lib.MinorTools

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The determinant is monotone on positive semidefinite matrices. -/
lemma det_mono {X Y : Matrix n n ℂ} (hY : Y.PosSemidef) (h : (X - Y).PosSemidef) : Y.det.re ≤ X.det.re := by
  have hX : X.PosSemidef := by
    have := h.add hY
    rwa [sub_add_cancel] at this
  by_cases h0 : Y.det = 0
  · rw [h0]
    exact (Complex.nonneg_iff.1 hX.det_nonneg).1
  have hYd : Y.PosDef := hY.posDef_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 h0))
  obtain ⟨S, hS, hSY⟩ : ∃ S : Matrix n n ℂ, IsUnit S ∧ Y = Sᴴ * S := by
    obtain ⟨S, hS, e⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hYd.isStrictlyPositive
    exact ⟨S, hS, e⟩
  have hSd : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det _).1 hS
  set T := S⁻¹ with hT
  have hST : S * T = 1 := Matrix.mul_nonsing_inv _ hSd
  set Z := Tᴴ * (X - Y) * T with hZ
  have hZp : Z.PosSemidef := h.conjTranspose_mul_mul_same T
  have hXZ : X = Sᴴ * (1 + Z) * S := by
    have h1 : Sᴴ * Tᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul]
      have : T * S = 1 := Matrix.nonsing_inv_mul _ hSd
      rw [this, Matrix.conjTranspose_one]
    have h2 : T * S = 1 := Matrix.nonsing_inv_mul _ hSd
    have h3 : Sᴴ * Z * S = X - Y := by
      calc Sᴴ * Z * S = (Sᴴ * Tᴴ) * (X - Y) * (T * S) := by simp only [hZ, Matrix.mul_assoc]
        _ = X - Y := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.mul_add, Matrix.add_mul, h3, Matrix.mul_one, ← hSY, add_sub_cancel]
  have h1Z : 1 ≤ (1 + Z).det.re := by
    have hZZ : Z = (hZp.isHermitian.eigenvectorUnitary : Matrix n n ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ hZp.isHermitian.eigenvalues) *
        (hZp.isHermitian.eigenvectorUnitary : Matrix n n ℂ)ᴴ := hZp.isHermitian.spectral_theorem
    set U := hZp.isHermitian.eigenvectorUnitary with hU
    have e1 : 1 + Z = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
        (1 + Matrix.diagonal (RCLike.ofReal ∘ hZp.isHermitian.eigenvalues)) := by
      rw [map_add, map_one, ← hZp.isHermitian.spectral_theorem]
    have e2 : (1 + Z).det = ((∏ i, (1 + hZp.isHermitian.eigenvalues i) : ℝ) : ℂ) := by
      rw [e1, Unitary.conjStarAlgAut_apply, Matrix.det_mul_right_comm, (Matrix.mem_unitaryGroup_iff.1 U.2),
        Matrix.one_mul, ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.det_diagonal, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun i _ => by
        rw [Complex.ofReal_add, Complex.ofReal_one]
        rfl
    rw [e2, Complex.ofReal_re]
    exact Finset.one_le_prod₀ fun i _ => le_add_of_nonneg_right (hZp.eigenvalues_nonneg i)
  have hdet : X.det = Y.det * (1 + Z).det := by
    rw [hXZ, hSY]
    simp only [Matrix.det_mul]
    ring
  have hYre := Complex.nonneg_iff.1 hY.det_nonneg
  rw [hdet, Complex.mul_re, ← hYre.2, zero_mul, sub_zero]
  exact le_mul_of_one_le_right hYre.1 h1Z

/-- The part of a positive matrix left after removing an invariant isometry is positive. -/
lemma posSemidef_sub_frame {q : Type*} [Fintype q] [DecidableEq q] {A : Matrix n n ℂ} (hA : A.PosSemidef)
    (U : Matrix n q ℂ) (d : q → ℝ) (hU : Uᴴ * U = 1) (h : A * U = U * Matrix.diagonal fun j => (d j : ℂ)) :
    (A - U * Matrix.diagonal (fun j => (d j : ℂ)) * Uᴴ).PosSemidef := by
  set D : Matrix q q ℂ := Matrix.diagonal fun j => (d j : ℂ) with hD
  have hDh : Dᴴ = D := by
    rw [hD, Matrix.diagonal_conjTranspose]
    congr 1
    funext j
    exact Complex.conj_ofReal _
  have h' : Uᴴ * A = D * Uᴴ := by
    have := congrArg Matrix.conjTranspose h
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.isHermitian.eq, hDh] at this
  have e : A - U * D * Uᴴ = (1 - U * Uᴴ)ᴴ * A * (1 - U * Uᴴ) := by
    have h1 : (1 - U * Uᴴ)ᴴ = 1 - U * Uᴴ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
    have h2 : A * (U * Uᴴ) = U * D * Uᴴ := by rw [← Matrix.mul_assoc, h]
    have h3 : U * Uᴴ * A = U * D * Uᴴ := by rw [Matrix.mul_assoc, h', ← Matrix.mul_assoc]
    have h4 : U * Uᴴ * (U * D * Uᴴ) = U * D * Uᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    rw [h1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, h2, h3]
    have h5 : U * D * Uᴴ * U * Uᴴ = U * D * Uᴴ := by
      rw [Matrix.mul_assoc (U * D), hU, Matrix.mul_one]
    rw [← Matrix.mul_assoc (U * D * Uᴴ), h5, sub_self, sub_zero]
  rw [e]
  exact hA.conjTranspose_mul_mul_same _

section
variable {α : Type} [Fintype α] [DecidableEq α]

/-- Jacobi's complementary minor identity, for a principal minor. -/
lemma jacobi {N P : Matrix α α ℂ} (h : N * P = 1) (I : Finset α) :
    (compress N I).det = N.det * (compress P Iᶜ).det := by
  set e : {a // a ∈ I} ⊕ {a // a ∈ Iᶜ} ≃ α :=
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun a => Finset.mem_compl)).trans
      (Equiv.sumCompl fun a => a ∈ I) with he
  set N' := N.submatrix e e with hN
  set P' := P.submatrix e e with hP
  have h1 : N' * P' = 1 := by
    rw [hN, hP, Matrix.submatrix_mul_equiv, h, Matrix.submatrix_one_equiv]
  rw [← Matrix.fromBlocks_toBlocks N', ← Matrix.fromBlocks_toBlocks P', Matrix.fromBlocks_multiply,
    ← Matrix.fromBlocks_one, Matrix.fromBlocks_inj] at h1
  obtain ⟨_, h12, _, h22⟩ := h1
  have h2 : N' * Matrix.fromBlocks 1 P'.toBlocks₁₂ 0 P'.toBlocks₂₂ =
      Matrix.fromBlocks N'.toBlocks₁₁ 0 N'.toBlocks₂₁ 1 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks N']
    rw [Matrix.fromBlocks_multiply, h12, h22]
    simp
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one,
    one_mul, mul_one, hN, Matrix.det_submatrix_equiv_self] at h3
  exact h3.symm

omit [Fintype α] in
/-- The coefficient of one matching monomial in a generic minor. -/
lemma coeff_generic {q : ℕ} (c : Fin q ↪ α) (g0 : Fin q → α) (f : Fin q ↪ α) :
    (((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix f c).det).coeff
        (∑ i, Finsupp.single (g0 i, c i) 1) =
      ∑ π : Equiv.Perm (Fin q), if (fun i => f (π i)) = g0 then ((Equiv.Perm.sign π : ℤ) : ℂ) else 0 := by
  rw [Matrix.det_apply', MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  have h1 : (∏ i, ((Matrix.of fun a b => (MvPolynomial.X (a, b) : MvPolynomial (α × α) ℂ)).submatrix f c) (π i) i) =
      MvPolynomial.monomial (∑ i, Finsupp.single (f (π i), c i) 1) 1 := by
    rw [MvPolynomial.monomial_sum_one]
    rfl
  have h2 : ((Equiv.Perm.sign π : ℤ) : MvPolynomial (α × α) ℂ) = MvPolynomial.C ((Equiv.Perm.sign π : ℤ) : ℂ) :=
    (map_intCast (MvPolynomial.C : ℂ →+* MvPolynomial (α × α) ℂ) _).symm
  rw [h1, h2, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial]
  have h3 : (∑ i, Finsupp.single (f (π i), c i) 1 = ∑ i, Finsupp.single (g0 i, c i) (1 : ℕ)) ↔
      (fun i => f (π i)) = g0 := by
    constructor
    · intro h
      funext i0
      have h4 := congrArg (fun m : α × α →₀ ℕ => m (f (π i0), c i0)) h
      simp only [Finsupp.finsetSum_apply] at h4
      have h5 : (Finsupp.single (f (π i0), c i0) 1 : α × α →₀ ℕ) (f (π i0), c i0) ≤
          ∑ i, (Finsupp.single (f (π i), c i) 1 : α × α →₀ ℕ) (f (π i0), c i0) :=
        Finset.single_le_sum (f := fun i => (Finsupp.single (f (π i), c i) 1 : α × α →₀ ℕ) (f (π i0), c i0))
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
      rw [Finsupp.single_eq_same, h4] at h5
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 h5)
      rw [Finsupp.single_apply_ne_zero] at hi
      obtain ⟨hi1, _⟩ := hi
      simp only [Prod.mk.injEq] at hi1
      have h6 : i0 = i := c.injective hi1.2
      rw [hi1.1, h6]
    · intro h
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun h i]
  simp only [h3, mul_ite, mul_one, mul_zero]

end

end QD.Lib.MinorTools
