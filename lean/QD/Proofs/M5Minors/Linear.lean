module

public import QD.Statements.M5.M5SumClaim
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import QD.Lib.DetBounds
public import QD.Lib.VarsigmaCont
public import QD.Lib.MinorTools

/-!
# Linear algebra for Proposition 9.1: `ς`, determinants and positivity
-/

@[expose] public section

open scoped Matrix ComplexOrder MatrixOrder

open QD.Lib.DetBounds QD.Lib.VarsigmaCont QD.Lib.MinorTools

namespace QD.M5Minors

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- The factor of `ς` attached to an eigenvalue of `ZᴴZ`. -/
noncomputable def vf (x : ℂ) : ℝ := max 1 √x.re

lemma roots_prod_sub {ι : Type*} [Fintype ι] (g : ι → ℂ) :
    (∏ i, (Polynomial.X - Polynomial.C (g i))).roots = Finset.univ.val.map g := by
  rw [Finset.prod_eq_multiset_prod, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map g),
    Multiset.map_map]
  rfl

omit [DecidableEq m] in
lemma vs_eq_roots (Z : Matrix m n ℂ) : varsigma Z = ((Zᴴ * Z).charpoly.roots.map vf).prod := by
  rw [(Matrix.isHermitian_conjTranspose_mul_self Z).roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

omit [DecidableEq m] in
lemma vs_neg (Z : Matrix m n ℂ) : varsigma (-Z) = varsigma Z := by
  rw [vs_eq_roots, vs_eq_roots, Matrix.conjTranspose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

lemma vs_conjTranspose (Z : Matrix m n ℂ) : varsigma Zᴴ = varsigma Z := by
  have h := congrArg (fun p : Polynomial ℂ => (p.roots.map vf).prod) (Matrix.charpoly_mul_comm' Z Zᴴ)
  have h0 : vf 0 = 1 := by simp [vf]
  have key : ∀ (k : ℕ) (p : Polynomial ℂ), p ≠ 0 →
      ((Polynomial.X ^ k * p).roots.map vf).prod = (p.roots.map vf).prod := by
    intro k p hp
    rw [Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ Polynomial.X_ne_zero) hp), Polynomial.roots_X_pow,
      Multiset.map_add, Multiset.prod_add, Multiset.nsmul_singleton, Multiset.map_replicate, h0,
      Multiset.prod_replicate, one_pow, one_mul]
  rw [key _ _ (Matrix.charpoly_monic _).ne_zero, key _ _ (Matrix.charpoly_monic _).ne_zero] at h
  rw [vs_eq_roots, vs_eq_roots, Matrix.conjTranspose_conjTranspose, h]

omit [DecidableEq m] in
lemma vs_reindex {m' n' : Type*} [Fintype m'] [Fintype n'] [DecidableEq m'] [DecidableEq n'] (Z : Matrix m n ℂ)
    (e : m' ≃ m) (f : n' ≃ n) : varsigma (Z.submatrix e f) = varsigma Z := by
  have h : (Z.submatrix e f)ᴴ * Z.submatrix e f = (Zᴴ * Z).submatrix f f := by
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv]
  rw [vs_eq_roots, vs_eq_roots, h]
  have h2 : (Zᴴ * Z).submatrix f f = Matrix.reindex f.symm f.symm (Zᴴ * Z) := rfl
  rw [h2, Matrix.charpoly_reindex]

/-- Products over the eigenvalues can be computed in any unitary diagonalization. -/
lemma prod_eigenvalues_conj {A V : Matrix n n ℂ} (hA : A.IsHermitian) (d : n → ℝ) (hV : Vᴴ * V = 1)
    (h : A = V * Matrix.diagonal (fun i => (d i : ℂ)) * Vᴴ) (f : ℝ → ℝ) :
    ∏ i, f (hA.eigenvalues i) = ∏ i, f (d i) := by
  have hc : A.charpoly = (Matrix.diagonal fun i => (d i : ℂ)).charpoly := by
    rw [h, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have h1 := hA.roots_charpoly_eq_eigenvalues
  rw [hc, Matrix.charpoly_diagonal, roots_prod_sub] at h1
  have h2 := congrArg (fun s : Multiset ℂ => (s.map fun x => f x.re).prod) h1
  simp only [Multiset.map_map] at h2
  exact h2.symm

/-- A continuous substitute for `ς`. -/
noncomputable def dlt (Z : Matrix m n ℂ) : ℝ := √(1 + Zᴴ * Z).det.re

omit [DecidableEq m] in
lemma det_one_add (Z : Matrix m n ℂ) : (1 + Zᴴ * Z).det = ((∏ i, (1 + sq Z i) : ℝ) : ℂ) := by
  have hA := Matrix.isHermitian_conjTranspose_mul_self Z
  set U := hA.eigenvectorUnitary with hU
  have h1 : 1 + Zᴴ * Z = Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) U
      (Matrix.diagonal fun i => ((1 + sq Z i : ℝ) : ℂ)) := by
    have e : (Matrix.diagonal fun i => ((1 + sq Z i : ℝ) : ℂ)) =
        1 + Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) := by
      rw [← Matrix.diagonal_one, Matrix.diagonal_add]
      congr 1
      funext i
      exact (Complex.ofReal_add _ _).trans (by rw [Complex.ofReal_one]; rfl)
    rw [e, map_add, map_one, ← hA.spectral_theorem]
  rw [h1, Unitary.conjStarAlgAut_apply, Matrix.det_mul_right_comm,
    (Matrix.mem_unitaryGroup_iff.1 U.2), Matrix.one_mul, Matrix.det_diagonal, Complex.ofReal_prod]

omit [DecidableEq m] in
lemma dlt_eq (Z : Matrix m n ℂ) : dlt Z = √(∏ i, (1 + sq Z i)) := by
  rw [dlt, det_one_add, Complex.ofReal_re]

omit [DecidableEq m] in
lemma vs_le_dlt (Z : Matrix m n ℂ) : varsigma Z ≤ dlt Z := by
  rw [dlt_eq]
  refine Real.le_sqrt_of_sq_le ?_
  rw [vs_sq]
  refine Finset.prod_le_prod₀ (fun i _ => le_trans zero_le_one (le_max_left _ _)) fun i _ => ?_
  have h := sq_nonneg' Z i
  exact max_le (by linarith) (by linarith)

omit [DecidableEq m] in
lemma dlt_le_vs (Z : Matrix m n ℂ) : dlt Z ≤ 2 ^ Fintype.card n * varsigma Z := by
  have hv := vs_nonneg Z
  rw [dlt_eq, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have h1 : ∏ i, (1 + sq Z i) ≤ ∏ i : n, (2 * max 1 (sq Z i)) := by
    refine Finset.prod_le_prod₀ (fun i _ => by linarith [sq_nonneg' Z i]) fun i _ => ?_
    linarith [le_max_left 1 (sq Z i), le_max_right 1 (sq Z i)]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← vs_sq] at h1
  refine h1.trans ?_
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) (sq_nonneg _)

lemma vs_scalar (c : ℂ) : varsigma (c • (1 : Matrix n n ℂ)) = max 1 ‖c‖ ^ Fintype.card n := by
  have h : (c • (1 : Matrix n n ℂ))ᴴ * (c • (1 : Matrix n n ℂ)) =
      Matrix.diagonal fun _ => ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_mul_smul_comm, Matrix.one_mul,
      Matrix.smul_one_eq_diagonal, Complex.ofReal_pow]
    congr 1
    funext _
    exact Complex.conj_mul' c
  rw [vs_eq_roots, h, Matrix.charpoly_diagonal, roots_prod_sub, Multiset.map_map]
  change ∏ _ : n, vf ((‖c‖ ^ 2 : ℝ) : ℂ) = _
  rw [Finset.prod_const, Finset.card_univ, vf, Complex.ofReal_re, Real.sqrt_sq (norm_nonneg _)]

/-- The compression of a positive matrix to `q` dimensions has determinant at most the product of its `q` largest
eigenvalues. -/
lemma det_compression_le (hSum : QD.M5SumClaim.Stmt) {n q : Type} [Fintype n] [Fintype q] [DecidableEq n]
    [DecidableEq q] {A : Matrix n n ℂ} (hA : A.PosDef) (Q : Matrix n q ℂ) (hQ : Qᴴ * Q = 1)
    (hq : Fintype.card q ≤ Fintype.card n) :
    (Qᴴ * A * Q).det.re ≤ ∏ j : Fin (Fintype.card q), eigDesc A (j.1 + 1) := by
  rcases Nat.eq_zero_or_pos (Fintype.card q) with h0 | h0
  · have : IsEmpty q := Fintype.card_eq_zero_iff.1 h0
    have : IsEmpty (Fin (Fintype.card q)) := by rw [h0]; infer_instance
    rw [Matrix.det_isEmpty, Finset.univ_eq_empty, Finset.prod_empty, Complex.one_re]
  have hH := hA.isHermitian
  set N := Fintype.card n with hN
  have hed : ∀ (j : ℕ) (hj : j < N), eigDesc A (j + 1) = hH.eigenvalues₀ ⟨j, hj⟩ := by
    intro j hj
    rw [eigDesc, dite_eq_left ⟨hH, Nat.succ_pos _, hj⟩]
    congr 1
  have hpos : ∀ k : Fin N, 0 < hH.eigenvalues₀ k := by
    intro k
    have h := hA.eigenvalues_pos (Fintype.equivOfCardEq (Fintype.card_fin _) k)
    simpa only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply] using h
  have hqN : Fintype.card q - 1 < N := by omega
  set t := hH.eigenvalues₀ ⟨Fintype.card q - 1, hqN⟩ with ht
  have ht0 : 0 < t := hpos _
  set B : Matrix n n ℂ := ((t⁻¹ : ℝ) : ℂ) • A with hB
  have hBp : B.PosSemidef := hA.posSemidef.smul (Complex.zero_le_real.2 (inv_nonneg.2 ht0.le))
  have hvB : varsigma B = ∏ i, max 1 (hH.eigenvalues i / t) := by
    set U := hH.eigenvectorUnitary with hU
    have hUU : (U : Matrix n n ℂ)ᴴ * (U : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self U
    set d : n → ℝ := fun i => hH.eigenvalues i / t with hd
    have hBU : B = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * (U : Matrix n n ℂ)ᴴ := by
      have h : A = (U : Matrix n n ℂ) * Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) * (U : Matrix n n ℂ)ᴴ :=
        hH.spectral_theorem
      have e : (Matrix.diagonal fun i => (d i : ℂ)) =
          ((t⁻¹ : ℝ) : ℂ) • Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues) := by
        rw [← Matrix.diagonal_smul]
        congr 1
        funext i
        simp only [hd, Pi.smul_apply, Function.comp_apply, smul_eq_mul, div_eq_inv_mul, Complex.ofReal_mul]
        rfl
      rw [e, Matrix.mul_smul, Matrix.smul_mul, hB, ← h]
    have hBB : Bᴴ * B = (U : Matrix n n ℂ) * Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) *
        (U : Matrix n n ℂ)ᴴ := by
      have e : (Matrix.diagonal fun i => ((d i ^ 2 : ℝ) : ℂ)) =
          Matrix.diagonal (fun i => (d i : ℂ)) * Matrix.diagonal fun i => (d i : ℂ) := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        funext i
        rw [Complex.ofReal_pow, pow_two]
      rw [hBp.isHermitian.eq, e]
      conv_lhs => rw [hBU]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U : Matrix n n ℂ)ᴴ (U : Matrix n n ℂ), hUU, Matrix.one_mul]
    have h := prod_eigenvalues_conj (Matrix.isHermitian_conjTranspose_mul_self B) (fun i => d i ^ 2) hUU hBB
      (fun x => max 1 √x)
    refine h.trans (Finset.prod_congr rfl fun i _ => ?_)
    rw [Real.sqrt_sq (div_nonneg (hA.posSemidef.eigenvalues_nonneg i) ht0.le)]
  have hprod : varsigma B = ∏ j : Fin (Fintype.card q), (eigDesc A (j.1 + 1) / t) := by
    have h1 : ∏ i, max 1 (hH.eigenvalues i / t) = ∏ k : Fin N, max 1 (hH.eigenvalues₀ k / t) :=
      Equiv.prod_comp (Fintype.equivOfCardEq (Fintype.card_fin _)).symm
        (fun k : Fin N => max 1 (hH.eigenvalues₀ k / t))
    set f : ℕ → ℝ := fun k => if h : k < N then max 1 (hH.eigenvalues₀ ⟨k, h⟩ / t) else 1 with hf
    have h2 : ∏ k : Fin N, max 1 (hH.eigenvalues₀ k / t) = ∏ k ∈ Finset.range N, f k := by
      rw [← Fin.prod_univ_eq_prod_range]
      exact Finset.prod_congr rfl fun k _ => by
        change _ = dite (k.1 < N) _ _
        rw [dite_eq_left k.2]
    have h3 : ∏ k ∈ Finset.range (Fintype.card q), f k = ∏ k ∈ Finset.range N, f k := by
      refine Finset.prod_subset (Finset.range_mono hq) fun k hk hk' => ?_
      rw [Finset.mem_range] at hk hk'
      simp only [hf, hk, dite_true]
      refine max_eq_left ((div_le_one ht0).2 (hH.eigenvalues₀_antitone ?_))
      exact Fin.mk_le_mk.2 (by omega)
    rw [hvB, h1, h2, ← h3, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hj : j.1 < N := lt_of_lt_of_le j.2 hq
    simp only [hf, hj, dite_true, hed j.1 hj]
    refine max_eq_right ((one_le_div ht0).2 (hH.eigenvalues₀_antitone ?_))
    exact Fin.mk_le_mk.2 (by omega)
  have hvQ : varsigma Q = 1 := by
    rw [vs_eq_roots, hQ, ← Matrix.diagonal_one, Matrix.charpoly_diagonal, roots_prod_sub, Multiset.map_map]
    change ∏ _ : q, vf 1 = 1
    simp [vf]
  have hle : varsigma (Qᴴ * B * Q) ≤ varsigma B := by
    refine (hSum.1 _ _ _ _ _).trans ?_
    rw [hvQ, mul_one]
    refine (hSum.1 _ _ _ _ _).trans ?_
    rw [vs_conjTranspose, hvQ, one_mul]
  have hdet : (Qᴴ * A * Q).det = ((t ^ Fintype.card q : ℝ) : ℂ) * (Qᴴ * B * Q).det := by
    have e : Qᴴ * A * Q = (t : ℂ) • (Qᴴ * B * Q) := by
      rw [hB, Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht0.ne',
        Complex.ofReal_one, one_smul]
    rw [e, Matrix.det_smul, Complex.ofReal_pow]
  have h4 : (Qᴴ * B * Q).det.re ≤ varsigma B :=
    (Complex.re_le_norm _).trans ((norm_det_le_vs _).trans hle)
  rw [hdet, Complex.re_ofReal_mul]
  refine (mul_le_mul_of_nonneg_left h4 (pow_nonneg ht0.le _)).trans_eq ?_
  rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_cancel₀ _ (pow_ne_zero _ ht0.ne')]

end QD.M5Minors
