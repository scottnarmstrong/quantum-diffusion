module

public import QD.Statements.M3.M3Products
public import QD.Statements.M3.M3Ward
public import QD.Lib.BlockNorm
public import QD.Lib.MatrixNorms
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proof of lemma 7.6

The bounds on the two-resolvent products. Every normalized Schatten norm of order `2` or
`4` is written as a sum of squared moduli of entries.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M3Products

section Entries

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]

/-- The squared Hilbert--Schmidt norm, as the sum of the squared moduli of the entries. -/
private noncomputable def entrySq (Y : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖Y i j‖ ^ 2

private lemma entrySq_nonneg (Y : Matrix m n ℂ) : 0 ≤ entrySq Y :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma entrySq_conjTranspose (Y : Matrix m n ℂ) : entrySq Yᴴ = entrySq Y := by
  rw [entrySq, entrySq, Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, norm_star]

private lemma trace_conjTranspose_mul_self_eq (Y : Matrix m n ℂ) : (Yᴴ * Y).trace = (entrySq Y : ℂ) := by
  rw [← entrySq_conjTranspose, entrySq]
  push_cast
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, norm_star]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact Complex.conj_mul' _

private lemma entrySq_mul_le [DecidableEq n] (A : Matrix m n ℂ) (B : Matrix n o ℂ) :
    entrySq (A * B) ≤ ‖A‖ ^ 2 * entrySq B := by
  have h : ∀ Z : Matrix m o ℂ, entrySq Z = ∑ j, ∑ i, ‖Z i j‖ ^ 2 := fun Z => Finset.sum_comm
  have h' : entrySq B = ∑ j, ∑ i, ‖B i j‖ ^ 2 := Finset.sum_comm
  rw [h, h', Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  exact QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le A (fun i => B i j)

private lemma entrySq_mul_le' [DecidableEq n] [DecidableEq o] [DecidableEq m] (A : Matrix m n ℂ) (B : Matrix n o ℂ) :
    entrySq (A * B) ≤ ‖B‖ ^ 2 * entrySq A := by
  have h := entrySq_mul_le Bᴴ Aᴴ
  rwa [← Matrix.conjTranspose_mul, entrySq_conjTranspose, entrySq_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h

private lemma normSchattenM_two_eq [DecidableEq n] (M : ℕ) (Y : Matrix m n ℂ) :
    M3.normSchattenM M 2 Y = √((M : ℝ)⁻¹ * entrySq Y) := by
  have hs : ∑ i, (Matrix.isHermitian_conjTranspose_mul_self Y).eigenvalues i = entrySq Y := by
    have h := (Matrix.isHermitian_conjTranspose_mul_self Y).trace_eq_sum_eigenvalues
    rw [trace_conjTranspose_mul_self_eq] at h
    exact Complex.ofReal_injective (h.trans (Complex.ofReal_sum _ _).symm).symm
  rw [M3.normSchattenM, Real.sqrt_eq_rpow]
  norm_num only [Real.rpow_one]
  rw [hs]

private lemma trace_sq_eq_sum_eigenvalues_sq [DecidableEq n] {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    (A * A).trace = ((∑ i, hA.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  have h := hA.spectral_theorem
  set U := hA.eigenvectorUnitary with hU
  set D : Matrix n n ℂ := Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) with hD
  have h2 : A * A = Unitary.conjStarAlgAut ℂ _ U (D * D) := by
    rw [map_mul, ← h]
  have htr : ∀ X : Matrix n n ℂ, (Unitary.conjStarAlgAut ℂ _ U X).trace = X.trace := fun X => by
    rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul]
  rw [h2, htr, hD, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  push_cast
  simp [sq]

private lemma normSchattenM_four_sq_eq [DecidableEq n] (M : ℕ) (Y : Matrix m n ℂ) :
    M3.normSchattenM M 4 Y ^ 2 = √((M : ℝ)⁻¹ * entrySq (Yᴴ * Y)) := by
  set hH := Matrix.isHermitian_conjTranspose_mul_self Y with hHdef
  have hs : ∑ i, hH.eigenvalues i ^ 2 = entrySq (Yᴴ * Y) := by
    have h1 := trace_sq_eq_sum_eigenvalues_sq hH
    have h2 := trace_conjTranspose_mul_self_eq (Yᴴ * Y)
    rw [hH.eq, h1] at h2
    exact_mod_cast h2
  have h0 : 0 ≤ (M : ℝ)⁻¹ * entrySq (Yᴴ * Y) := mul_nonneg (by positivity) (entrySq_nonneg _)
  have h4 : M3.normSchattenM M 4 Y = ((M : ℝ)⁻¹ * entrySq (Yᴴ * Y)) ^ (1 / 4 : ℝ) := by
    have h2 : (4 : ℝ) / 2 = ((2 : ℕ) : ℝ) := by norm_num
    rw [M3.normSchattenM, h2]
    simp only [Real.rpow_natCast]
    rw [← hs]
  rw [h4, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

private lemma entrySq_mul_conjTranspose (Y : Matrix m n ℂ) : entrySq (Y * Yᴴ) = entrySq (Yᴴ * Y) := by
  have h : ((entrySq (Y * Yᴴ) : ℝ) : ℂ) = (entrySq (Yᴴ * Y) : ℂ) := by
    rw [← trace_conjTranspose_mul_self_eq, ← trace_conjTranspose_mul_self_eq]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  exact_mod_cast h

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
private lemma trace_mul_nonneg_of_posSemidef [DecidableEq n] {P Q : Matrix n n ℂ} (hP : P.PosSemidef)
    (hQ : Q.PosSemidef) : 0 ≤ (P * Q).trace := by
  obtain ⟨C, hC⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hQ.nonneg
  rw [hC, Matrix.star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
  exact (hP.mul_mul_conjTranspose_same C).trace_nonneg

/-- Monotonicity of the Hilbert--Schmidt norm on positive semidefinite matrices. -/
private lemma entrySq_mono [DecidableEq n] {A B : Matrix n n ℂ} (hA : A.PosSemidef) (hBA : (B - A).PosSemidef) :
    entrySq A ≤ entrySq B := by
  have hB : B.PosSemidef := by simpa using hBA.add hA
  have h1 := trace_mul_nonneg_of_posSemidef hBA hA
  have h2 := trace_mul_nonneg_of_posSemidef hBA hB
  have e : ((entrySq B : ℝ) : ℂ) - (entrySq A : ℂ) = ((B - A) * A).trace + ((B - A) * B).trace := by
    rw [← trace_conjTranspose_mul_self_eq, ← trace_conjTranspose_mul_self_eq, hA.isHermitian.eq,
      hB.isHermitian.eq]
    simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_mul_comm A B]
    ring
  have h3 : (0 : ℂ) ≤ ((entrySq B - entrySq A : ℝ) : ℂ) := by
    push_cast
    rw [e]
    exact add_nonneg h1 h2
  have h4 : 0 ≤ entrySq B - entrySq A := by exact_mod_cast h3
  linarith

/-- The imaginary part has Hilbert--Schmidt norm at most that of the matrix. -/
private lemma entrySq_matImPart_le (X : Matrix n n ℂ) : entrySq (matImPart X) ≤ entrySq X := by
  have h : ∀ i j, ‖matImPart X i j‖ ^ 2 ≤ (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 := by
    intro i j
    have h1 : ‖matImPart X i j‖ ≤ (‖X i j‖ + ‖X j i‖) / 2 := by
      simp only [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul,
        norm_mul, norm_inv, Complex.norm_I, mul_one, RCLike.norm_ofNat]
      have h2 := norm_sub_le (X i j) (star (X j i))
      rw [norm_star] at h2
      linarith
    refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
    nlinarith [sq_nonneg (‖X i j‖ - ‖X j i‖)]
  have hsum : ∑ i, ∑ j, (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 = entrySq X := by
    simp only [← Finset.sum_div, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => ‖X j i‖ ^ 2), entrySq]
    ring
  rw [← hsum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j

end Entries

section Sites

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

/-- What is used of one of the two resolvents: the norm bounds, and the matrix `T` of normalized squared block norms with its
row and column sums. -/
private structure Factor (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (T : Matrix σ σ ℝ) (R h : ℝ) : Prop where
  norm_le : ‖G‖ ≤ R ^ 2 * h ^ 2
  left_le : ∀ x, ‖siteProj M x * G‖ ≤ R ^ 2 * h
  right_le : ∀ x, ‖G * siteProj M x‖ ≤ R ^ 2 * h
  block_eq : ∀ x y, entrySq (block G x y) = M * T x y
  nonneg : ∀ x y, 0 ≤ T x y
  row_le : ∀ x, ∑ y, T x y ≤ R ^ 4 * h ^ 2
  col_le : ∀ y, ∑ x, T x y ≤ R ^ 4 * h ^ 2

omit [DecidableEq σ] in
private lemma entrySq_eq_sum_block (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    entrySq Z = ∑ x, ∑ y, entrySq (block Z x y) := by
  simp only [entrySq, block, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

private lemma block_siteProj_mul (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (z x y : σ) :
    block (siteProj M z * Z) x y = if x = z then block Z x y else 0 := by
  ext a b
  split_ifs with h <;> simp [block, siteProj, Matrix.diagonal_mul, h]

private lemma block_mul_siteProj (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (z x y : σ) :
    block (Z * siteProj M z) x y = if y = z then block Z x y else 0 := by
  ext a b
  split_ifs with h <;> simp [block, siteProj, Matrix.mul_diagonal, h]

private lemma norm_orbDiag_le (f : σ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) : ‖(orbDiag f : Matrix (σ × Fin M) (σ × Fin M) ℂ)‖ ≤ 1 := by
  rw [orbDiag, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).2 fun p => hf p.1

variable {G A B : Matrix (σ × Fin M) (σ × Fin M) ℂ} {T TA TB : Matrix σ σ ℝ} {R h : ℝ}

private lemma entrySq_siteProj_mul (hG : Factor G T R h) (x : σ) :
    entrySq (siteProj M x * G) ≤ M * (R ^ 4 * h ^ 2) := by
  have e : entrySq (siteProj M x * G) = M * ∑ y, T x y := by
    rw [entrySq_eq_sum_block, Finset.sum_eq_single x, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun y _ => ?_
      rw [block_siteProj_mul, ite_eq_left rfl, hG.block_eq]
    · intro z _ hz
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [block_siteProj_mul, ite_eq_right hz]
      simp [entrySq]
    · exact fun hx => absurd (Finset.mem_univ x) hx
  rw [e]
  exact mul_le_mul_of_nonneg_left (hG.row_le x) (Nat.cast_nonneg _)

private lemma entrySq_mul_siteProj (hG : Factor G T R h) (y : σ) :
    entrySq (G * siteProj M y) ≤ M * (R ^ 4 * h ^ 2) := by
  have e : entrySq (G * siteProj M y) = M * ∑ x, T x y := by
    rw [entrySq_eq_sum_block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single y]
    · rw [block_mul_siteProj, ite_eq_left rfl, hG.block_eq]
    · intro z _ hz
      rw [block_mul_siteProj, ite_eq_right hz]
      simp [entrySq]
    · exact fun hy => absurd (Finset.mem_univ y) hy
  rw [e]
  exact mul_le_mul_of_nonneg_left (hG.col_le y) (Nat.cast_nonneg _)

private lemma entrySq_orbDiag_mul (hG : Factor G T R h) (f : σ → ℂ) :
    entrySq (orbDiag f * G) ≤ M * (R ^ 4 * h ^ 2 * ∑ x, ‖f x‖ ^ 2) := by
  have e : entrySq (orbDiag f * G) = ∑ x, ‖f x‖ ^ 2 * (M * ∑ y, T x y) := by
    rw [entrySq_eq_sum_block]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← hG.block_eq, entrySq, entrySq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [block, orbDiag, Matrix.diagonal_mul, mul_pow]
  rw [e, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hG.row_le x) (Nat.cast_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  ring

private lemma normSchattenM_le_of_entrySq {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n] (hM : 1 ≤ M)
    (Y : Matrix m n ℂ) (c : ℝ) (hc : 0 ≤ c) (hY : entrySq Y ≤ M * c ^ 2) : M3.normSchattenM M 2 Y ≤ c := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  rw [normSchattenM_two_eq, Real.sqrt_le_left hc, inv_mul_le_iff₀ hM0]
  exact hY

/-- The first bound of (7.23). -/
private lemma product_norm_le (hM : 1 ≤ M) (hA : Factor A TA R h) (hB : Factor B TB R h) (hh : 0 ≤ h)
    (f : σ → ℂ) : M3.normSchattenM M 2 (A * orbDiag f * B) ≤ R ^ 4 * h ^ 3 * √(M3.euclidNormSq f) := by
  have hn : 0 ≤ M3.euclidNormSq f := Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine normSchattenM_le_of_entrySq hM _ _ (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) ?_
  rw [Matrix.mul_assoc]
  refine (entrySq_mul_le _ _).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hA.norm_le 2) (entrySq_orbDiag_mul hB f)
    (entrySq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow (R ^ 4 * h ^ 3), Real.sq_sqrt hn, M3.euclidNormSq]
  ring

/-- Cauchy--Schwarz over the middle site. -/
private lemma product_block_entrySq_le (hA : Factor A TA R h) (hB : Factor B TB R h) (f : σ → ℂ) (x y : σ) :
    entrySq (block (A * orbDiag f * B) x y) ≤
      (M * ∑ z, TA x z * ‖f z‖) * (M * ∑ z, TB z y * ‖f z‖) := by
  have e : ∀ a b : Fin M, block (A * orbDiag f * B) x y a b =
      ∑ q : σ × Fin M, A (x, a) q * f q.1 * B q (y, b) := by
    intro a b
    change (A * orbDiag f * B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x, a) (y, b) = _
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [orbDiag, Matrix.mul_diagonal]
  have hAs : ∑ a : Fin M, ∑ q : σ × Fin M, ‖f q.1‖ * ‖A (x, a) q‖ ^ 2 = M * ∑ z, TA x z * ‖f z‖ := by
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← hA.block_eq, entrySq, Finset.sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => mul_comm _ _
  have hBs : ∑ b : Fin M, ∑ q : σ × Fin M, ‖f q.1‖ * ‖B q (y, b)‖ ^ 2 = M * ∑ z, TB z y * ‖f z‖ := by
    rw [Finset.sum_comm, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, ← hB.block_eq, entrySq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [← hAs, ← hBs, entrySq, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  rw [e]
  have htri : ‖∑ q : σ × Fin M, A (x, a) q * f q.1 * B q (y, b)‖ ≤
      ∑ q : σ × Fin M, ‖A (x, a) q‖ * ‖f q.1‖ * ‖B q (y, b)‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun q _ => by rw [norm_mul, norm_mul])
  refine (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun q _ => mul_nonneg (norm_nonneg _) (sq_nonneg _))
    (fun q _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)) (fun q _ => le_of_eq ?_)
  ring

private lemma product_left_le (hM : 1 ≤ M) (hA : Factor A TA R h) (hB : Factor B TB R h) (hh : 0 ≤ h)
    (f : σ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : σ) :
    M3.normSchattenM M 2 (siteProj M x * (A * orbDiag f * B)) ≤ R ^ 4 * h ^ 3 := by
  refine normSchattenM_le_of_entrySq hM _ _ (by positivity) ?_
  have hn : ‖(orbDiag f : Matrix (σ × Fin M) (σ × Fin M) ℂ) * B‖ ≤ R ^ 2 * h ^ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul (norm_orbDiag_le f hf) hB.norm_le (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  rw [Matrix.mul_assoc A, ← Matrix.mul_assoc (siteProj M x)]
  refine (entrySq_mul_le' _ _).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2) (entrySq_siteProj_mul hA x)
    (entrySq_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

private lemma product_right_le (hM : 1 ≤ M) (hA : Factor A TA R h) (hB : Factor B TB R h) (hh : 0 ≤ h)
    (f : σ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x : σ) :
    M3.normSchattenM M 2 (A * orbDiag f * B * siteProj M x) ≤ R ^ 4 * h ^ 3 := by
  refine normSchattenM_le_of_entrySq hM _ _ (by positivity) ?_
  have hn : ‖A * (orbDiag f : Matrix (σ × Fin M) (σ × Fin M) ℂ)‖ ≤ R ^ 2 * h ^ 2 :=
    (norm_mul_le _ _).trans ((mul_le_mul hA.norm_le (norm_orbDiag_le f hf) (norm_nonneg _)
      (by positivity)).trans_eq (mul_one _))
  rw [Matrix.mul_assoc (A * orbDiag f)]
  refine (entrySq_mul_le _ _).trans ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hn 2) (entrySq_mul_siteProj hB x)
    (entrySq_nonneg _) (sq_nonneg _)).trans_eq ?_
  ring

private lemma product_block_norm_le (hA : Factor A TA R h) (hB : Factor B TB R h) (hh : 0 ≤ h)
    (f : σ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) (x y : σ) :
    ‖block (A * orbDiag f * B) x y‖ ≤ R ^ 4 * h ^ 2 := by
  have e : block (A * orbDiag f * B) x y =
      block (siteProj M x * A * orbDiag f * (B * siteProj M y)) x y := by
    have h1 : siteProj M x * A * orbDiag f * (B * siteProj M y)
        = siteProj M x * (A * orbDiag f * B * siteProj M y) := by
      simp only [Matrix.mul_assoc]
    rw [h1, block_siteProj_mul, ite_eq_left rfl, block_mul_siteProj, ite_eq_left rfl]
  have hb : (0 : ℝ) ≤ R ^ 2 * h := by positivity
  rw [e]
  refine (QD.Lib.norm_block_le _ x y).trans ?_
  refine (norm_mul_le _ _).trans ?_
  refine (mul_le_mul (norm_mul_le _ _) (hB.right_le y) (norm_nonneg _) (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (hA.left_le x) (norm_orbDiag_le f hf) (norm_nonneg _) hb)
    hb).trans_eq ?_
  ring

end Sites

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

private lemma norm_mulVec_toLp_le (A : Matrix Λ Λ ℂ) (g : Λ → ℂ) (c : ℝ) (hA : ‖A‖ ≤ c) :
    ‖WithLp.toLp 2 (A *ᵥ g)‖ ≤ c * ‖WithLp.toLp 2 g‖ :=
  (Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 g)).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))

/-- `‖u_f‖₂ ≤ 16 h² ‖f‖₂`, from the operator norm of `X⁺` for at most two parameters. -/
private lemma uWeight_l2_le (U : Finset ℂ) (hU : U.card ≤ 2) (Xp : ℂ → Matrix Λ Λ ℂ) (f : Λ → ℂ) (c : ℝ)
    (hc : 0 ≤ c) (h1 : ∀ z ∈ U, ‖Xp z‖ ≤ c) (h2 : ∀ z ∈ U, ‖(Xp z)ᵀ‖ ≤ c) :
    √(∑ x, M3.uWeight U Xp f x ^ 2) ≤ 4 * c * √(M3.euclidNormSq f) := by
  set g : Λ → ℂ := fun y => (‖f y‖ : ℂ) with hg
  set v : Λ → ℂ := ∑ z ∈ U, (Xp z *ᵥ g + (Xp z)ᵀ *ᵥ g) with hv
  have hgn : ‖WithLp.toLp 2 g‖ = √(M3.euclidNormSq f) := by
    rw [EuclideanSpace.norm_eq, M3.euclidNormSq]
    simp [hg]
  have huv : ∀ x, M3.uWeight U Xp f x = (v x).re := by
    intro x
    rw [M3.uWeight, hv, Finset.sum_apply, Complex.re_sum]
    rfl
  have h3 : √(∑ x, M3.uWeight U Xp f x ^ 2) ≤ ‖WithLp.toLp 2 v‖ := by
    rw [EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun x _ => ?_)
    rw [huv, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  refine h3.trans ?_
  rw [hv, WithLp.toLp_sum]
  refine (norm_sum_le _ _).trans ?_
  have h4 : ∀ z ∈ U, ‖WithLp.toLp 2 (Xp z *ᵥ g + (Xp z)ᵀ *ᵥ g)‖ ≤ 2 * c * √(M3.euclidNormSq f) := by
    intro z hz
    rw [WithLp.toLp_add]
    refine (norm_add_le _ _).trans ?_
    have a1 := norm_mulVec_toLp_le _ g c (h1 z hz)
    have a2 := norm_mulVec_toLp_le _ g c (h2 z hz)
    rw [hgn] at a1 a2
    linarith
  refine (Finset.sum_le_sum h4).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  have h5 : (U.card : ℝ) ≤ 2 := by exact_mod_cast hU
  refine (mul_le_mul_of_nonneg_right h5 (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).trans_eq ?_
  ring

/-- (7.22) and (7.25) for a conjugate pair. -/
private lemma compressed (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Xp : Matrix Λ Λ ℂ) (T : Matrix Λ Λ ℝ)
    (hX : ∀ x y, Xp x y = (T x y : ℂ)) (hT : ∀ x y, entrySq (block G x y) = M * T x y) (hM : 1 ≤ M) (c : ℝ)
    (hc : 0 ≤ c) (hW1 : (((c : ℝ) : ℂ) • matImPart G - G * Gᴴ).PosSemidef)
    (hW2 : (((c : ℝ) : ℂ) • matImPart G - Gᴴ * G).PosSemidef) (𝒜 : Finset (Fin 3 → ℤ)) :
    let f : Λ → ℂ := indicator 𝒜
    let P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbProjSet M 𝒜
    let bf := M3.boxMass Xp f
    bf = M3.normSchattenM M 2 (P * G * P) ^ 2 ∧
      M3.normSchattenM M 2 (M3.productPhi G Gᴴ f) = M3.normSchattenM M 4 (G * P) ^ 2 ∧
      M3.normSchattenM M 4 (G * P) ^ 2 ≤ c * √bf ∧
      M3.normSchattenM M 2 (M3.productPhi Gᴴ G f) = M3.normSchattenM M 4 (P * G) ^ 2 ∧
      M3.normSchattenM M 4 (P * G) ^ 2 ≤ c * √bf := by
  intro f P bf
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hPh : Pᴴ = P := by
    simp only [P, orbProjSet, Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    simp [apply_ite]
  have hPP : P * P = P := by
    simp only [P, orbProjSet, Matrix.diagonal_mul_diagonal]
    congr 1
    funext p
    split_ifs <;> simp
  have hdiag : (orbDiag f : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) = P := rfl
  have hentry : entrySq (P * G * P) = M * ∑ x : Λ, ∑ y : Λ,
      (if x.1 ∈ 𝒜 then if y.1 ∈ 𝒜 then T x y else 0 else 0) := by
    rw [entrySq_eq_sum_block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hb : block (P * G * P) x y = if x.1 ∈ 𝒜 then if y.1 ∈ 𝒜 then block G x y else 0 else 0 := by
      ext a b
      by_cases hx : x.1 ∈ 𝒜 <;> by_cases hy : y.1 ∈ 𝒜 <;>
        simp [block, P, orbProjSet, Matrix.mul_diagonal, Matrix.diagonal_mul, hx, hy]
    rw [hb]
    split_ifs
    · exact hT x y
    · simp [entrySq]
    · simp [entrySq]
  have hbf : bf = (M : ℝ)⁻¹ * entrySq (P * G * P) := by
    rw [hentry, inv_mul_cancel_left₀ hM0.ne']
    simp only [bf, M3.boxMass, dotProduct, Matrix.mulVec, Finset.mul_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hx : x.1 ∈ 𝒜 <;> by_cases hy : y.1 ∈ 𝒜 <;> simp [f, indicator, hX, hx, hy]
  have hbf0 : 0 ≤ (M : ℝ)⁻¹ * entrySq (P * G * P) := mul_nonneg (by positivity) (entrySq_nonneg _)
  have hIm : P * matImPart G * P = matImPart (P * G * P) := by
    simp only [matImPart, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc]
  have key : ∀ A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, A.PosSemidef →
      (P * (((c : ℝ) : ℂ) • matImPart G) * P - A).PosSemidef →
      √((M : ℝ)⁻¹ * entrySq A) ≤ c * √bf := by
    intro A hA hBA
    have h1 := entrySq_mono hA hBA
    have h2 : entrySq (P * (((c : ℝ) : ℂ) • matImPart G) * P) = c ^ 2 * entrySq (matImPart (P * G * P)) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, hIm, entrySq, entrySq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_apply, norm_smul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h3 : entrySq A ≤ c ^ 2 * entrySq (P * G * P) := by
      refine h1.trans (h2.trans_le ?_)
      exact mul_le_mul_of_nonneg_left (entrySq_matImPart_le _) (sq_nonneg _)
    rw [hbf]
    refine (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hM0.le))).trans_eq ?_
    rw [mul_left_comm, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc]
  have compress : ∀ D : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (((c : ℝ) : ℂ) • matImPart G - D).PosSemidef →
      (P * (((c : ℝ) : ℂ) • matImPart G) * P - P * D * P).PosSemidef := by
    intro D hD
    have h := hD.mul_mul_conjTranspose_same P
    rwa [hPh, Matrix.mul_sub, Matrix.sub_mul] at h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [normSchattenM_two_eq, Real.sq_sqrt hbf0, hbf]
  · have e : M3.productPhi G Gᴴ f = (G * P) * (G * P)ᴴ := by
      rw [M3.productPhi, hdiag, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc G P (P * Gᴴ),
        ← Matrix.mul_assoc P P, hPP, ← Matrix.mul_assoc]
    rw [e, normSchattenM_two_eq, normSchattenM_four_sq_eq, entrySq_mul_conjTranspose]
  · rw [normSchattenM_four_sq_eq]
    have e : (G * P)ᴴ * (G * P) = P * (Gᴴ * G) * P := by
      rw [Matrix.conjTranspose_mul, hPh]
      simp only [Matrix.mul_assoc]
    refine key _ (Matrix.posSemidef_conjTranspose_mul_self _) ?_
    rw [e]
    exact compress _ hW2
  · have e : M3.productPhi Gᴴ G f = (P * G)ᴴ * (P * G) := by
      rw [M3.productPhi, hdiag, Matrix.conjTranspose_mul, hPh, Matrix.mul_assoc Gᴴ P (P * G),
        ← Matrix.mul_assoc P P, hPP, ← Matrix.mul_assoc]
    rw [e, normSchattenM_two_eq, normSchattenM_four_sq_eq]
  · rw [normSchattenM_four_sq_eq, ← entrySq_mul_conjTranspose]
    have e : (P * G) * (P * G)ᴴ = P * (G * Gᴴ) * P := by
      rw [Matrix.conjTranspose_mul, hPh]
      simp only [Matrix.mul_assoc]
    refine key _ (Matrix.posSemidef_self_mul_conjTranspose _) ?_
    rw [e]
    exact compress _ hW1

/-- Lemma 7.6 from Lemma 7.2. -/
theorem proof : QD.M3Ward.Stmt → QD.M3Products.Stmt := by
  intro hWard cstar hc0 hc1 a b ha hab hb n Λ hcube c hc hdeg M hM H' hH' s hs0 hs1 E₁ E₂ η hE1 hE2 hη0 hη1
    up₁ up₂ hup gf S w₁ w₂ hbr Gf Xp G₁ G₂ h n2 R hR hdata uf
  obtain ⟨C, L₀, ε₀, _, _, hε₀, hW⟩ := hWard cstar hc0 hc1 a b ha hab hb
  have hh : 0 ≤ h := Real.rpow_nonneg (by linarith) _
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  set T : ℂ → Matrix Λ Λ ℝ := fun w x y => (M : ℝ)⁻¹ * entrySq (block (Gf w) x y) with hT
  have hT0 : ∀ w x y, 0 ≤ T w x y := fun w x y => mul_nonneg (by positivity) (entrySq_nonneg _)
  have hTb : ∀ w x y, entrySq (block (Gf w) x y) = M * T w x y := fun w x y => by
    rw [hT]
    exact (mul_inv_cancel_left₀ hM0.ne' _).symm
  have hXT : ∀ w x y, Xp w x y = (T w x y : ℂ) := by
    intro w x y
    have e : Xp w x y = (M : ℂ)⁻¹ * ∑ i : Fin M, ∑ j : Fin M,
        Gf w (x, i) (y, j) * star (Gf w (x, i) (y, j)) := rfl
    rw [e, hT]
    simp only [entrySq, block]
    push_cast
    exact congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Complex.mul_conj' _)
  have hnormX : ∀ w x y, ‖Xp w x y‖ = T w x y := fun w x y => by
    rw [hXT, Complex.norm_real, Real.norm_of_nonneg (hT0 w x y)]
  -- the Ward bounds at each of the two parameters
  have hward : ∀ w ∈ ({w₁, w₂} : Set ℂ),
      ((((R ^ 2 * h ^ 2 : ℝ) : ℂ) • matImPart (Gf w) - Gf w * (Gf w)ᴴ).PosSemidef ∧
        (((R ^ 2 * h ^ 2 : ℝ) : ℂ) • matImPart (Gf w) - (Gf w)ᴴ * Gf w).PosSemidef) ∧
      Factor (Gf w) (T w) R h ∧ Factor (Gf w)ᴴ (T w)ᵀ R h := by
    intro w hw
    have hE : ∃ E ∈ Set.Icc a b, w = ⟨E, η⟩ := by
      rcases hw with rfl | hw
      · exact ⟨E₁, hE1, rfl⟩
      · exact ⟨E₂, hE2, hw⟩
    obtain ⟨E, hE, hwE⟩ := hE
    have hbw := hbr w hw
    have key := (hW (1 / 10 ^ 16) (by norm_num) le_rfl L₀ le_rfl ε₀ hε₀ le_rfl n Λ hcube c hc hdeg M hM H' hH'
      s hs0 hs1 E η hE hη0 hη1 (gf w) (hwE ▸ hbw)).1 R hR
    rw [← hwE] at key
    have key' := key (hdata w hw).1 (hdata w hw).2.1
    refine ⟨key'.1, ?_⟩
    have h1 := key'.2 (Gf w) (Set.mem_insert _ _)
    have h2 := key'.2 (Gf w)ᴴ (Set.mem_insert_of_mem _ rfl)
    have hrow : ∀ x, ∑ y, T w x y ≤ R ^ 4 * h ^ 2 := fun x =>
      (Finset.sum_congr rfl fun y _ => (hnormX w x y).symm).trans_le (h1.2.2.1 x)
    have hcol : ∀ y, ∑ x, T w x y ≤ R ^ 4 * h ^ 2 := fun y =>
      (Finset.sum_congr rfl fun x _ => (hnormX w x y).symm).trans_le (h1.2.2.2 y)
    refine ⟨⟨h1.1, fun x => (h1.2.1 x).1, fun x => (h1.2.1 x).2, hTb w, hT0 w, hrow, hcol⟩,
      ⟨h2.1, fun x => (h2.2.1 x).1, fun x => (h2.2.1 x).2, fun x y => ?_, fun x y => hT0 w y x, hcol, hrow⟩⟩
    have e : block (Gf w)ᴴ x y = (block (Gf w) y x)ᴴ := rfl
    rw [e, entrySq_conjTranspose, hTb, Matrix.transpose_apply]
  have hmem1 : w₁ ∈ ({w₁, w₂} : Set ℂ) := Set.mem_insert _ _
  have hmem2 : w₂ ∈ ({w₁, w₂} : Set ℂ) := Set.mem_insert_of_mem _ rfl
  -- each factor has its matrix `T` among `X⁺(w)` and its transpose
  have hfac : ∀ (up : Bool) (w : ℂ), w ∈ ({w₁, w₂} : Set ℂ) →
      ∃ TG, Factor (if up then Gf w else (Gf w)ᴴ) TG R h ∧ (TG = T w ∨ TG = (T w)ᵀ) := by
    intro up w hw
    cases up with
    | false => exact ⟨(T w)ᵀ, (hward w hw).2.2, Or.inr rfl⟩
    | true => exact ⟨T w, (hward w hw).2.1, Or.inl rfl⟩
  obtain ⟨T₁, hF1, hT1⟩ : ∃ TG, Factor G₁ TG R h ∧ (TG = T w₁ ∨ TG = (T w₁)ᵀ) := hfac up₁ w₁ hmem1
  obtain ⟨T₂, hF2, hT2⟩ : ∃ TG, Factor G₂ TG R h ∧ (TG = T w₂ ∨ TG = (T w₂)ᵀ) := hfac up₂ w₂ hmem2
  have hmemF : ∀ w, w ∈ ({w₁, w₂} : Set ℂ) → w ∈ ({w₁, w₂} : Finset ℂ) := fun w hw => by
    simpa using hw
  -- `T|f|` and `Tᵀ|f|` are at most `u_f`
  have huf : ∀ (f : Λ → ℂ) (w : ℂ), w ∈ ({w₁, w₂} : Set ℂ) → ∀ TG : Matrix Λ Λ ℝ, (TG = T w ∨ TG = (T w)ᵀ) →
      ∀ x, ∑ z, TG x z * ‖f z‖ ≤ uf f x ∧ ∑ z, TG z x * ‖f z‖ ≤ uf f x := by
    intro f w hw TG hTG x
    have hterm : ∀ v : ℂ, ((Xp v *ᵥ fun y => (‖f y‖ : ℂ)) x + ((Xp v)ᵀ *ᵥ fun y => (‖f y‖ : ℂ)) x).re
        = ∑ z, T v x z * ‖f z‖ + ∑ z, T v z x * ‖f z‖ := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hXT, Complex.add_re, Complex.re_sum,
        ← Complex.ofReal_mul, Complex.ofReal_re]
    have hnn1 : ∀ v : ℂ, 0 ≤ ∑ z, T v x z * ‖f z‖ := fun v =>
      Finset.sum_nonneg fun z _ => mul_nonneg (hT0 _ _ _) (norm_nonneg _)
    have hnn2 : ∀ v : ℂ, 0 ≤ ∑ z, T v z x * ‖f z‖ := fun v =>
      Finset.sum_nonneg fun z _ => mul_nonneg (hT0 _ _ _) (norm_nonneg _)
    have hle : ∑ z, T w x z * ‖f z‖ + ∑ z, T w z x * ‖f z‖ ≤ uf f x := by
      have e : uf f x = ∑ v ∈ ({w₁, w₂} : Finset ℂ), (∑ z, T v x z * ‖f z‖ + ∑ z, T v z x * ‖f z‖) :=
        Finset.sum_congr rfl fun v _ => hterm v
      rw [e]
      exact Finset.single_le_sum (f := fun v => ∑ z, T v x z * ‖f z‖ + ∑ z, T v z x * ‖f z‖)
        (fun v _ => add_nonneg (hnn1 v) (hnn2 v)) (hmemF w hw)
    have h1 := hnn1 w
    have h2 := hnn2 w
    rcases hTG with rfl | rfl
    · exact ⟨by linarith, by linarith⟩
    · simp only [Matrix.transpose_apply]
      exact ⟨by linarith, by linarith⟩
  have hufl2 : ∀ f : Λ → ℂ, √(∑ x, uf f x ^ 2) ≤ 16 * h ^ 2 * n2 f := by
    intro f
    have hX : ∀ z ∈ ({w₁, w₂} : Finset ℂ), ‖Xp z‖ ≤ 4 * h ^ 2 ∧ ‖(Xp z)ᵀ‖ ≤ 4 * h ^ 2 := by
      intro z hz
      have hz' : z ∈ ({w₁, w₂} : Set ℂ) := by simpa using hz
      have h1 : ‖Xp z‖ ≤ 4 * h ^ 2 := (hdata z hz').2.2
      have e : (Xp z)ᵀ = (Xp z)ᴴ := by
        ext x y
        rw [Matrix.transpose_apply, Matrix.conjTranspose_apply, hXT]
        exact (Complex.conj_ofReal _).symm
      exact ⟨h1, by rwa [e, Matrix.l2_opNorm_conjTranspose]⟩
    refine (uWeight_l2_le _ Finset.card_le_two Xp f (4 * h ^ 2) (by positivity) (fun z hz => (hX z hz).1)
      (fun z hz => (hX z hz).2)).trans_eq ?_
    change 4 * (4 * h ^ 2) * n2 f = 16 * h ^ 2 * n2 f
    ring
  -- the clauses for an ordered pair of factors
  have pair : ∀ (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (TA TB : Matrix Λ Λ ℝ) (wA wB : ℂ),
      Factor A TA R h → Factor B TB R h → wA ∈ ({w₁, w₂} : Set ℂ) → wB ∈ ({w₁, w₂} : Set ℂ) →
      (TA = T wA ∨ TA = (T wA)ᵀ) → (TB = T wB ∨ TB = (T wB)ᵀ) →
      (∀ f : Λ → ℂ,
        M3.normSchattenM M 2 (M3.productPhi A B f) ≤ R ^ 4 * h ^ 3 * n2 f ∧
        (∀ x y, M3.normSchattenM M 2 (block (M3.productPhi A B f) x y) ^ 2 ≤ M * uf f x * uf f y) ∧
        √(∑ x, uf f x ^ 2) ≤ 16 * h ^ 2 * n2 f) ∧
      ∀ f : Λ → ℂ, (∀ x, ‖f x‖ ≤ 1) →
        (∀ x, M3.normSchattenM M 2 (siteProj M x * M3.productPhi A B f) ≤ R ^ 4 * h ^ 3 ∧
          M3.normSchattenM M 2 (M3.productPhi A B f * siteProj M x) ≤ R ^ 4 * h ^ 3) ∧
        ∀ x y, matOpNorm (block (M3.productPhi A B f) x y) ≤ R ^ 4 * h ^ 2 := by
    intro A B TA TB wA wB hA hB hwA hwB hTA hTB
    refine ⟨fun f => ⟨product_norm_le hM hA hB hh f, fun x y => ?_, hufl2 f⟩, fun f hf =>
      ⟨fun x => ⟨product_left_le hM hA hB hh f hf x, product_right_le hM hA hB hh f hf x⟩,
        fun x y => product_block_norm_le hA hB hh f hf x y⟩⟩
    have h1 := (huf f wA hwA TA hTA x).1
    have h2 := (huf f wB hwB TB hTB y).2
    have n1 : 0 ≤ ∑ z, TA x z * ‖f z‖ :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hA.nonneg _ _) (norm_nonneg _)
    have n3 : 0 ≤ ∑ z, TB z y * ‖f z‖ :=
      Finset.sum_nonneg fun z _ => mul_nonneg (hB.nonneg _ _) (norm_nonneg _)
    rw [normSchattenM_two_eq, Real.sq_sqrt (mul_nonneg (by positivity) (entrySq_nonneg _)),
      inv_mul_le_iff₀ hM0]
    refine (product_block_entrySq_le hA hB f x y).trans ?_
    have h3 : (∑ z, TA x z * ‖f z‖) * (∑ z, TB z y * ‖f z‖) ≤ uf f x * uf f y :=
      mul_le_mul h1 h2 n3 (n1.trans h1)
    calc (M * ∑ z, TA x z * ‖f z‖) * (M * ∑ z, TB z y * ‖f z‖)
        = (M : ℝ) * (M * ((∑ z, TA x z * ‖f z‖) * (∑ z, TB z y * ‖f z‖))) := by ring
      _ ≤ (M : ℝ) * (M * (uf f x * uf f y)) := by gcongr
      _ = (M : ℝ) * (M * uf f x * uf f y) := by ring
  refine ⟨?_, ?_⟩
  · intro Φ hΦ
    rcases hΦ with rfl | hΦ
    · exact pair G₁ G₂ T₁ T₂ w₁ w₂ hF1 hF2 hmem1 hmem2 hT1 hT2
    · rw [Set.mem_singleton_iff] at hΦ
      subst hΦ
      exact pair G₂ G₁ T₂ T₁ w₂ w₁ hF2 hF1 hmem2 hmem1 hT2 hT1
  · intro hw h1 h2 𝒜
    have e1 : G₁ = Gf w₁ := ite_eq_left h1
    have hres := compressed (Gf w₁) (Xp w₁) (T w₁) (hXT w₁) (hTb w₁) hM (R ^ 2 * h ^ 2) (by positivity)
      (hward w₁ hmem1).1.1 (hward w₁ hmem1).1.2 𝒜
    exact hres

end QD.M3Products
