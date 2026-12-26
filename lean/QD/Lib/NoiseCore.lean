module

public import QD.Statements.M3.M3Noise
public import QD.Statements.M2.M2Bracket
public import QD.Statements.M2.M2Continuation
public import QD.Statements.M3.M3Products
public import QD.Statements.M2.M2CovarianceClaim
public import QD.Lib.Walk
public import QD.Lib.Resolvent
public import QD.Lib.Direction
public import QD.Lib.MatrixNorms
public import QD.Lib.SiteTrace
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Library: the estimates of Lemma 7.7 from the trace bound, the fourth-power sums and the product bounds

The weighted sums over a doubly stochastic kernel, the squared Hilbert–Schmidt sizes of blocks, the entries of `X'_ι f`, the trace bound
(7.28) from Lemma 6.5 and `M2CovarianceClaim` (for a bound `‖𝓘‖ + τ‖X⁺⁻‖ ≤ K`), and the three estimates of
Lemma 7.7 for one pair of resolvents.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder
open QD.Lib.Resolvent (blockSq blockSq_nonneg)

namespace QD.Lib.NoiseCore

/-! ### The weighted sums over a doubly stochastic kernel -/

section Sums

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The sum `M⁻¹ ∑_{y,y'} K_{yy'} g(y',x) p(x,y)` at one site `x`. -/
noncomputable def kerSum (M : ℕ) (K : σ → σ → ℝ) (g p : σ → σ → ℝ) (x : σ) : ℝ :=
  (M : ℝ)⁻¹ * ∑ y, ∑ y', K y y' * (g y' x * p x y)

variable {M : ℕ} {K g p : σ → σ → ℝ} {u : σ → ℝ} {υ h : ℝ}

lemma pointwise_bound (hM : 1 ≤ M) (hυ : 0 < υ) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hbc : b ≤ (M : ℝ) * c) : (M : ℝ)⁻¹ * (a * b) ≤ υ * b + υ⁻¹ * (a ^ 2 * c) := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hc : 0 ≤ c := nonneg_of_mul_nonneg_right (hb.trans hbc) hM0
  rcases le_or_gt a υ with h | h
  · have h1 : (M : ℝ)⁻¹ * (a * b) ≤ a * b := mul_le_of_le_one_left (mul_nonneg ha hb) (inv_le_one_of_one_le₀ hM')
    have h2 : a * b ≤ υ * b := mul_le_mul_of_nonneg_right h hb
    have h3 : 0 ≤ υ⁻¹ * (a ^ 2 * c) := mul_nonneg (inv_nonneg.2 hυ.le) (mul_nonneg (sq_nonneg _) hc)
    linarith
  · have h1 : a ≤ υ⁻¹ * a ^ 2 := by
      rw [inv_mul_eq_div, le_div_iff₀ hυ, pow_two]
      exact mul_le_mul_of_nonneg_left h.le ha
    have h2 : (M : ℝ)⁻¹ * (a * b) ≤ (M : ℝ)⁻¹ * (υ⁻¹ * a ^ 2 * ((M : ℝ) * c)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul h1 hbc hb (mul_nonneg (inv_nonneg.2 hυ.le) (sq_nonneg _)))
        (inv_nonneg.2 hM0.le)
    have h3 : (M : ℝ)⁻¹ * (υ⁻¹ * a ^ 2 * ((M : ℝ) * c)) = υ⁻¹ * (a ^ 2 * c) := by
      field_simp
    have h4 : 0 ≤ υ * b := mul_nonneg hυ.le hb
    linarith

omit [DecidableEq σ] in
/-- The bound at one site, for a uniform bound `P` of `p`. -/
lemma kerSum_row (hM : 1 ≤ M) (hυ : 0 < υ) (hK : ∀ y y', 0 ≤ K y y') (hKr : ∀ y, ∑ y', K y y' = 1)
    (hKs : ∀ y y', K y y' = K y' y) (hg : ∀ y x, 0 ≤ g y x) (hp : ∀ x y, 0 ≤ p x y)
    (hgcol : ∀ x, ∑ y, g y x ^ 2 ≤ (υ * h) ^ 2) {P : ℝ} (hP : ∀ x y, p x y ≤ P) (x : σ) :
    kerSum M K g p x ≤ υ * ∑ y, p x y + υ * h ^ 2 * P := by
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hP0 : 0 ≤ P := (hp x x).trans (hP x x)
  have hpt : ∀ y y', (M : ℝ)⁻¹ * (K y y' * (g y' x * p x y)) ≤
      K y y' * (υ * p x y) + K y y' * (υ⁻¹ * P * g y' x ^ 2) := by
    intro y y'
    have h1 : (M : ℝ)⁻¹ * (g y' x * p x y) ≤ υ * p x y + υ⁻¹ * (g y' x ^ 2 * P) :=
      pointwise_bound hM hυ (hg _ _) (hp _ _) ((hP x y).trans (le_mul_of_one_le_left hP0 hM'))
    have h2 := mul_le_mul_of_nonneg_left h1 (hK y y')
    calc (M : ℝ)⁻¹ * (K y y' * (g y' x * p x y)) = K y y' * ((M : ℝ)⁻¹ * (g y' x * p x y)) := by ring
      _ ≤ K y y' * (υ * p x y + υ⁻¹ * (g y' x ^ 2 * P)) := h2
      _ = _ := by ring
  have hcol : ∀ y', ∑ y, K y y' = 1 := fun y' => by simp_rw [hKs _ y']; exact hKr y'
  calc kerSum M K g p x = ∑ y, ∑ y', (M : ℝ)⁻¹ * (K y y' * (g y' x * p x y)) := by
        simp only [kerSum, Finset.mul_sum]
    _ ≤ ∑ y, ∑ y', (K y y' * (υ * p x y) + K y y' * (υ⁻¹ * P * g y' x ^ 2)) :=
        Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hpt y y'
    _ = υ * ∑ y, p x y + υ⁻¹ * P * ∑ y', g y' x ^ 2 := by
        simp only [Finset.sum_add_distrib]
        congr 1
        · simp_rw [← Finset.sum_mul, hKr, one_mul, ← Finset.mul_sum]
        · rw [Finset.sum_comm]
          simp_rw [← Finset.sum_mul, hcol, one_mul, ← Finset.mul_sum]
    _ ≤ υ * ∑ y, p x y + υ⁻¹ * P * (υ * h) ^ 2 := by
        gcongr
        exact hgcol x
    _ = υ * ∑ y, p x y + υ * h ^ 2 * P := by field_simp

omit [DecidableEq σ] in
/-- The bound summed over the sites: Schur's test against `u`. -/
lemma sum_kerSum_le (hM : 1 ≤ M) (hυ : 0 < υ) (hK : ∀ y y', 0 ≤ K y y') (hKr : ∀ y, ∑ y', K y y' = 1)
    (hKs : ∀ y y', K y y' = K y' y) (hg : ∀ y x, 0 ≤ g y x) (hp : ∀ x y, 0 ≤ p x y)
    (hgrow : ∀ y, ∑ x, g y x ^ 2 ≤ (υ * h) ^ 2) (hgcol : ∀ x, ∑ y, g y x ^ 2 ≤ (υ * h) ^ 2)
    (hpu : ∀ x y, p x y ≤ (M : ℝ) * (u x * u y)) :
    ∑ x, kerSum M K g p x ≤ υ * ∑ x, ∑ y, p x y + υ * h ^ 2 * ∑ x, u x ^ 2 := by
  have hpt : ∀ x y y', (M : ℝ)⁻¹ * (K y y' * (g y' x * p x y)) ≤
      K y y' * (υ * p x y) + υ⁻¹ / 2 * (K y y' * (g y' x ^ 2 * u x ^ 2)) +
        υ⁻¹ / 2 * (K y y' * (g y' x ^ 2 * u y ^ 2)) := by
    intro x y y'
    have h1 : (M : ℝ)⁻¹ * (g y' x * p x y) ≤ υ * p x y + υ⁻¹ * (g y' x ^ 2 * (u x * u y)) :=
      pointwise_bound hM hυ (hg _ _) (hp _ _) (hpu x y)
    have h2 : u x * u y ≤ (u x ^ 2 + u y ^ 2) / 2 := by nlinarith only [sq_nonneg (u x - u y)]
    have h3 : υ⁻¹ * (g y' x ^ 2 * (u x * u y)) ≤ υ⁻¹ * (g y' x ^ 2 * ((u x ^ 2 + u y ^ 2) / 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)) (inv_nonneg.2 hυ.le)
    have h4 := mul_le_mul_of_nonneg_left (h1.trans (by linarith [h3] :
      υ * p x y + υ⁻¹ * (g y' x ^ 2 * (u x * u y)) ≤
        υ * p x y + υ⁻¹ * (g y' x ^ 2 * ((u x ^ 2 + u y ^ 2) / 2)))) (hK y y')
    calc (M : ℝ)⁻¹ * (K y y' * (g y' x * p x y)) = K y y' * ((M : ℝ)⁻¹ * (g y' x * p x y)) := by ring
      _ ≤ K y y' * (υ * p x y + υ⁻¹ * (g y' x ^ 2 * ((u x ^ 2 + u y ^ 2) / 2))) := h4
      _ = _ := by ring
  have hcol : ∀ y', ∑ y, K y y' = 1 := fun y' => by simp_rw [hKs _ y']; exact hKr y'
  have e1 : ∑ x, ∑ y, ∑ y', K y y' * (υ * p x y) = υ * ∑ x, ∑ y, p x y := by
    simp_rw [← Finset.sum_mul, hKr, one_mul, ← Finset.mul_sum]
  have e2 : ∑ x, ∑ y, ∑ y', K y y' * (g y' x ^ 2 * u x ^ 2) ≤ (υ * h) ^ 2 * ∑ x, u x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol, one_mul, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hgcol x) (sq_nonneg _)
  have e3 : ∑ x, ∑ y, ∑ y', K y y' * (g y' x ^ 2 * u y ^ 2) ≤ (υ * h) ^ 2 * ∑ x, u x ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    rw [Finset.sum_comm]
    have : ∀ y', ∑ x, K y y' * (g y' x ^ 2 * u y ^ 2) = K y y' * ((∑ x, g y' x ^ 2) * u y ^ 2) := by
      intro y'
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    simp_rw [this]
    calc ∑ y', K y y' * ((∑ x, g y' x ^ 2) * u y ^ 2) ≤ ∑ y', K y y' * ((υ * h) ^ 2 * u y ^ 2) :=
          Finset.sum_le_sum fun y' _ => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hgrow y') (sq_nonneg _)) (hK _ _)
      _ = (υ * h) ^ 2 * u y ^ 2 := by rw [← Finset.sum_mul, hKr, one_mul]
  calc ∑ x, kerSum M K g p x = ∑ x, ∑ y, ∑ y', (M : ℝ)⁻¹ * (K y y' * (g y' x * p x y)) := by
        simp only [kerSum, Finset.mul_sum]
    _ ≤ ∑ x, ∑ y, ∑ y', (K y y' * (υ * p x y) + υ⁻¹ / 2 * (K y y' * (g y' x ^ 2 * u x ^ 2)) +
          υ⁻¹ / 2 * (K y y' * (g y' x ^ 2 * u y ^ 2))) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ => hpt x y y'
    _ = υ * ∑ x, ∑ y, p x y + υ⁻¹ / 2 * (∑ x, ∑ y, ∑ y', K y y' * (g y' x ^ 2 * u x ^ 2)) +
          υ⁻¹ / 2 * (∑ x, ∑ y, ∑ y', K y y' * (g y' x ^ 2 * u y ^ 2)) := by
        rw [← e1]
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ υ * ∑ x, ∑ y, p x y + υ⁻¹ / 2 * ((υ * h) ^ 2 * ∑ x, u x ^ 2) +
          υ⁻¹ / 2 * ((υ * h) ^ 2 * ∑ x, u x ^ 2) := by
        gcongr
    _ = υ * ∑ x, ∑ y, p x y + υ * h ^ 2 * ∑ x, u x ^ 2 := by
        field_simp
        ring

end Sums

/-! ### Squared Hilbert–Schmidt sizes -/

section Entries

variable {m n o : Type*} [Fintype m] [Fintype n] [Fintype o]

/-- The sum of the squared entries. -/
noncomputable def sqSum (A : Matrix m n ℂ) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

lemma sqSum_nonneg (A : Matrix m n ℂ) : 0 ≤ sqSum A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma norm_sum_mul_sq_le (a b : n → ℂ) : ‖∑ i, a i * b i‖ ^ 2 ≤ (∑ i, ‖a i‖ ^ 2) * ∑ i, ‖b i‖ ^ 2 := by
  have h1 : ‖∑ i, a i * b i‖ ≤ ∑ i, ‖a i‖ * ‖b i‖ :=
    (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => norm_mul _ _)
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

lemma sqSum_mul_le (A : Matrix m n ℂ) (B : Matrix n o ℂ) : sqSum (A * B) ≤ sqSum A * sqSum B := by
  unfold sqSum
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_comm (f := fun a j => ‖B a j‖ ^ 2), Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => norm_sum_mul_sq_le (fun k => A i k) (fun k => B k j)

lemma norm_trace_mul_sq_le (A : Matrix m n ℂ) (B : Matrix n m ℂ) : ‖(A * B).trace‖ ^ 2 ≤ sqSum A * sqSum B := by
  have h : (A * B).trace = ∑ p : m × n, A p.1 p.2 * B p.2 p.1 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h]
  refine (norm_sum_mul_sq_le _ _).trans_eq ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  unfold sqSum
  rw [Finset.sum_comm (f := fun a b => ‖B b a‖ ^ 2)]

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [Fintype σ] [DecidableEq σ] in
lemma sqSum_block (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (hM : 1 ≤ M) :
    sqSum (block G x y) = M * blockSq G x y := by
  have hM0 : (M : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 hM)
  unfold blockSq sqSum block
  rw [mul_inv_cancel_left₀ hM0]

omit [Fintype σ] [DecidableEq σ] in
lemma blockSq_conjTranspose (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    blockSq Gᴴ x y = blockSq G y x := by
  unfold blockSq
  rw [Finset.sum_comm]
  simp only [Matrix.conjTranspose_apply, norm_star]

lemma normSchattenM_two_sq (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) :
    M3.normSchattenM M 2 Y ^ 2 = ∑ x, ∑ y, blockSq Y x y := by
  have hh := Matrix.isHermitian_conjTranspose_mul_self Y
  have he : ∀ i, 0 ≤ hh.eigenvalues i := Matrix.eigenvalues_conjTranspose_mul_self_nonneg Y
  have hsum : ∑ i, hh.eigenvalues i = sqSum Y := by
    have h1 := hh.trace_eq_sum_eigenvalues
    have h2 : (Yᴴ * Y).trace = ((sqSum Y : ℝ) : ℂ) := by
      simp only [sqSum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, Complex.conj_mul']
      push_cast
      exact Finset.sum_comm
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa using h3.symm
  have hb : ∑ x, ∑ y, blockSq Y x y = (M : ℝ)⁻¹ * sqSum Y := by
    unfold blockSq sqSum
    simp only [← Finset.mul_sum, Fintype.sum_prod_type]
    congr 1
    exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
  unfold M3.normSchattenM
  rw [hb, ← hsum]
  have e : ∀ i, hh.eigenvalues i ^ ((2 : ℝ) / 2) = hh.eigenvalues i := fun i => by
    rw [div_self two_ne_zero, Real.rpow_one]
  simp only [e]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun i _ => he i)

lemma blockSq_siteProj_mul (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x a b : σ) :
    blockSq (siteProj M x * Y) a b = if a = x then blockSq Y a b else 0 := by
  unfold blockSq siteProj
  simp only [Matrix.diagonal_mul]
  split_ifs <;> simp

lemma blockSq_mul_siteProj (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x a b : σ) :
    blockSq (Y * siteProj M x) a b = if b = x then blockSq Y a b else 0 := by
  unfold blockSq siteProj
  simp only [Matrix.mul_diagonal]
  split_ifs <;> simp

lemma normSchattenM_siteProj_mul_sq (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    M3.normSchattenM M 2 (siteProj M x * Y) ^ 2 = ∑ y, blockSq Y x y := by
  rw [normSchattenM_two_sq]
  simp only [blockSq_siteProj_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

lemma normSchattenM_mul_siteProj_sq (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    M3.normSchattenM M 2 (Y * siteProj M x) ^ 2 = ∑ y, blockSq Y y x := by
  rw [normSchattenM_two_sq]
  simp only [blockSq_mul_siteProj, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype σ] [DecidableEq σ] in
lemma blockSq_le_sq (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) (hM : 1 ≤ M) {c : ℝ}
    (h : matOpNorm (block G x y) ≤ c) : blockSq G x y ≤ c ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hop : ‖block G x y‖ ≤ c := by
    have e : matOpNorm (block G x y) = ‖block G x y‖ := by rw [Matrix.cstar_norm_def]; rfl
    rwa [← e]
  have hcol : ∀ b, ∑ a, ‖block G x y a b‖ ^ 2 ≤ c ^ 2 := by
    intro b
    have h1 := QD.Lib.MatrixNorms.sum_norm_sq_mulVec_le (block G x y) (Pi.single b 1)
    have h2 : ∑ j : Fin M, ‖(Pi.single b 1 : Fin M → ℂ) j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single b (fun j _ hj => by simp [hj]) (by simp)]
      simp
    rw [h2, mul_one] at h1
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at h1
    exact h1.trans (pow_le_pow_left₀ (norm_nonneg _) hop 2)
  have h3 : sqSum (block G x y) ≤ M * c ^ 2 := by
    unfold sqSum
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun b _ => hcol b).trans_eq ?_
    simp
  rw [sqSum_block G x y hM] at h3
  exact le_of_mul_le_mul_left h3 hM0

omit [DecidableEq σ] in
/-- (7.1) for the squared block norms: the column sums of their squares. -/
lemma sum_blockSq_sq_le (G : Matrix (σ × Fin M) (σ × Fin M) ℂ) (hM : 1 ≤ M) {c : ℝ}
    (h : ∀ x₀ : σ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ → √(∑ x, M3.columnWeight G x₀ ψ x ^ 2) ≤ c) (x₀ : σ) :
    ∑ x, blockSq G x x₀ ^ 2 ≤ c ^ 2 := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hunit : ∀ a : Fin M, M3.IsUnitVec (Pi.single a 1 : Fin M → ℂ) := by
    intro a
    unfold M3.IsUnitVec M3.euclidNormSq
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [hj]) (by simp)]
    simp
  have hw : ∀ x, blockSq G x x₀ = (M : ℝ)⁻¹ * ∑ a, M3.columnWeight G x₀ (Pi.single a 1) x := by
    intro x
    unfold blockSq M3.columnWeight M3.euclidNormSq
    rw [Finset.sum_comm]
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, block]
  have h1 : ∀ a : Fin M, ∑ x, M3.columnWeight G x₀ (Pi.single a 1) x ^ 2 ≤ c ^ 2 := by
    intro a
    have h2 := h x₀ _ (hunit a)
    have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    rwa [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at h3
  have h4 : ∀ x, blockSq G x x₀ ^ 2 ≤ (M : ℝ)⁻¹ * ∑ a, M3.columnWeight G x₀ (Pi.single a 1) x ^ 2 := by
    intro x
    have h5 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun a : Fin M => M3.columnWeight G x₀ (Pi.single a 1) x)
    rw [Finset.card_univ, Fintype.card_fin] at h5
    rw [hw, mul_pow]
    refine (mul_le_mul_of_nonneg_left h5 (sq_nonneg _)).trans_eq ?_
    field_simp
  refine (Finset.sum_le_sum fun x _ => h4 x).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h1 a) (inv_nonneg.2 hM0.le)).trans_eq ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM0.ne']

lemma block_mul_siteProj_mul (A B : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y y' : σ) :
    block (A * siteProj M x * B) y' y = block A y' x * block B x y := by
  ext a b
  have h : (A * siteProj M x * B) (y', a) (y, b) = ∑ c, A (y', a) (x, c) * B (x, c) (y, b) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    unfold siteProj
    simp only [Matrix.mul_diagonal, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_irrel,
      Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact h

lemma siteTrace_eq_trace (Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x : σ) :
    siteTrace Y x = (M : ℂ)⁻¹ * (siteProj M x * Y).trace := by
  unfold siteTrace siteProj Matrix.trace
  simp only [Matrix.diag_apply, Matrix.diagonal_mul, Fintype.sum_prod_type, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]

omit [Fintype σ] [DecidableEq σ] in
lemma normSchattenM_block_sq (Φ : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    M3.normSchattenM M 2 (block Φ x y) ^ 2 = blockSq Φ x y := by
  have hMr : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hh := Matrix.isHermitian_conjTranspose_mul_self (block Φ x y)
  have hsum : ∑ i, hh.eigenvalues i = sqSum (block Φ x y) := by
    have h1 := hh.trace_eq_sum_eigenvalues
    have h2 : ((block Φ x y)ᴴ * block Φ x y).trace = ((sqSum (block Φ x y) : ℝ) : ℂ) := by
      simp only [sqSum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        RCLike.star_def, Complex.conj_mul']
      push_cast
      exact Finset.sum_comm
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simpa using h3.symm
  have e : ∀ i, hh.eigenvalues i ^ ((2 : ℝ) / 2) = hh.eigenvalues i := fun i => by
    rw [div_self two_ne_zero, Real.rpow_one]
  unfold M3.normSchattenM
  simp only [e]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt, hsum]
  · rfl
  · exact mul_nonneg (inv_nonneg.2 hMr)
      (Finset.sum_nonneg fun i _ => Matrix.eigenvalues_conjTranspose_mul_self_nonneg _ i)

end Entries

/-! ### The entries of `X'_ι f` -/

section Noise

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma twoRes_neg_left (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes (-A) B = -twoRes A B := by
  ext x y
  simp [twoRes, Finset.sum_neg_distrib]

lemma twoRes_neg_right (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes A (-B) = -twoRes A B := by
  ext x y
  simp [twoRes, Finset.sum_neg_distrib]

lemma pairNoise_mulVec (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) (f : Λ → ℂ) (x : Λ) :
    (pairNoise S s G₁ G₂ ι *ᵥ f) x =
      -((M : ℂ)⁻¹ * (M3.productPhi G₁ G₂ f * siteProj M x * G₁ * modDirection S s G₁ (direction S ι)).trace +
        (M : ℂ)⁻¹ * (G₂ * siteProj M x * M3.productPhi G₁ G₂ f * modDirection S s G₂ (direction S ι)).trace) := by
  unfold pairNoise resolventNoise M3.productPhi
  set V₁ := modDirection S s G₁ (direction S ι)
  set V₂ := modDirection S s G₂ (direction S ι)
  rw [twoRes_neg_left, twoRes_neg_right, Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.neg_mulVec, Pi.add_apply,
    Pi.neg_apply, Pi.neg_apply, ← QD.Lib.siteTrace_mul_orbDiag_mul, ← QD.Lib.siteTrace_mul_orbDiag_mul,
    siteTrace_eq_trace, siteTrace_eq_trace, neg_add]
  have e1 : (siteProj M x * (G₁ * V₁ * G₁ * orbDiag f * G₂)).trace =
      (G₁ * orbDiag f * G₂ * siteProj M x * G₁ * V₁).trace := by
    have := Matrix.trace_mul_comm (siteProj M x * G₁ * V₁) (G₁ * orbDiag f * G₂)
    simpa only [Matrix.mul_assoc] using this
  have e2 : (siteProj M x * (G₁ * orbDiag f * (G₂ * V₂ * G₂))).trace =
      (G₂ * siteProj M x * (G₁ * orbDiag f * G₂) * V₂).trace := by
    have := Matrix.trace_mul_comm (siteProj M x * (G₁ * orbDiag f * G₂) * V₂) G₂
    simpa only [Matrix.mul_assoc] using this
  rw [e1, e2]

lemma pairNoise_transpose (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (ι : CubeDirection Λ M) : (pairNoise S s G₁ G₂ ι)ᵀ = pairNoise S s G₂ G₁ ι := by
  unfold pairNoise
  rw [Matrix.transpose_add, ← QD.Lib.twoRes_swap, ← QD.Lib.twoRes_swap, add_comm]

/-- (7.28) for the directions `V`, with constant `C`: stated for `Y` with rank-like blocks, bounded by
`M g(y',x) p(x,y) M`. -/
def TraceBound (S : Matrix Λ Λ ℝ) (C : ℝ) (V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    ∑ ι, ‖(Y * V ι).trace‖ ^ 2 ≤
      C * (M : ℝ)⁻¹ * (∑ y : Λ, ∑ y' : Λ, S y y' * sqSum (block Y y' y) + ∑ y : Λ, ‖(block Y y y).trace‖ ^ 2)

lemma TraceBound.conjTranspose {S : Matrix Λ Λ ℝ} (hS : ∀ x y, S x y = S y x) {C : ℝ}
    {V W : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : TraceBound S C V)
    (hW : ∀ ι, W ι = (V ι)ᴴ) : TraceBound S C W := by
  intro Y
  have e1 : ∀ ι, ‖(Y * W ι).trace‖ = ‖(Yᴴ * V ι).trace‖ := by
    intro ι
    have : (Y * W ι).trace = star (Yᴴ * V ι).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.trace_mul_comm, hW]
    rw [this, norm_star]
  have e2 : ∀ y y', sqSum (block Yᴴ y' y) = sqSum (block Y y y') := by
    intro y y'
    unfold sqSum block
    rw [Finset.sum_comm]
    simp only [Matrix.conjTranspose_apply, norm_star]
  have e3 : ∀ y, ‖(block Yᴴ y y).trace‖ = ‖(block Y y y).trace‖ := by
    intro y
    have : block Yᴴ y y = (block Y y y)ᴴ := rfl
    rw [this, Matrix.trace_conjTranspose, norm_star]
  have e4 : ∑ y : Λ, ∑ y' : Λ, S y y' * sqSum (block Yᴴ y' y) =
      ∑ y : Λ, ∑ y' : Λ, S y y' * sqSum (block Y y' y) := by
    simp only [e2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => by rw [hS]
  have e5 : ∑ y : Λ, ‖(block Yᴴ y y).trace‖ ^ 2 = ∑ y : Λ, ‖(block Y y y).trace‖ ^ 2 :=
    Finset.sum_congr rfl fun y _ => by rw [e3 y]
  simp only [e1]
  rw [← e4, ← e5]
  exact h Yᴴ

/-- The sum of squares of one of the two contributions, from the trace bound and the factorized blocks. -/
lemma sum_contribution_le {S : Matrix Λ Λ ℝ} (hM : 1 ≤ M) {C : ℝ} (hC : 0 ≤ C)
    {V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : TraceBound S C V)
    (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g p : Λ → Λ → ℝ) (x : Λ)
    (hsum : ∑ y : Λ, ∑ y' : Λ, S y y' * sqSum (block Y y' y) ≤
      (M : ℝ) ^ 2 * ∑ y : Λ, ∑ y' : Λ, S y y' * (g y' x * p x y))
    (hdiag : ∀ y, ‖(block Y y y).trace‖ ^ 2 ≤ (M : ℝ) ^ 2 * (g y x * p x y))
    (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, ‖(M : ℂ)⁻¹ * (Y * V ι).trace‖ ^ 2 ≤
      C * (kerSum M S g p x + kerSum M (fun y y' => if y = y' then 1 else 0) g p x) := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : ∀ ι, ‖(M : ℂ)⁻¹ * (Y * V ι).trace‖ ^ 2 = ((M : ℝ)⁻¹) ^ 2 * ‖(Y * V ι).trace‖ ^ 2 := by
    intro ι
    rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  simp only [e, ← Finset.mul_sum]
  have h1 : ∑ ι ∈ D, ‖(Y * V ι).trace‖ ^ 2 ≤ ∑ ι, ‖(Y * V ι).trace‖ ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have h2 : ∑ y : Λ, ‖(block Y y y).trace‖ ^ 2 ≤ (M : ℝ) ^ 2 * ∑ y : Λ, g y x * p x y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hdiag y
  have h3 := h1.trans ((h Y).trans
    (mul_le_mul_of_nonneg_left (add_le_add hsum h2) (mul_nonneg hC (inv_nonneg.2 hM0.le))))
  refine (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans_eq ?_
  have e2 : kerSum M (fun y y' => if y = y' then 1 else 0) g p x = (M : ℝ)⁻¹ * ∑ y : Λ, g y x * p x y := by
    simp only [kerSum, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [e2]
  unfold kerSum
  field_simp

/-- Both contributions to `(X'_ι f)_x`. -/
lemma sum_noise_entry_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hSs : ∀ x y, S x y = S y x) (s : ℝ)
    (hM : 1 ≤ M) {C : ℝ} (hC : 0 ≤ C) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (h₁ : TraceBound S C fun ι => modDirection S s G₁ (direction S ι))
    (h₂ : TraceBound S C fun ι => modDirection S s G₂ (direction S ι))
    (f : Λ → ℂ) (x : Λ) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, ‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 ≤
      2 * C * (kerSum M S (fun y x => blockSq G₁ x y) (fun x y => blockSq (M3.productPhi G₁ G₂ f) y x) x +
          kerSum M (fun y y' => if y = y' then 1 else 0) (fun y x => blockSq G₁ x y)
            (fun x y => blockSq (M3.productPhi G₁ G₂ f) y x) x) +
      2 * C * (kerSum M S (fun y x => blockSq G₂ y x) (fun x y => blockSq (M3.productPhi G₁ G₂ f) x y) x +
          kerSum M (fun y y' => if y = y' then 1 else 0) (fun y x => blockSq G₂ y x)
            (fun x y => blockSq (M3.productPhi G₁ G₂ f) x y) x) := by
  set Φ := M3.productPhi G₁ G₂ f with hΦ
  have hsq : ∀ a b : ℂ, ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    intro a b
    rw [norm_neg]
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    nlinarith only [h1, sq_nonneg (‖a‖ - ‖b‖)]
  have c1 := sum_contribution_le hM hC h₁ (Φ * siteProj M x * G₁) (fun y x => blockSq G₁ x y)
    (fun x y => blockSq Φ y x) x (by
      have hterm : ∀ y y' : Λ, sqSum (block (Φ * siteProj M x * G₁) y' y) ≤
          (M : ℝ) ^ 2 * (blockSq G₁ x y * blockSq Φ y' x) := by
        intro y y'
        rw [block_mul_siteProj_mul]
        refine (sqSum_mul_le _ _).trans_eq ?_
        rw [sqSum_block _ _ _ hM, sqSum_block _ _ _ hM]
        ring
      refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
        mul_le_mul_of_nonneg_left (hterm y y') (hS y y')).trans_eq ?_
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [hSs y' y]
      ring) (fun y => by
      rw [block_mul_siteProj_mul]
      refine (norm_trace_mul_sq_le _ _).trans_eq ?_
      rw [sqSum_block _ _ _ hM, sqSum_block _ _ _ hM]
      ring) D
  have c2 := sum_contribution_le hM hC h₂ (G₂ * siteProj M x * Φ) (fun y x => blockSq G₂ y x)
    (fun x y => blockSq Φ x y) x (by
      have hterm : ∀ y y' : Λ, sqSum (block (G₂ * siteProj M x * Φ) y' y) ≤
          (M : ℝ) ^ 2 * (blockSq G₂ y' x * blockSq Φ x y) := by
        intro y y'
        rw [block_mul_siteProj_mul]
        refine (sqSum_mul_le _ _).trans_eq ?_
        rw [sqSum_block _ _ _ hM, sqSum_block _ _ _ hM]
        ring
      refine (Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun y' _ =>
        mul_le_mul_of_nonneg_left (hterm y y') (hS y y')).trans_eq ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun y' _ => by ring) (fun y => by
      rw [block_mul_siteProj_mul]
      refine (norm_trace_mul_sq_le _ _).trans_eq ?_
      rw [sqSum_block _ _ _ hM, sqSum_block _ _ _ hM]
      ring) D
  refine (Finset.sum_le_sum fun ι _ => ?_).trans (?_ :
    ∑ ι ∈ D, (2 * ‖(M : ℂ)⁻¹ * (Φ * siteProj M x * G₁ * modDirection S s G₁ (direction S ι)).trace‖ ^ 2 +
      2 * ‖(M : ℂ)⁻¹ * (G₂ * siteProj M x * Φ * modDirection S s G₂ (direction S ι)).trace‖ ^ 2) ≤ _)
  · rw [pairNoise_mulVec, ← hΦ]
    exact hsq _ _
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    nlinarith only [c1, c2]

/-- The column and row sums of the squared block norms. -/
def FourthSums (c : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  (∀ x₀ : Λ, ∑ x, blockSq G x x₀ ^ 2 ≤ c ^ 2) ∧ ∀ x : Λ, ∑ x₀, blockSq G x x₀ ^ 2 ≤ c ^ 2

lemma fourthSums_of_hyp {υ h : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hM : 1 ≤ M)
    (hG : M3.FourthPowerHyp υ h G) : FourthSums (υ * h) G ∧ FourthSums (υ * h) Gᴴ := by
  have h1 := sum_blockSq_sq_le G hM (hG G (Set.mem_insert _ _))
  have h2 := sum_blockSq_sq_le Gᴴ hM (hG Gᴴ (Set.mem_insert_of_mem _ rfl))
  have h3 : ∀ x : Λ, ∑ x₀, blockSq G x x₀ ^ 2 ≤ (υ * h) ^ 2 := fun x => by
    refine le_of_eq_of_le ?_ (h2 x)
    exact Finset.sum_congr rfl fun y _ => by rw [blockSq_conjTranspose]
  refine ⟨⟨h1, h3⟩, h2, fun x => ?_⟩
  refine le_of_eq_of_le ?_ (h1 x)
  exact Finset.sum_congr rfl fun y _ => by rw [blockSq_conjTranspose]

variable {S : Matrix Λ Λ ℝ} {s C υ h : ℝ} {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

/-- The Euclidean bound `∑_ι ‖X'_ι f‖₂²`. -/
lemma sum_noise_euclid_le (hS : ∀ x y, 0 ≤ S x y) (hSs : ∀ x y, S x y = S y x) (hSr : ∀ x, ∑ y, S x y = 1)
    (hM : 1 ≤ M) (hC : 0 ≤ C) (hυ : 0 < υ)
    (h₁ : TraceBound S C fun ι => modDirection S s G₁ (direction S ι))
    (h₂ : TraceBound S C fun ι => modDirection S s G₂ (direction S ι))
    (F₁ : FourthSums (υ * h) G₁) (F₂ : FourthSums (υ * h) G₂) (f : Λ → ℂ) {u : Λ → ℝ}
    (hpu : ∀ x y, blockSq (M3.productPhi G₁ G₂ f) x y ≤ (M : ℝ) * (u x * u y)) {A : ℝ}
    (hA : ∑ x, ∑ y, blockSq (M3.productPhi G₁ G₂ f) x y ≤ A) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) ≤ 8 * C * (υ * A + υ * h ^ 2 * ∑ x, u x ^ 2) := by
  set Φ := M3.productPhi G₁ G₂ f with hΦ
  have key : ∀ (g p : Λ → Λ → ℝ), (∀ y x, 0 ≤ g y x) → (∀ x y, 0 ≤ p x y) →
      (∀ y, ∑ x, g y x ^ 2 ≤ (υ * h) ^ 2) → (∀ x, ∑ y, g y x ^ 2 ≤ (υ * h) ^ 2) →
      (∀ x y, p x y ≤ (M : ℝ) * (u x * u y)) → (∑ x, ∑ y, p x y ≤ A) →
      ∑ x, (kerSum M S g p x + kerSum M (fun y y' => if y = y' then 1 else 0) g p x) ≤
        2 * (υ * A + υ * h ^ 2 * ∑ x, u x ^ 2) := by
    intro g p hg hp hgr hgc hpu' hpA
    have k1 := sum_kerSum_le hM hυ hS hSr hSs hg hp hgr hgc hpu'
    have k2 := sum_kerSum_le (K := fun y y' : Λ => if y = y' then (1 : ℝ) else 0) hM hυ
      (fun y y' => by positivity) (fun y => by simp) (fun y y' => by simp only [eq_comm]) hg hp hgr hgc hpu'
    have k3 : υ * ∑ x, ∑ y, p x y ≤ υ * A := mul_le_mul_of_nonneg_left hpA hυ.le
    rw [Finset.sum_add_distrib]
    linarith only [k1, k2, k3]
  have t1 := key (fun y x => blockSq G₁ x y) (fun x y => blockSq Φ y x) (fun _ _ => blockSq_nonneg _ _ _)
    (fun _ _ => blockSq_nonneg _ _ _) F₁.1 F₁.2 (fun x y => by rw [mul_comm (u x)]; exact hpu y x)
    (by rw [Finset.sum_comm]; exact hA)
  have t2 := key (fun y x => blockSq G₂ y x) (fun x y => blockSq Φ x y) (fun _ _ => blockSq_nonneg _ _ _)
    (fun _ _ => blockSq_nonneg _ _ _) F₂.2 F₂.1 hpu hA
  have hx := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => sum_noise_entry_le hS hSs s hM hC G₁ G₂ h₁ h₂ f x D
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hx
  have hswap : ∑ ι ∈ D, M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) =
      ∑ x, ∑ ι ∈ D, ‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 := Finset.sum_comm
  rw [hswap]
  refine hx.trans ?_
  have m1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg zero_le_two hC)
  have m2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg zero_le_two hC)
  linarith only [m1, m2]

/-- The bound of `∑_ι |(X'_ι f)_x|²` at one site. -/
lemma sum_noise_site_le (hS : ∀ x y, 0 ≤ S x y) (hSs : ∀ x y, S x y = S y x) (hSr : ∀ x, ∑ y, S x y = 1)
    (hM : 1 ≤ M) (hC : 0 ≤ C) (hυ : 0 < υ)
    (h₁ : TraceBound S C fun ι => modDirection S s G₁ (direction S ι))
    (h₂ : TraceBound S C fun ι => modDirection S s G₂ (direction S ι))
    (F₁ : FourthSums (υ * h) G₁) (F₂ : FourthSums (υ * h) G₂) (f : Λ → ℂ) (x : Λ) {P A : ℝ}
    (hP : ∀ x y, blockSq (M3.productPhi G₁ G₂ f) x y ≤ P)
    (hr : ∑ y, blockSq (M3.productPhi G₁ G₂ f) x y ≤ A)
    (hc : ∑ y, blockSq (M3.productPhi G₁ G₂ f) y x ≤ A) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, ‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 ≤ 8 * C * (υ * A + υ * h ^ 2 * P) := by
  set Φ := M3.productPhi G₁ G₂ f with hΦ
  have key : ∀ (g p : Λ → Λ → ℝ), (∀ y x, 0 ≤ g y x) → (∀ x y, 0 ≤ p x y) →
      (∀ x, ∑ y, g y x ^ 2 ≤ (υ * h) ^ 2) → (∀ x y, p x y ≤ P) → (∑ y, p x y ≤ A) →
      kerSum M S g p x + kerSum M (fun y y' => if y = y' then 1 else 0) g p x ≤
        2 * (υ * A + υ * h ^ 2 * P) := by
    intro g p hg hp hgc hpP hpA
    have k1 := kerSum_row hM hυ hS hSr hSs hg hp hgc hpP x
    have k2 := kerSum_row (K := fun y y' : Λ => if y = y' then (1 : ℝ) else 0) hM hυ
      (fun y y' => by positivity) (fun y => by simp) (fun y y' => by simp only [eq_comm]) hg hp hgc hpP x
    have k3 : υ * ∑ y, p x y ≤ υ * A := mul_le_mul_of_nonneg_left hpA hυ.le
    linarith only [k1, k2, k3]
  have t1 := key (fun y x => blockSq G₁ x y) (fun x y => blockSq Φ y x) (fun _ _ => blockSq_nonneg _ _ _)
    (fun _ _ => blockSq_nonneg _ _ _) F₁.2 (fun x y => hP y x) hc
  have t2 := key (fun y x => blockSq G₂ y x) (fun x y => blockSq Φ x y) (fun _ _ => blockSq_nonneg _ _ _)
    (fun _ _ => blockSq_nonneg _ _ _) F₂.1 hP hr
  have hx := sum_noise_entry_le hS hSs s hM hC G₁ G₂ h₁ h₂ f x D
  refine hx.trans ?_
  have m1 := mul_le_mul_of_nonneg_left t1 (mul_nonneg zero_le_two hC)
  have m2 := mul_le_mul_of_nonneg_left t2 (mul_nonneg zero_le_two hC)
  linarith only [m1, m2]

end Noise

/-! ### The trace bound from Lemma 6.5 and `M2CovarianceClaim` -/

lemma traceBound_of {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {s Cb : ℝ} (hCb : 0 < Cb)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hcov : ∀ (b : Root Λ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      ∑ ι : CubeDirection Λ M with ι.root = b, ‖(Z * direction S ι).trace‖ ^ 2 =
        (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z y x) ^ 2)
    (hsum : ∑ b : Root Λ, rootMatrix S b = S)
    (hdiag : ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ ι : CubeDirection Λ M,
          ‖(Z' * (((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι)))).trace‖ ^ 2 ≤
        Cb * (M : ℝ)⁻¹ * ∑ x : Λ, ‖(block Z' x x).trace‖ ^ 2)
    (hS : ∀ x y, 0 ≤ S x y) :
    TraceBound S (2 * (Cb + 1)) fun ι => modDirection S s G (direction S ι) := by
  intro Y
  have hsq : ∀ Z : Matrix (Fin M) (Fin M) ℂ, hsNorm Z ^ 2 = sqSum Z := by
    intro Z
    rw [hsNorm, Real.sq_sqrt]
    · rfl
    · exact sqSum_nonneg Z
  have h1 : ∑ ι : CubeDirection Λ M, ‖(Y * direction S ι).trace‖ ^ 2 =
      (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * sqSum (block Y y x) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun ι : CubeDirection Λ M => ι.root)]
    simp only [hcov, ← Finset.mul_sum, hsq]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    have e := congrFun (congrFun hsum x) y
    rw [Matrix.sum_apply] at e
    exact e
  have h2 := hdiag Y
  have h3 : ∀ ι : CubeDirection Λ M, ‖(Y * modDirection S s G (direction S ι)).trace‖ ^ 2 ≤
      2 * ‖(Y * direction S ι).trace‖ ^ 2 +
        2 * ‖(Y * (((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι)))).trace‖ ^ 2 := by
    intro ι
    unfold modDirection
    rw [Matrix.mul_sub, Matrix.trace_sub]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (Y * direction S ι).trace
      (Y * (((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι)))).trace) 2
    nlinarith only [h, sq_nonneg (‖(Y * direction S ι).trace‖ -
      ‖(Y * (((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι)))).trace‖)]
  refine (Finset.sum_le_sum fun ι _ => h3 ι).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h1]
  have hA : 0 ≤ ∑ x : Λ, ∑ y : Λ, S x y * sqSum (block Y y x) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (sqSum_nonneg _)
  have hB : 0 ≤ ∑ x : Λ, ‖(block Y x x).trace‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hMi : (0 : ℝ) ≤ (M : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
  have p1 := mul_nonneg (mul_nonneg hCb.le hMi) hA
  have p2 := mul_nonneg hMi hB
  nlinarith only [h2, p1, p2]

/-- The trace bound at one resolvent, for `‖𝓘‖ + 4 ≤ K`. -/
lemma traceBound_resolvent_of_le {Cb cstar K : ℝ} (hCb : 0 < Cb)
    (hbr : ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
      ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) →
        matOpNorm (traceSolve (walkMatrix c Λ) s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ K →
          ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
            ∑ ι : CubeDirection Λ M, ‖(Z' * (((1 - s : ℝ) : ℂ) •
                orbDiag (cplx (walkMatrix c Λ) *ᵥ traceCoeff (walkMatrix c Λ) s G
                  (direction (walkMatrix c Λ) ι)))).trace‖ ^ 2 ≤
              Cb * (M : ℝ)⁻¹ * ∑ x : Λ, ‖(block Z' x x).trace‖ ^ 2)
    (hCov : QD.M2CovarianceClaim.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) {s h : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτh : (1 - s) * h ^ 2 ≤ 1) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hX : matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2)
    (hunit : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))))
    (hI : matOpNorm (traceSolve (walkMatrix c Λ) s G) + 4 ≤ K) :
    TraceBound (walkMatrix c Λ) (2 * (Cb + 1))
      (fun ι : CubeDirection Λ M => modDirection (walkMatrix c Λ) s G (direction (walkMatrix c Λ) ι)) := by
  have hS : ∀ x y, 0 ≤ walkMatrix c Λ x y :=
    QD.Lib.Walk.walkMatrix_nonneg (fun x j => hc0.le.trans (hc x j)) hdeg
  rcases Nat.eq_zero_or_pos n with hn0 | hn1
  · have : IsEmpty Λ := by
      obtain ⟨a₀, ha₀⟩ := hΛ
      rw [Finset.isEmpty_coe_sort, ← Finset.card_eq_zero, ha₀, hn0]
      simp only [cube, box, Nat.cast_zero, add_zero, Finset.card_eq_zero, Finset.Icc_eq_empty_iff]
      intro hle
      have := hle 0
      simp at this
    have : IsEmpty (Λ × Fin M) := Prod.isEmpty_left
    intro Y
    simp [Matrix.trace]
  · have hcov := hCov cstar hc0 hc1 n Λ hΛ c hc hdeg M hM
    have hgap : matOpNorm (traceSolve (walkMatrix c Λ) s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ K := by
      have h1 : (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ (1 - s) * (4 * h ^ 2) :=
        mul_le_mul_of_nonneg_left hX (by linarith)
      linarith only [h1, hI, hτh]
    exact traceBound_of hCb (fun b Z => (hcov.1 b Z).2.1) hcov.2.1
      (hbr cstar hc0 hc1 n Λ hn1 hΛ c hc hdeg M hM s G hs0 hs1 hunit hgap) hS

/-- The trace bound at one resolvent. -/
lemma traceBound_resolvent {Cb cstar : ℝ} (hCb : 0 < Cb)
    (hbr : ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
      ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
      ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))) →
        matOpNorm (traceSolve (walkMatrix c Λ) s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ 6 →
          ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
            ∑ ι : CubeDirection Λ M, ‖(Z' * (((1 - s : ℝ) : ℂ) •
                orbDiag (cplx (walkMatrix c Λ) *ᵥ traceCoeff (walkMatrix c Λ) s G
                  (direction (walkMatrix c Λ) ι)))).trace‖ ^ 2 ≤
              Cb * (M : ℝ)⁻¹ * ∑ x : Λ, ‖(block Z' x x).trace‖ ^ 2)
    (hCov : QD.M2CovarianceClaim.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    {n : ℕ} {Λ : Finset (Fin 3 → ℤ)} (hΛ : IsCubeOfSide Λ n) {c : Cond} (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {M : ℕ} (hM : 1 ≤ M) {s h : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hτh : (1 - s) * h ^ 2 ≤ 1) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (hX : matOpNorm (twoRes G Gᴴ) ≤ 4 * h ^ 2)
    (hunit : IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx (walkMatrix c Λ))))
    (hI : matOpNorm (traceSolve (walkMatrix c Λ) s G) ≤ 2) :
    TraceBound (walkMatrix c Λ) (2 * (Cb + 1))
      (fun ι : CubeDirection Λ M => modDirection (walkMatrix c Λ) s G (direction (walkMatrix c Λ) ι)) :=
  traceBound_resolvent_of_le hCb hbr hCov hc0 hc1 hΛ hc hdeg hM hs0 hs1 hτh G hX hunit (by linarith)

/-! ### The three estimates, for one pair of resolvents -/

section Pair

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ} {s C υ h R : ℝ}
  {G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma normSchattenM_nonneg (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : 0 ≤ M3.normSchattenM M 2 Y :=
  Real.rpow_nonneg (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (Matrix.eigenvalues_conjTranspose_mul_self_nonneg _ _) _)) _

lemma euclidNormSq_nonneg (f : Λ → ℂ) : 0 ≤ M3.euclidNormSq f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The data of a pair: the walk matrix, the trace bounds and the fourth-power sums. -/
structure PairData (S : Matrix Λ Λ ℝ) (s C υ h : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop where
  nonneg : ∀ x y, 0 ≤ S x y
  symm : ∀ x y, S x y = S y x
  row : ∀ x, ∑ y, S x y = 1
  orb : 1 ≤ M
  const : 0 ≤ C
  pos : 0 < υ
  trace₁ : TraceBound S C fun ι => modDirection S s G₁ (direction S ι)
  trace₂ : TraceBound S C fun ι => modDirection S s G₂ (direction S ι)
  fourth₁ : FourthSums (υ * h) G₁
  fourth₂ : FourthSums (υ * h) G₂

lemma PairData.swap (d : PairData S s C υ h G₁ G₂) : PairData S s C υ h G₂ G₁ :=
  ⟨d.nonneg, d.symm, d.row, d.orb, d.const, d.pos, d.trace₂, d.trace₁, d.fourth₂, d.fourth₁⟩

lemma PairData.euclid (d : PairData S s C υ h G₁ G₂) (f : Λ → ℂ) {u : Λ → ℝ}
    (hpu : ∀ x y, M3.normSchattenM M 2 (block (M3.productPhi G₁ G₂ f) x y) ^ 2 ≤ M * u x * u y)
    {B : ℝ} (hB : M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f) ≤ B) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) ≤
      8 * C * (υ * B ^ 2 + υ * h ^ 2 * ∑ x, u x ^ 2) := by
  refine sum_noise_euclid_le d.nonneg d.symm d.row d.orb d.const d.pos d.trace₁ d.trace₂ d.fourth₁ d.fourth₂ f
    (u := u) (fun x y => ?_) ?_ D
  · rw [← normSchattenM_block_sq, ← mul_assoc]
    exact hpu x y
  · rw [← normSchattenM_two_sq]
    exact pow_le_pow_left₀ (normSchattenM_nonneg _) hB 2

lemma PairData.site (d : PairData S s C υ h G₁ G₂) (f : Λ → ℂ) (x : Λ) {A c : ℝ}
    (hrow : M3.normSchattenM M 2 (siteProj M x * M3.productPhi G₁ G₂ f) ≤ A)
    (hcol : M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f * siteProj M x) ≤ A)
    (hop : ∀ x y, matOpNorm (block (M3.productPhi G₁ G₂ f) x y) ≤ c) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, ‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 ≤ 8 * C * (υ * A ^ 2 + υ * h ^ 2 * c ^ 2) := by
  refine sum_noise_site_le d.nonneg d.symm d.row d.orb d.const d.pos d.trace₁ d.trace₂ d.fourth₁ d.fourth₂ f x
    (fun x y => blockSq_le_sq _ _ _ d.orb (hop x y)) ?_ ?_ D
  · rw [← normSchattenM_siteProj_mul_sq]
    exact pow_le_pow_left₀ (normSchattenM_nonneg _) hrow 2
  · rw [← normSchattenM_mul_siteProj_sq]
    exact pow_le_pow_left₀ (normSchattenM_nonneg _) hcol 2

lemma sum_pair_transpose (f : Λ → ℂ) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, (M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) +
        M3.euclidNormSq ((pairNoise S s G₁ G₂ ι)ᵀ *ᵥ f)) =
      ∑ ι ∈ D, M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) +
        ∑ ι ∈ D, M3.euclidNormSq (pairNoise S s G₂ G₁ ι *ᵥ f) := by
  simp only [pairNoise_transpose, Finset.sum_add_distrib]

/-- (7.26). -/
lemma PairData.noise (d : PairData S s C υ h G₁ G₂) (hR1 : 1 ≤ R) (f : Λ → ℂ) {u : Λ → ℝ}
    (h₁ : ∀ x y, M3.normSchattenM M 2 (block (M3.productPhi G₁ G₂ f) x y) ^ 2 ≤ M * u x * u y)
    (h₂ : ∀ x y, M3.normSchattenM M 2 (block (M3.productPhi G₂ G₁ f) x y) ^ 2 ≤ M * u x * u y)
    (b₁ : M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f) ≤ R ^ 4 * h ^ 3 * √(M3.euclidNormSq f))
    (b₂ : M3.normSchattenM M 2 (M3.productPhi G₂ G₁ f) ≤ R ^ 4 * h ^ 3 * √(M3.euclidNormSq f))
    (hu : √(∑ x, u x ^ 2) ≤ 16 * h ^ 2 * √(M3.euclidNormSq f)) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, (M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) +
        M3.euclidNormSq ((pairNoise S s G₁ G₂ ι)ᵀ *ᵥ f)) ≤
      5000 * C * R ^ 12 * υ * h ^ 6 * M3.euclidNormSq f := by
  have hC := d.const
  have hυ := d.pos
  have hn2 := euclidNormSq_nonneg f
  have huu : ∑ x, u x ^ 2 ≤ 256 * h ^ 4 * M3.euclidNormSq f := by
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _), mul_pow, Real.sq_sqrt hn2] at h2
    refine h2.trans_eq ?_
    ring
  have hB2 : (R ^ 4 * h ^ 3 * √(M3.euclidNormSq f)) ^ 2 = R ^ 8 * h ^ 6 * M3.euclidNormSq f := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hn2]
    ring
  have t1 := d.euclid f h₁ b₁ D
  have t2 := d.swap.euclid f h₂ b₂ D
  rw [hB2] at t1 t2
  rw [sum_pair_transpose]
  have hR81 : 1 ≤ R ^ 8 := one_le_pow₀ hR1
  have hR12 : R ^ 8 ≤ R ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
  have hP : 0 ≤ υ * h ^ 6 * M3.euclidNormSq f := mul_nonneg (by positivity) hn2
  have hstep : υ * (R ^ 8 * h ^ 6 * M3.euclidNormSq f) + υ * h ^ 2 * ∑ x, u x ^ 2 ≤
      257 * (υ * h ^ 6 * M3.euclidNormSq f * R ^ 12) := by
    have h3 := mul_le_mul_of_nonneg_left huu (show 0 ≤ υ * h ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_left (hR81.trans hR12) hP
    have h5 := mul_le_mul_of_nonneg_left hR12 hP
    linarith only [h3, h4, h5]
  have h6 := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 8 * C by positivity)
  have h7 : 0 ≤ C * (υ * h ^ 6 * M3.euclidNormSq f * R ^ 12) :=
    mul_nonneg hC (mul_nonneg hP (pow_nonneg (zero_le_one.trans hR1) _))
  linarith only [t1, t2, h6, h7]

/-- (7.27). -/
lemma PairData.noiserow (d : PairData S s C υ h G₁ G₂) (hR1 : 1 ≤ R) (f : Λ → ℂ) (x : Λ)
    (r₁ : M3.normSchattenM M 2 (siteProj M x * M3.productPhi G₁ G₂ f) ≤ R ^ 4 * h ^ 3 ∧
      M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f * siteProj M x) ≤ R ^ 4 * h ^ 3)
    (r₂ : M3.normSchattenM M 2 (siteProj M x * M3.productPhi G₂ G₁ f) ≤ R ^ 4 * h ^ 3 ∧
      M3.normSchattenM M 2 (M3.productPhi G₂ G₁ f * siteProj M x) ≤ R ^ 4 * h ^ 3)
    (o₁ : ∀ x y, matOpNorm (block (M3.productPhi G₁ G₂ f) x y) ≤ R ^ 4 * h ^ 2)
    (o₂ : ∀ x y, matOpNorm (block (M3.productPhi G₂ G₁ f) x y) ≤ R ^ 4 * h ^ 2)
    (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, (‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 + ‖((pairNoise S s G₁ G₂ ι)ᵀ *ᵥ f) x‖ ^ 2) ≤
      5000 * C * R ^ 12 * υ * h ^ 6 := by
  have hC := d.const
  have hυ := d.pos
  have t1 := d.site f x r₁.1 r₁.2 o₁ D
  have t2 := d.swap.site f x r₂.1 r₂.2 o₂ D
  have e : ∑ ι ∈ D, (‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 + ‖((pairNoise S s G₁ G₂ ι)ᵀ *ᵥ f) x‖ ^ 2) =
      ∑ ι ∈ D, ‖(pairNoise S s G₁ G₂ ι *ᵥ f) x‖ ^ 2 + ∑ ι ∈ D, ‖(pairNoise S s G₂ G₁ ι *ᵥ f) x‖ ^ 2 := by
    simp only [pairNoise_transpose, Finset.sum_add_distrib]
  rw [e]
  have e2 : υ * (R ^ 4 * h ^ 3) ^ 2 + υ * h ^ 2 * (R ^ 4 * h ^ 2) ^ 2 = 2 * (υ * h ^ 6 * R ^ 8) := by ring
  rw [e2] at t1 t2
  have hR12 : R ^ 8 ≤ R ^ 12 := pow_le_pow_right₀ hR1 (by norm_num)
  have h5 := mul_le_mul_of_nonneg_left hR12 (show 0 ≤ υ * h ^ 6 by positivity)
  have h7 := mul_le_mul_of_nonneg_left h5 hC
  have h6 : 0 ≤ C * (υ * h ^ 6 * R ^ 12) :=
    mul_nonneg hC (mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hR1) _))
  linarith only [t1, t2, h6, h7]

/-- The estimate for the test of (7.22). -/
lemma PairData.box (d : PairData S s C υ h G₁ G₂) (hR1 : 1 ≤ R) (f : Λ → ℂ) {u : Λ → ℝ}
    {bf Q : ℝ} (hbf : 0 ≤ bf) (hQ : 0 ≤ Q)
    (h₁ : ∀ x y, M3.normSchattenM M 2 (block (M3.productPhi G₁ G₂ f) x y) ^ 2 ≤ M * u x * u y)
    (h₂ : ∀ x y, M3.normSchattenM M 2 (block (M3.productPhi G₂ G₁ f) x y) ^ 2 ≤ M * u x * u y)
    (b₁ : M3.normSchattenM M 2 (M3.productPhi G₁ G₂ f) ≤ R ^ 2 * h ^ 2 * √bf)
    (b₂ : M3.normSchattenM M 2 (M3.productPhi G₂ G₁ f) ≤ R ^ 2 * h ^ 2 * √bf)
    (huu : υ * h ^ 2 * ∑ x, u x ^ 2 ≤ υ * h ^ 4 * (2 * Q)) (D : Finset (CubeDirection Λ M)) :
    ∑ ι ∈ D, (M3.euclidNormSq (pairNoise S s G₁ G₂ ι *ᵥ f) +
        M3.euclidNormSq ((pairNoise S s G₁ G₂ ι)ᵀ *ᵥ f)) ≤
      5000 * C * R ^ 8 * υ * h ^ 4 * (bf + Q) := by
  have hC := d.const
  have hυ := d.pos
  have hB2 : (R ^ 2 * h ^ 2 * √bf) ^ 2 = R ^ 4 * h ^ 4 * bf := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hbf]
    ring
  have t1 := d.euclid f h₁ b₁ D
  have t2 := d.swap.euclid f h₂ b₂ D
  rw [hB2] at t1 t2
  rw [sum_pair_transpose]
  have hR0 : 0 ≤ R := zero_le_one.trans hR1
  have hR48 : R ^ 4 ≤ R ^ 8 := pow_le_pow_right₀ hR1 (by norm_num)
  have hR81 : 1 ≤ R ^ 8 := one_le_pow₀ hR1
  have hP : 0 ≤ υ * h ^ 4 * bf := mul_nonneg (by positivity) hbf
  have hP' : 0 ≤ υ * h ^ 4 * Q := mul_nonneg (by positivity) hQ
  have hstep : υ * (R ^ 4 * h ^ 4 * bf) + υ * h ^ 2 * ∑ x, u x ^ 2 ≤
      2 * (υ * h ^ 4 * R ^ 8 * (bf + Q)) := by
    have h3 := mul_le_mul_of_nonneg_left hR48 hP
    have h4 := mul_le_mul_of_nonneg_left hR81 hP'
    have h5 : 0 ≤ υ * h ^ 4 * bf * R ^ 8 := mul_nonneg hP (pow_nonneg hR0 _)
    linarith only [huu, h3, h4, h5]
  have h6 := mul_le_mul_of_nonneg_left hstep (show 0 ≤ 8 * C by positivity)
  have h7 : 0 ≤ C * (υ * h ^ 4 * R ^ 8 * (bf + Q)) :=
    mul_nonneg hC (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hR0 _)) (add_nonneg hbf hQ))
  linarith only [t1, t2, h6, h7]

/-- `‖u_f‖₂² ≤ 2h²𝖰_f` for a conjugate pair and an indicator. -/
lemma uWeight_sq_le (Xp : ℂ → Matrix Λ Λ ℂ) (w : ℂ) (𝒜 : Finset (Fin 3 → ℤ)) (hυ : 0 < υ) (hh0 : 0 ≤ h) :
    υ * h ^ 2 * ∑ x : Λ, M3.uWeight {w} Xp (indicator 𝒜) x ^ 2 ≤
      υ * h ^ 4 * (2 * M3.boxQ h (Xp w) (indicator 𝒜 : Λ → ℂ)) := by
  set f : Λ → ℂ := indicator 𝒜 with hf
  rcases eq_or_lt_of_le hh0 with hz | hpos
  · rw [← hz]
    simp
  have hfn : (fun y => (‖f y‖ : ℂ)) = f := by
    funext y
    simp only [hf, indicator]
    split_ifs <;> simp
  have hux : ∀ x, M3.uWeight {w} Xp f x = ((Xp w *ᵥ f) x + ((Xp w)ᵀ *ᵥ f) x).re := by
    intro x
    simp only [M3.uWeight, Finset.sum_singleton, hfn]
  have hsq : ∑ x, M3.uWeight {w} Xp f x ^ 2 ≤
      2 * (M3.euclidNormSq (Xp w *ᵥ f) + M3.euclidNormSq ((Xp w)ᵀ *ᵥ f)) := by
    unfold M3.euclidNormSq
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    rw [hux]
    have h3 : |((Xp w *ᵥ f) x + ((Xp w)ᵀ *ᵥ f) x).re| ≤ ‖(Xp w *ᵥ f) x‖ + ‖((Xp w)ᵀ *ᵥ f) x‖ :=
      (Complex.abs_re_le_norm _).trans (norm_add_le _ _)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs] at h4
    nlinarith only [h4, sq_nonneg (‖(Xp w *ᵥ f) x‖ - ‖((Xp w)ᵀ *ᵥ f) x‖)]
  refine (mul_le_mul_of_nonneg_left hsq (show 0 ≤ υ * h ^ 2 by positivity)).trans_eq ?_
  rw [M3.boxQ]
  field_simp

end Pair

end QD.Lib.NoiseCore
