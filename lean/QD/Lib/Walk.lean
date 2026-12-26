module

public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Library: the walk matrix under (C3): operator bounds, positivity, range one, resolvent bounds

The walk matrix `S` is symmetric and stochastic, and so is `2S - 1` when the total conductance at a site is at most `1/2`. Hence
`‖S‖ ≤ 1`, `0 ⪯ S ⪯ 1`, and resolvents `(a - A)⁻¹` with `‖A‖ ≤ q < |a|` have norm at most `(|a| - q)⁻¹`.
-/

public section

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QD.Lib.Walk

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A symmetric stochastic matrix has Euclidean operator norm at most one. -/
lemma norm_cplx_le_one_of_symm_stochastic (A : Matrix n n ℝ) (hsymm : ∀ x y, A x y = A y x) (hnn : ∀ x y, 0 ≤ A x y)
    (hrow : ∀ x, ∑ y, A x y = 1) : ‖cplx A‖ ≤ 1 := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have key : ∀ x, ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx A) v).ofLp x‖ ^ 2 ≤ ∑ y, A x y * ‖v.ofLp y‖ ^ 2 := by
    intro x
    have h1 : ‖(Matrix.toEuclideanCLM (𝕜 := ℂ) (cplx A) v).ofLp x‖ ≤ ∑ y, A x y * ‖v.ofLp y‖ := by
      rw [Matrix.ofLp_toEuclideanCLM]
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun y _ => ?_)
      simp [cplx, abs_of_nonneg (hnn x y)]
    have h2 : (∑ y, A x y * ‖v.ofLp y‖) ^ 2 ≤ (∑ y, A x y) * ∑ y, A x y * ‖v.ofLp y‖ ^ 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun y _ => hnn x y)
        (fun y _ => mul_nonneg (hnn x y) (sq_nonneg _)) (fun y _ => le_of_eq (by ring))
    rw [hrow x, one_mul] at h2
    exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  refine (Finset.sum_le_sum fun x _ => key x).trans_eq ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul]
  simp_rw [hsymm _ y]
  rw [hrow y, one_mul]

/-- `0 ⪯ 1 + H` and `0 ⪯ 1 - H` for a Hermitian `H` of norm at most one. -/
lemma posSemidef_one_add_sub {H : Matrix n n ℂ} (hH : H.IsHermitian) (h1 : ‖H‖ ≤ 1) :
    (1 + H).PosSemidef ∧ (1 - H).PosSemidef := by
  have hsa : IsSelfAdjoint H := hH
  have hle : algebraMap ℝ (Matrix n n ℂ) ‖H‖ ≤ 1 := by
    rw [← map_one (algebraMap ℝ (Matrix n n ℂ))]
    exact algebraMap_mono _ h1
  constructor
  · rw [← Matrix.nonneg_iff_posSemidef]
    have h := (neg_le_neg hle).trans hsa.neg_algebraMap_norm_le_self
    simpa [add_comm] using add_le_add_left h 1
  · rw [← Matrix.le_iff]
    exact hsa.le_algebraMap_norm_self.trans hle

/-- The resolvent bound: `‖A‖ ≤ q < |a|` gives that `a - A` is invertible with `‖(a - A)⁻¹‖ ≤ (|a| - q)⁻¹`. -/
lemma isUnit_and_norm_inv_le {A : Matrix n n ℂ} {a : ℂ} {q : ℝ} (hA : ‖A‖ ≤ q) (hq : q < ‖a‖) :
    IsUnit (a • (1 : Matrix n n ℂ) - A) ∧ ‖(a • (1 : Matrix n n ℂ) - A)⁻¹‖ ≤ (‖a‖ - q)⁻¹ := by
  have ha : a ≠ 0 := by
    rintro rfl
    rw [norm_zero] at hq
    exact absurd ((norm_nonneg A).trans hA) (not_le.2 hq)
  have hunit : IsUnit (a • (1 : Matrix n n ℂ) - A) := by
    have h : ‖a⁻¹ • A‖ < 1 := by
      rw [norm_smul, norm_inv, inv_mul_lt_one₀ (norm_pos_iff.2 ha)]
      exact hA.trans_lt hq
    have h' := isUnit_one_sub_of_norm_lt_one h
    have : a • (1 : Matrix n n ℂ) - A = algebraMap ℂ (Matrix n n ℂ) a * (1 - a⁻¹ • A) := by
      rw [← Algebra.smul_def, smul_sub, smul_inv_smul₀ ha]
    rw [this]
    exact (ha.isUnit.map (algebraMap ℂ (Matrix n n ℂ))).mul h'
  refine ⟨hunit, ?_⟩
  set X := (a • (1 : Matrix n n ℂ) - A)⁻¹ with hX
  have hmul : (a • (1 : Matrix n n ℂ) - A) * X = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hunit)
  have heq : a • X = 1 + A * X := by
    rw [sub_mul, smul_mul_assoc, one_mul] at hmul
    rw [← hmul, sub_add_cancel]
  have h1 : ‖(1 : Matrix n n ℂ)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def, map_one]
    exact ContinuousLinearMap.norm_id_le
  have h2 : ‖a‖ * ‖X‖ ≤ 1 + q * ‖X‖ := by
    rw [← norm_smul, heq]
    refine (norm_add_le _ _).trans (add_le_add h1 ?_)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
  have hpos : 0 < ‖a‖ - q := sub_pos.2 hq
  rw [inv_eq_one_div, le_div_iff₀ hpos]
  nlinarith

/-- An entry of a matrix is bounded by its Euclidean operator norm. -/
lemma norm_entry_le_norm (A : Matrix n n ℂ) (x y : n) : ‖A x y‖ ≤ ‖A‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℂ) A).le_opNorm (WithLp.toLp 2 (Pi.single y 1))
  rw [Matrix.toEuclideanCLM_toLp, ← Matrix.cstar_norm_def, PiLp.toLp_single, PiLp.norm_single, norm_one, mul_one] at h
  refine le_trans ?_ h
  have h' := PiLp.norm_apply_le (WithLp.toLp 2 (A *ᵥ Pi.single y 1)) x
  simpa using h'

/-- A matrix which connects only points at distance at most one: its `k`-th power vanishes beyond distance `k`. -/
lemma pow_apply_eq_zero_of_lt {A : Matrix n n ℂ} (d : n → n → ℕ) (hd0 : ∀ x, d x x = 0)
    (htri : ∀ x y z, d x z ≤ d x y + d y z) (hA : ∀ x y, A x y ≠ 0 → d x y ≤ 1) :
    ∀ (k : ℕ) (x y : n), k < d x y → (A ^ k) x y = 0 := by
  intro k
  induction k with
  | zero =>
    intro x y h
    rw [pow_zero, Matrix.one_apply_ne]
    rintro rfl
    rw [hd0] at h
    exact lt_irrefl _ h
  | succ k ih =>
    intro x y h
    rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases hz : A x z = 0
    · rw [hz, zero_mul]
    · have h1 := hA x z hz
      have h2 := htri x z y
      rw [ih z y (by omega), mul_zero]

/-- Decay of the entries of `(1 - A)⁻¹` for `‖A‖ ≤ q < 1` when `A` connects only points at distance at most one. -/
lemma norm_inv_one_sub_apply_le {A : Matrix n n ℂ} {q : ℝ} (hA : ‖A‖ ≤ q) (hq : q < 1) (d : n → n → ℕ)
    (hd0 : ∀ x, d x x = 0) (htri : ∀ x y z, d x z ≤ d x y + d y z) (hrange : ∀ x y, A x y ≠ 0 → d x y ≤ 1)
    (x y : n) : ‖(1 - A)⁻¹ x y‖ ≤ q ^ d x y * (1 - q)⁻¹ := by
  have h := isUnit_and_norm_inv_le (a := 1) hA (by rwa [norm_one])
  rw [one_smul, norm_one] at h
  set X := (1 - A)⁻¹ with hX
  have hmul : (1 - A) * X = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 h.1)
  have hstep : X = 1 + A * X := by
    rw [sub_mul, one_mul] at hmul
    rw [← hmul, sub_add_cancel]
  have hiter : ∀ k : ℕ, X = (∑ j ∈ Finset.range k, A ^ j) + A ^ k * X := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have : A ^ k * X = A ^ k + A ^ (k + 1) * X := by
        conv_lhs => rw [hstep]
        rw [mul_add, mul_one, pow_succ, mul_assoc]
      rw [Finset.sum_range_succ, add_assoc, ← this, ← ih]
  have hentry : X x y = (A ^ d x y * X) x y := by
    conv_lhs => rw [hiter (d x y)]
    rw [Matrix.add_apply, Matrix.sum_apply, Finset.sum_eq_zero, zero_add]
    intro j hj
    exact pow_apply_eq_zero_of_lt d hd0 htri hrange j x y (Finset.mem_range.1 hj)
  have hpow : ∀ k : ℕ, ‖A ^ k * X‖ ≤ q ^ k * ‖X‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul hA ih (norm_nonneg _) ((norm_nonneg _).trans hA))
  rw [hentry]
  refine (norm_entry_le_norm _ x y).trans ((hpow _).trans ?_)
  exact mul_le_mul_of_nonneg_left h.2 (pow_nonneg ((norm_nonneg _).trans hA) _)

/-! ### The walk matrix -/

variable {Λ : Finset (Fin 3 → ℤ)} {cf : Cond}

/-- The conductance `c_xy` is symmetric in `x, y`. -/
lemma bond_comm (x y : Fin 3 → ℤ) : cf.bond x y = cf.bond y x := by
  unfold Cond.bond
  exact Finset.sum_congr rfl fun j _ => add_comm _ _

/-- The conductance `c_xy` is nonnegative for a nonnegative conductance field. -/
lemma bond_nonneg (h : ∀ x j, 0 ≤ cf x j) (x y : Fin 3 → ℤ) : 0 ≤ cf.bond x y := by
  unfold Cond.bond
  refine Finset.sum_nonneg fun j _ => add_nonneg ?_ ?_
  · split_ifs <;> simp [h]
  · split_ifs <;> simp [h]

/-- The conductances from `x` into a set of sites add up to at most the total conductance at `x`. -/
lemma sum_bond_le_degree (h : ∀ x j, 0 ≤ cf x j) (s : Finset (Fin 3 → ℤ)) (x : Fin 3 → ℤ) :
    ∑ y ∈ s, cf.bond x y ≤ cf.degree x := by
  unfold Cond.bond Cond.degree
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_ite_eq']
    split_ifs <;> simp [h]
  · have : ∀ y : Fin 3 → ℤ, (x = y + coordVec j) ↔ (x - coordVec j = y) := fun y => sub_eq_iff_eq_add.symm
    simp_rw [this]
    have e : (∑ y ∈ s, if x - coordVec j = y then cf y j else 0) =
        if x - coordVec j ∈ s then cf (x - coordVec j) j else 0 := Finset.sum_ite_eq _ _ _
    rw [e]
    split_ifs <;> simp [h]

/-- The walk matrix is symmetric. -/
lemma walkMatrix_symm (x y : Λ) : walkMatrix cf Λ x y = walkMatrix cf Λ y x := by
  unfold walkMatrix
  by_cases h : x = y
  · rw [h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h), bond_comm]

/-- The rows of the walk matrix sum to one. -/
lemma walkMatrix_row_sum (x : Λ) : ∑ y, walkMatrix cf Λ x y = 1 := by
  have h1 : ∀ y : Λ, walkMatrix cf Λ x y =
      (if x = y then 1 - (∑ y' ∈ Λ.erase x.1, cf.bond x.1 y') - cf.bond x.1 x.1 else 0) + cf.bond x.1 y.1 := by
    intro y
    unfold walkMatrix
    by_cases h : x = y
    · subst h
      simp
    · simp [h]
  simp_rw [h1]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    Finset.sum_coe_sort Λ (fun y => cf.bond x.1 y), ← Finset.sum_erase_add Λ _ x.2]
  ring

/-- The holding probabilities are at least `1/2` when the total conductance at a site is at most `1/2`. -/
lemma half_le_walkMatrix_diag (h : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (x : Λ) :
    1 / 2 ≤ walkMatrix cf Λ x x := by
  unfold walkMatrix
  rw [ite_eq_left rfl]
  have := (sum_bond_le_degree h (Λ.erase x.1) x.1).trans (hdeg x.1)
  linarith

/-- The entries of the walk matrix are nonnegative under (C3). -/
lemma walkMatrix_nonneg (h : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) (x y : Λ) :
    0 ≤ walkMatrix cf Λ x y := by
  by_cases hxy : x = y
  · subst hxy
    exact le_trans (by norm_num) (half_le_walkMatrix_diag h hdeg x)
  · unfold walkMatrix
    rw [ite_eq_right hxy]
    exact bond_nonneg h _ _

/-- `|x - x|_∞ = 0`. -/
lemma supDist_self (x : Fin 3 → ℤ) : supDist x x = 0 := by
  simp [supDist]

/-- The triangle inequality for the `ℓ^∞` distance of sites. -/
lemma supDist_triangle (x y z : Fin 3 → ℤ) : supDist x z ≤ supDist x y + supDist y z := by
  refine Finset.sup_le fun i hi => ?_
  have h1 : (x i - y i).natAbs ≤ supDist x y := Finset.le_sup (f := fun i => (x i - y i).natAbs) hi
  have h2 : (y i - z i).natAbs ≤ supDist y z := Finset.le_sup (f := fun i => (y i - z i).natAbs) hi
  omega

/-- The walk matrix has range one. -/
lemma supDist_le_one_of_walkMatrix_ne_zero (x y : Λ) (h : walkMatrix cf Λ x y ≠ 0) : supDist x.1 y.1 ≤ 1 := by
  by_cases hxy : x = y
  · rw [hxy, supDist_self]
    exact zero_le_one
  unfold walkMatrix at h
  rw [ite_eq_right hxy] at h
  unfold Cond.bond at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  have hcoord : ∀ i, (coordVec j i).natAbs ≤ 1 := by
    intro i
    unfold coordVec
    rw [Pi.single_apply]
    split_ifs <;> simp
  refine Finset.sup_le fun i _ => ?_
  have := hcoord i
  by_cases h1 : y.1 = x.1 + coordVec j
  · rw [h1, Pi.add_apply]
    omega
  by_cases h2 : x.1 = y.1 + coordVec j
  · rw [h2, Pi.add_apply]
    omega
  simp [h1, h2] at hj

/-- The norm, positivity and range-one facts of the walk matrix of a set of sites under (C3). -/
theorem walkMatrix_facts (h : ∀ x j, 0 ≤ cf x j) (hdeg : ∀ x, cf.degree x ≤ 1 / 2) :
    ∃ B : Matrix Λ Λ ℂ, cplx (walkMatrix cf Λ) = (2⁻¹ : ℂ) • (1 + B) ∧ ‖B‖ ≤ 1 ∧
      ‖cplx (walkMatrix cf Λ)‖ ≤ 1 ∧ (cplx (walkMatrix cf Λ)).PosSemidef ∧
      (1 - cplx (walkMatrix cf Λ)).PosSemidef ∧
      ∀ x y : Λ, B x y ≠ 0 → supDist x.1 y.1 ≤ 1 := by
  set S := walkMatrix cf Λ with hS
  set T : Matrix Λ Λ ℝ := (2 : ℝ) • S - 1 with hT
  have hTsymm : ∀ x y, T x y = T y x := by
    intro x y
    simp only [hT, hS, Matrix.sub_apply, Matrix.smul_apply, walkMatrix_symm x y, Matrix.one_apply, eq_comm]
  have hTnn : ∀ x y, 0 ≤ T x y := by
    intro x y
    simp only [hT, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    split_ifs with hxy
    · have := half_le_walkMatrix_diag h hdeg x
      rw [← hxy]
      linarith
    · have := walkMatrix_nonneg h hdeg x y
      linarith
  have hTrow : ∀ x, ∑ y, T x y = 1 := by
    intro x
    simp only [hT, hS, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply, Finset.sum_sub_distrib,
      ← Finset.mul_sum, walkMatrix_row_sum, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    norm_num
  have hB : ‖cplx T‖ ≤ 1 := norm_cplx_le_one_of_symm_stochastic T hTsymm hTnn hTrow
  have hSB : cplx S = (2⁻¹ : ℂ) • (1 + cplx T) := by
    ext x y
    simp only [cplx, hT, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
      smul_eq_mul]
    split_ifs <;> push_cast <;> ring
  have hherm : (cplx T).IsHermitian := by
    refine Matrix.IsHermitian.ext fun x y => ?_
    simp [cplx, hTsymm x y]
  have hpos := posSemidef_one_add_sub hherm hB
  have half : (0 : ℂ) ≤ 2⁻¹ := by
    rw [show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by push_cast; rfl]
    exact Complex.zero_le_real.2 (by norm_num)
  refine ⟨cplx T, hSB, hB,
    norm_cplx_le_one_of_symm_stochastic S walkMatrix_symm (walkMatrix_nonneg h hdeg) walkMatrix_row_sum, ?_, ?_, ?_⟩
  · rw [hSB]
    exact hpos.1.smul half
  · have : 1 - cplx S = (2⁻¹ : ℂ) • (1 - cplx T) := by
      rw [hSB]
      module
    rw [this]
    exact hpos.2.smul half
  · intro x y hxy
    by_cases hxy' : x = y
    · rw [hxy', supDist_self]
      exact zero_le_one
    refine supDist_le_one_of_walkMatrix_ne_zero (cf := cf) x y fun h0 => hxy ?_
    simp [cplx, hT, hS, h0, hxy']

end QD.Lib.Walk
