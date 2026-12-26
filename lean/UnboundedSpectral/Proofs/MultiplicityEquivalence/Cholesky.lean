module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.MeasureTheory.Function.SpecialFunctions.RCLike
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

open scoped InnerProductSpace ComplexConjugate
open InnerProductSpace

namespace UnboundedSpectral.MultiplicityEquivalence

/-- The lower-triangular **Cholesky factor** of `a`, by forward substitution: a zero pivot gives a zero column. -/
noncomputable def chol (a : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ
  | n, k =>
    if hk : k < n then
      if chol a k k = 0 then 0
      else (a k n - ∑ m : Fin k, conj (chol a k m) * chol a n m) / conj (chol a k k)
    else if hkn : k = n then
      ((Real.sqrt ((a n n).re - ∑ m : Fin n, ‖chol a n m‖ ^ 2) : ℝ) : ℂ)
    else 0
termination_by n k => (n, k)
decreasing_by
  all_goals first
    | exact Prod.Lex.left _ _ hk
    | exact Prod.Lex.right _ m.2
    | exact Prod.Lex.right _ (hkn ▸ m.2)

theorem chol_of_lt (a : ℕ → ℕ → ℂ) {n k : ℕ} (hk : k < n) : chol a n k = if chol a k k = 0 then 0
      else (a k n - ∑ m : Fin k, conj (chol a k m) * chol a n m) / conj (chol a k k) := by
  rw [chol]; simp [hk]

theorem chol_diag (a : ℕ → ℕ → ℂ) (n : ℕ) :
    chol a n n = ((Real.sqrt ((a n n).re - ∑ m : Fin n, ‖chol a n m‖ ^ 2) : ℝ) : ℂ) := by
  rw [chol]; simp

theorem chol_of_gt (a : ℕ → ℕ → ℂ) {n k : ℕ} (hk : n < k) : chol a n k = 0 := by
  rw [chol]; simp [hk.not_gt, hk.ne']

/-- A zero pivot gives a zero column. -/
theorem chol_eq_zero_of_pivot (a : ℕ → ℕ → ℂ) {n k : ℕ} (hk : chol a k k = 0) : chol a n k = 0 := by
  rcases lt_trichotomy k n with h | rfl | h
  · rw [chol_of_lt a h]; simp [hk]
  · exact hk
  · exact chol_of_gt a h

/-- The Cholesky factor is measurable in a parameter. -/
theorem measurable_chol {a : ℕ → ℕ → ℝ → ℂ} (ha : ∀ i j, Measurable (a i j)) (n k : ℕ) :
    Measurable fun s => chol (fun i j => a i j s) n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ihn =>
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  rcases lt_trichotomy k n with h | rfl | h
  · simp_rw [chol_of_lt _ h]
    refine Measurable.ite (measurableSet_eq_fun (ihn k h k) measurable_const) measurable_const ?_
    refine ((ha k n).sub (Finset.measurable_sum _ fun m _ => ?_)).div
      (Complex.continuous_conj.measurable.comp (ihn k h k))
    exact (Complex.continuous_conj.measurable.comp (ihn k h m)).mul (ihk m m.2)
  · simp_rw [chol_diag]
    refine Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ?_)
    exact (Complex.continuous_re.measurable.comp (ha k k)).sub
      (Finset.measurable_sum _ fun m _ => (continuous_norm.measurable.comp (ihk m m.2)).pow_const 2)
  · simp_rw [chol_of_gt _ h]
    exact measurable_const

/-- The Cholesky factor of rows `≤ N` sees only the entries with indices `≤ N`. -/
theorem chol_congr {a a' : ℕ → ℕ → ℂ} {N : ℕ} (h : ∀ i j, i ≤ N → j ≤ N → a i j = a' i j) (n k : ℕ) (hn : n ≤ N) :
    chol a n k = chol a' n k := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ihn =>
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  rcases lt_trichotomy k n with hk | rfl | hk
  · have hkN : k ≤ N := hk.le.trans hn
    have hs : ∑ m : Fin k, conj (chol a k m) * chol a n m = ∑ m : Fin k, conj (chol a' k m) * chol a' n m :=
      Finset.sum_congr rfl fun m _ => by rw [ihn k hk m hkN, ihk m m.2]
    rw [chol_of_lt a hk, chol_of_lt a' hk, ihn k hk k hkN, h k n hkN hn, hs]
  · have hs : ∑ m : Fin k, ‖chol a k m‖ ^ 2 = ∑ m : Fin k, ‖chol a' k m‖ ^ 2 :=
      Finset.sum_congr rfl fun m _ => by rw [ihk m m.2]
    rw [chol_diag, chol_diag, h k k hn hn, hs]
  · rw [chol_of_gt a hk, chol_of_gt a' hk]

section GramSchmidt

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (v : ℕ → H)

theorem gramSchmidt_def_complex (n : ℕ) :
    v n = gramSchmidt ℂ v n + ∑ i ∈ Finset.Iio n,
      (⟪gramSchmidt ℂ v i, v n⟫_ℂ / (‖gramSchmidt ℂ v i‖ : ℂ) ^ 2) • gramSchmidt ℂ v i := by
  have h := gramSchmidt_def'' ℂ v n
  rw [RCLike.ofReal_eq_complex_ofReal] at h
  exact h

theorem gramSchmidtNormed_eq (m : ℕ) :
    gramSchmidtNormed ℂ v m = (‖gramSchmidt ℂ v m‖ : ℂ)⁻¹ • gramSchmidt ℂ v m := rfl

theorem inner_gramSchmidtNormed (m : ℕ) (x : H) :
    ⟪gramSchmidtNormed ℂ v m, x⟫_ℂ = (‖gramSchmidt ℂ v m‖ : ℂ)⁻¹ * ⟪gramSchmidt ℂ v m, x⟫_ℂ := by
  rw [gramSchmidtNormed_eq, inner_smul_left, map_inv₀, Complex.conj_ofReal]

theorem inner_gramSchmidtNormed_of_lt {m n : ℕ} (h : n < m) : ⟪gramSchmidtNormed ℂ v m, v n⟫_ℂ = 0 := by
  rw [inner_gramSchmidtNormed, gramSchmidt_inv_triangular ℂ v h, mul_zero]

theorem inner_gramSchmidt_self_apply (n : ℕ) :
    ⟪gramSchmidt ℂ v n, v n⟫_ℂ = (‖gramSchmidt ℂ v n‖ : ℂ) ^ 2 := by
  conv_lhs => rw [gramSchmidt_def_complex v n]
  rw [inner_add_right, inner_sum, Finset.sum_eq_zero fun i hi => by
    rw [inner_smul_right, gramSchmidt_orthogonal ℂ v (Finset.mem_Iio.1 hi).ne', mul_zero], add_zero]
  exact inner_self_eq_norm_sq_to_K _

theorem inner_gramSchmidtNormed_self_apply (n : ℕ) :
    ⟪gramSchmidtNormed ℂ v n, v n⟫_ℂ = (‖gramSchmidt ℂ v n‖ : ℂ) := by
  rw [inner_gramSchmidtNormed, inner_gramSchmidt_self_apply]
  by_cases h : (‖gramSchmidt ℂ v n‖ : ℂ) = 0
  · rw [h]; simp
  · field_simp

theorem gramSchmidt_term (i n : ℕ) :
    (⟪gramSchmidt ℂ v i, v n⟫_ℂ / (‖gramSchmidt ℂ v i‖ : ℂ) ^ 2) • gramSchmidt ℂ v i =
      ⟪gramSchmidtNormed ℂ v i, v n⟫_ℂ • gramSchmidtNormed ℂ v i := by
  rw [inner_gramSchmidtNormed, gramSchmidtNormed_eq, smul_smul]
  congr 1
  ring

/-- The expansion of `v n` in the normalized Gram–Schmidt vectors. -/
theorem eq_sum_gramSchmidtNormed {n K : ℕ} (hn : n < K) :
    v n = ∑ m ∈ Finset.range K, ⟪gramSchmidtNormed ℂ v m, v n⟫_ℂ • gramSchmidtNormed ℂ v m := by
  have hsub : Finset.range (n + 1) ⊆ Finset.range K := Finset.range_subset_range.2 hn
  rw [← Finset.sum_subset hsub fun m _ hm => by
    rw [inner_gramSchmidtNormed_of_lt v (by simpa using hm), zero_smul]]
  rw [Finset.sum_range_succ, ← Nat.Iio_eq_range]
  conv_lhs => rw [gramSchmidt_def_complex v n]
  rw [add_comm, Finset.sum_congr rfl fun i _ => gramSchmidt_term v i n]
  congr 1
  rw [inner_gramSchmidtNormed_self_apply, gramSchmidtNormed_eq, smul_smul]
  by_cases h : (‖gramSchmidt ℂ v n‖ : ℂ) = 0
  · have h0 : gramSchmidt ℂ v n = 0 := norm_eq_zero.1 (by exact_mod_cast h)
    rw [h0, smul_zero]
  · rw [mul_inv_cancel₀ h, one_smul]

theorem inner_eq_sum_gramSchmidtNormed {n K : ℕ} (hn : n < K) (n' : ℕ) :
    ⟪v n, v n'⟫_ℂ = ∑ m ∈ Finset.range K,
      conj ⟪gramSchmidtNormed ℂ v m, v n⟫_ℂ * ⟪gramSchmidtNormed ℂ v m, v n'⟫_ℂ := by
  conv_lhs => rw [eq_sum_gramSchmidtNormed v hn]
  rw [sum_inner]
  exact Finset.sum_congr rfl fun m _ => inner_smul_left _ _ _

/-- The Cholesky factor of a Gram matrix is the matrix of the coordinates in the normalized Gram–Schmidt vectors. -/
theorem chol_gram (n k : ℕ) : chol (fun i j => ⟪v i, v j⟫_ℂ) n k = ⟪gramSchmidtNormed ℂ v k, v n⟫_ℂ := by
  induction n using Nat.strong_induction_on generalizing k with
  | _ n ihn =>
  induction k using Nat.strong_induction_on with
  | _ k ihk =>
  rcases lt_trichotomy k n with h | rfl | h
  · rw [chol_of_lt _ h, ihn k h k]
    have hsum : ∑ m : Fin k, conj (chol (fun i j => ⟪v i, v j⟫_ℂ) k m) * chol (fun i j => ⟪v i, v j⟫_ℂ) n m =
        ∑ m ∈ Finset.range k, conj ⟪gramSchmidtNormed ℂ v m, v k⟫_ℂ * ⟪gramSchmidtNormed ℂ v m, v n⟫_ℂ := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => conj ⟪gramSchmidtNormed ℂ v m, v k⟫_ℂ *
        ⟪gramSchmidtNormed ℂ v m, v n⟫_ℂ)]
      exact Finset.sum_congr rfl fun m _ => by rw [ihn k h m, ihk m m.2]
    rw [hsum, inner_gramSchmidtNormed_self_apply]
    split_ifs with h0
    · rw [inner_gramSchmidtNormed, h0, inv_zero, zero_mul]
    · have hexp := inner_eq_sum_gramSchmidtNormed v (Nat.lt_succ_self k) n
      rw [Finset.sum_range_succ, inner_gramSchmidtNormed_self_apply] at hexp
      rw [hexp, add_sub_cancel_left, Complex.conj_ofReal, mul_div_cancel_left₀ _ h0]
  · rw [chol_diag, inner_gramSchmidtNormed_self_apply]
    have hexp := inner_eq_sum_gramSchmidtNormed v (Nat.lt_succ_self k) k
    rw [Finset.sum_range_succ, inner_gramSchmidtNormed_self_apply] at hexp
    have hsum : ∑ m : Fin k, ‖chol (fun i j => ⟪v i, v j⟫_ℂ) k m‖ ^ 2 =
        ∑ m ∈ Finset.range k, ‖⟪gramSchmidtNormed ℂ v m, v k⟫_ℂ‖ ^ 2 := by
      rw [← Fin.sum_univ_eq_sum_range (fun m => ‖⟪gramSchmidtNormed ℂ v m, v k⟫_ℂ‖ ^ 2)]
      exact Finset.sum_congr rfl fun m _ => by rw [ihk m m.2]
    have hre : (⟪v k, v k⟫_ℂ).re = ∑ m ∈ Finset.range k, ‖⟪gramSchmidtNormed ℂ v m, v k⟫_ℂ‖ ^ 2 +
        ‖gramSchmidt ℂ v k‖ ^ 2 := by
      rw [hexp, Complex.add_re, Complex.re_sum]
      congr 1
      · exact Finset.sum_congr rfl fun m _ => by rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      · rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re, sq]
    rw [hsum, hre, add_sub_cancel_left, Real.sqrt_sq (norm_nonneg _)]
  · rw [chol_of_gt _ h, inner_gramSchmidtNormed_of_lt v h]

end GramSchmidt

open scoped MatrixOrder ComplexOrder in
/-- **Cholesky identity.** If every finite leading block of `a` is positive semidefinite, `L = chol a` satisfies
`Σ_{m<K} conj (L n m) L n' m = a n n'` for `n < K`. -/
theorem sum_chol_mul {a : ℕ → ℕ → ℂ} (ha : ∀ N, (Matrix.of fun i j : Fin N => a i j).PosSemidef) {n K : ℕ} (hn : n < K)
    (n' : ℕ) : ∑ m ∈ Finset.range K, conj (chol a n m) * chol a n' m = a n n' := by
  set N := max n n'
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (ha (N + 1)).nonneg
  let v : ℕ → EuclideanSpace ℂ (Fin (N + 1)) := fun j =>
    WithLp.toLp 2 fun r => if h : j < N + 1 then B r ⟨j, h⟩ else 0
  have hv : ∀ i j, i ≤ N → j ≤ N → ⟪v i, v j⟫_ℂ = a i j := by
    intro i j hi hj
    have hij := congrFun (congrFun hB ⟨i, Nat.lt_succ_of_le hi⟩) ⟨j, Nat.lt_succ_of_le hj⟩
    simp only [Matrix.of_apply] at hij
    rw [hij, Matrix.mul_apply]
    simp [v, PiLp.inner_apply, hi, hj, Matrix.star_apply, mul_comm]
  have hc : ∀ j m, j ≤ N → chol a j m = ⟪gramSchmidtNormed ℂ v m, v j⟫_ℂ := by
    intro j m hj
    rw [← chol_gram v j m]
    exact chol_congr (fun i i' hi hi' => (hv i i' hi hi').symm) j m hj
  rw [← hv n n' (le_max_left _ _) (le_max_right _ _), inner_eq_sum_gramSchmidtNormed v hn n']
  exact Finset.sum_congr rfl fun m _ => by rw [hc n m (le_max_left _ _), hc n' m (le_max_right _ _)]

end UnboundedSpectral.MultiplicityEquivalence
