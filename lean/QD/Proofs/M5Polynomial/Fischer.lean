module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# The squared norm `∑ ι! |u_ι|²` of polynomials and its invariance under unitary substitutions
-/

public section

open MvPolynomial

namespace QD.M5Polynomial

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- `ι! = ∏ᵢ ιᵢ!`. -/
def mfact (m : κ →₀ ℕ) : ℝ := ∏ i, ((m i).factorial : ℝ)

/-- The squared norm `∑ ι! |u_ι|²`. -/
noncomputable def fnorm (R : MvPolynomial κ ℂ) : ℝ := ∑ m ∈ R.support, mfact m * ‖R.coeff m‖ ^ 2

omit [DecidableEq κ] in
theorem mfact_def (m : κ →₀ ℕ) : mfact m = ∏ i, ((m i).factorial : ℝ) := by rw [mfact]

omit [DecidableEq κ] in
theorem one_le_mfact (m : κ →₀ ℕ) : 1 ≤ mfact m := by
  rw [mfact, ← Nat.cast_prod, Nat.one_le_cast]
  exact Finset.one_le_prod fun i _ => (m i).factorial_pos

omit [DecidableEq κ] in
theorem fnorm_eq_sum (R : MvPolynomial κ ℂ) (T : Finset (κ →₀ ℕ)) (h : R.support ⊆ T) :
    fnorm R = ∑ m ∈ T, mfact m * ‖R.coeff m‖ ^ 2 := by
  refine Finset.sum_subset h fun m _ hm => ?_
  simp [notMem_support_iff.1 hm]

theorem mfact_add_single (m : κ →₀ ℕ) (i : κ) :
    mfact (m + Finsupp.single i 1) = mfact m * (m i + 1) := by
  unfold mfact
  have : ∀ j, ((((m + Finsupp.single i 1 : κ →₀ ℕ)) j).factorial : ℝ) =
      ((m j).factorial : ℝ) * (if j = i then ((m i : ℝ) + 1) else 1) := by
    intro j
    by_cases h : j = i
    · subst h
      simp [Nat.factorial_succ, mul_comm]
    · simp [h]
  rw [Finset.prod_congr rfl fun j _ => this j, Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i]
  simp

theorem fnorm_pderiv (R : MvPolynomial κ ℂ) (i : κ) :
    fnorm (pderiv i R) = ∑ n ∈ R.support, (n i : ℝ) * (mfact n * ‖R.coeff n‖ ^ 2) := by
  set S := R.support.filter fun n => n i ≠ 0 with hS
  have hcancel : ∀ n ∈ S, n - Finsupp.single i 1 + Finsupp.single i 1 = n := by
    intro n hn
    have h1 : n i ≠ 0 := (Finset.mem_filter.1 hn).2
    exact tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 h1))
  have hsub : (pderiv i R).support ⊆ S.image fun n => n - Finsupp.single i 1 := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    refine Finset.mem_image.2 ⟨m + Finsupp.single i 1, ?_, add_tsub_cancel_right _ _⟩
    refine Finset.mem_filter.2 ⟨mem_support_iff.2 (left_ne_zero_of_mul hm), by simp⟩
  have hR : ∑ n ∈ R.support, (n i : ℝ) * (mfact n * ‖R.coeff n‖ ^ 2) =
      ∑ n ∈ S, (n i : ℝ) * (mfact n * ‖R.coeff n‖ ^ 2) := by
    refine (Finset.sum_filter_of_ne fun n _ h => ?_).symm
    intro h0
    exact h (by rw [h0]; simp)
  rw [fnorm_eq_sum _ _ hsub, hR, Finset.sum_image]
  · refine Finset.sum_congr rfl fun n hn => ?_
    have h1 := hcancel n hn
    set m := n - Finsupp.single i 1
    rw [coeff_pderiv, h1, ← h1, mfact_add_single]
    have h2 : (((m + Finsupp.single i 1 : κ →₀ ℕ)) i : ℝ) = (m i : ℝ) + 1 := by simp
    have h3 : ‖((m i : ℂ) + 1)‖ = (m i : ℝ) + 1 := by
      rw [← Nat.cast_add_one, Complex.norm_natCast, Nat.cast_add_one]
    rw [h2, norm_mul, h3]
    ring
  · intro a ha b hb hab
    rw [← hcancel a ha, ← hcancel b hb]
    exact congrArg (· + Finsupp.single i 1) hab

theorem sum_fnorm_pderiv {R : MvPolynomial κ ℂ} {k : ℕ} (hR : R.IsHomogeneous k) :
    ∑ i, fnorm (pderiv i R) = k * fnorm R := by
  simp only [fnorm_pderiv]
  rw [Finset.sum_comm, fnorm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_mul]
  have h := hR (mem_support_iff.1 hn)
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at h
  rw [← Nat.cast_sum, h]

theorem fnorm_unitary_combination (U : κ → κ → ℂ)
    (hU : ∀ c : κ → ℂ, ∑ j, ‖∑ i, U i j * c i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2) (V : κ → MvPolynomial κ ℂ) :
    ∑ j, fnorm (∑ i, C (U i j) * V i) = ∑ i, fnorm (V i) := by
  set T := Finset.univ.biUnion fun i => (V i).support with hT
  have hV : ∀ i, (V i).support ⊆ T := fun i => Finset.subset_biUnion_of_mem (fun i => (V i).support) (Finset.mem_univ i)
  have hW : ∀ j, (∑ i, C (U i j) * V i).support ⊆ T := by
    intro j m hm
    by_contra h
    refine mem_support_iff.1 hm ?_
    rw [coeff_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [coeff_C_mul, notMem_support_iff.1 fun h' => h (hV i h'), mul_zero]
  rw [Finset.sum_congr rfl fun j _ => fnorm_eq_sum _ T (hW j),
    Finset.sum_congr rfl fun i _ => fnorm_eq_sum _ T (hV i), Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [coeff_sum, coeff_C_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hU]

omit [Fintype κ] [DecidableEq κ] in
theorem pderiv_aeval_eq {τ : Type*} [Fintype κ] (L : κ → MvPolynomial τ ℂ) (R : MvPolynomial κ ℂ) (j : τ) :
    pderiv j (aeval L R) = ∑ i, pderiv j (L i) * aeval L (pderiv i R) := by
  classical
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h : ∀ i, pderiv j (L i) * aeval L (pderiv i (p * X n)) =
        pderiv j (L i) * aeval L (pderiv i p) * L n + (if i = n then pderiv j (L i) * aeval L p else 0) := by
      intro i
      rw [pderiv_mul, pderiv_X, map_add, map_mul, map_mul, aeval_X]
      by_cases hi : i = n
      · subst hi
        simp only [Pi.single_eq_same, map_one, mul_one, ite_true]
        ring
      · rw [Pi.single_eq_of_ne (Ne.symm hi)]
        simp only [map_zero, mul_zero, add_zero, hi, ite_false]
        ring
    rw [Finset.sum_congr rfl fun i _ => h i, Finset.sum_add_distrib, ← Finset.sum_mul, ← hp,
      Finset.sum_ite_eq' Finset.univ n]
    simp only [Finset.mem_univ, ite_true, map_mul, aeval_X, pderiv_mul]
    ring

/-- Invariance of `∑ ι! |u_ι|²` under a unitary substitution, for homogeneous polynomials. -/
theorem fnorm_aeval_unitary (U : κ → κ → ℂ)
    (hU : ∀ c : κ → ℂ, ∑ j, ‖∑ i, U i j * c i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2) :
    ∀ (k : ℕ) (R : MvPolynomial κ ℂ), R.IsHomogeneous k →
      fnorm (aeval (fun i => ∑ q, C (U i q) * X q) R) = fnorm R := by
  set L : κ → MvPolynomial κ ℂ := fun i => ∑ q, C (U i q) * X q with hL
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := fun i =>
    IsHomogeneous.sum _ _ _ fun q _ => isHomogeneous_C_mul_X (U i q) q
  have hLd : ∀ i j, pderiv j (L i) = C (U i j) := by
    intro i j
    simp only [hL, map_sum, pderiv_C_mul, pderiv_X]
    rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq
      rw [Pi.single_eq_of_ne hq, mul_zero]
    · simp
  intro k
  induction k with
  | zero =>
    intro R hR
    have h0 : R = C (R.coeff 0) := totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 hR.totalDegree_le)
    rw [h0, aeval_C, algebraMap_eq]
  | succ k ih =>
    intro R hR
    have hA : (aeval L R).IsHomogeneous (k + 1) := by
      have h := IsHomogeneous.eval₂ (f := (C : ℂ →+* MvPolynomial κ ℂ)) (g := L) hR
        (fun r => isHomogeneous_C κ r) hLhom
      rwa [one_mul] at h
    have h1 := sum_fnorm_pderiv hA
    have h2 := sum_fnorm_pderiv hR
    have h3 : ∑ j, fnorm (pderiv j (aeval L R)) = ∑ i, fnorm (pderiv i R) := by
      have h4 : ∀ j, pderiv j (aeval L R) = ∑ i, C (U i j) * aeval L (pderiv i R) := fun j => by
        simp only [pderiv_aeval_eq L R j, hLd]
      simp only [h4]
      rw [fnorm_unitary_combination U hU]
      refine Finset.sum_congr rfl fun i _ => ih _ ?_
      exact hR.pderiv
    rw [h1, h2] at h3
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 k.succ_ne_zero) h3

end QD.M5Polynomial
