module

public import UnboundedSpectral.Proofs.MultiplicityEquivalence.Cholesky
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.Nat.Nth
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Fibre vectors in `ℓ²(ℕ)` with a prescribed Gram matrix

For a matrix `a` with positive semidefinite leading blocks and Cholesky factor `L = chol a`, the vector
`fib a n = Σ_{k ≤ n} L n k • e (pos a k)`, where `pos a k` counts the nonzero pivots below `k`, has `⟪fib a n, fib a n'⟫ = a n n'`.
Finitely many pivots bound every finite block rank; infinitely many make the fibre vectors total.
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate ComplexOrder Matrix
open MeasureTheory

namespace UnboundedSpectral.MultiplicityEquivalence

/-- `ℓ²(ℕ)`. -/
noncomputable abbrev L2N := lp (fun _ : ℕ => ℂ) 2

/-- The standard basis vector `e j` of `ℓ²(ℕ)`. -/
noncomputable abbrev e (j : ℕ) : L2N := lp.single 2 j (1 : ℂ)

/-- The number of nonzero pivots of `chol a` below `k`. -/
noncomputable def pos (a : ℕ → ℕ → ℂ) (k : ℕ) : ℕ := Nat.count (fun m => chol a m m ≠ 0) k

/-- The fibre vector of index `n`. -/
noncomputable def fib (a : ℕ → ℕ → ℂ) (n : ℕ) : L2N :=
  ∑ k ∈ Finset.range (n + 1), chol a n k • e (pos a k)

theorem inner_e (i j : ℕ) : ⟪e i, e j⟫_ℂ = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst h
    simp
  · rw [lp.inner_single_left, lp.single_apply_ne 2 j _ h]
    simp [h]

theorem fib_eq_sum (a : ℕ → ℕ → ℂ) {n K : ℕ} (hn : n < K) :
    fib a n = ∑ k ∈ Finset.range K, chol a n k • e (pos a k) := by
  refine Finset.sum_subset (Finset.range_subset_range.2 hn) fun k _ hk => ?_
  rw [chol_of_gt a (by simpa using hk), zero_smul]

theorem pos_ne_of_ne (a : ℕ → ℕ → ℂ) {k k' : ℕ} (hk : chol a k k ≠ 0) (hk' : chol a k' k' ≠ 0) (h : k ≠ k') :
    pos a k ≠ pos a k' := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (Nat.count_strict_mono hk h).ne
  · exact (Nat.count_strict_mono hk' h).ne'

theorem inner_fib (a : ℕ → ℕ → ℂ) {n n' K : ℕ} (hn : n < K) (hn' : n' < K) :
    ⟪fib a n, fib a n'⟫_ℂ = ∑ k ∈ Finset.range K, conj (chol a n k) * chol a n' k := by
  rw [fib_eq_sum a hn, fib_eq_sum a hn', sum_inner]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [inner_sum]
  by_cases hk0 : chol a k k = 0
  · rw [chol_eq_zero_of_pivot a hk0]
    simp
  · rw [Finset.sum_eq_single k]
    · rw [inner_smul_left, inner_smul_right, inner_e]
      simp
    · intro k' _ hne
      by_cases hk'0 : chol a k' k' = 0
      · rw [chol_eq_zero_of_pivot a hk'0, zero_smul, inner_zero_right]
      · rw [inner_smul_left, inner_smul_right, inner_e]
        simp [pos_ne_of_ne a hk0 hk'0 hne.symm]
    · intro h
      exact absurd hk h

/-- **The Gram matrix of the fibre vectors is `a`.** -/
theorem inner_fib_eq {a : ℕ → ℕ → ℂ} (ha : ∀ N, (Matrix.of fun i j : Fin N => a i j).PosSemidef) (n n' : ℕ) :
    ⟪fib a n, fib a n'⟫_ℂ = a n n' := by
  rw [inner_fib a (Nat.lt_succ_of_le (le_max_left n n')) (Nat.lt_succ_of_le (le_max_right n n')),
    sum_chol_mul ha (Nat.lt_succ_of_le (le_max_left n n'))]

/-- With all pivots below `N`, every finite block of `a` has rank at most `N`. -/
theorem rank_le_of_pivot {a : ℕ → ℕ → ℂ} (ha : ∀ N, (Matrix.of fun i j : Fin N => a i j).PosSemidef) {N : ℕ}
    (hN : ∀ m, N ≤ m → chol a m m = 0) (F : Finset ℕ) : (Matrix.of fun i j : F => a i j).rank ≤ N := by
  let Y : Matrix (Fin N) F ℂ := Matrix.of fun m j => chol a j m
  have hY : (Matrix.of fun i j : F => a i j) = Yᴴ * Y := by
    ext i j
    rw [Matrix.of_apply, Matrix.mul_apply, ← sum_chol_mul ha (Nat.lt_succ_of_le (le_max_left (i : ℕ) (max j N)))]
    have hterm : ∀ x : Fin N, Yᴴ i x * Y x j = conj (chol a i x) * chol a j x := fun x => rfl
    rw [Finset.sum_congr rfl fun x _ => hterm x, Fin.sum_univ_eq_sum_range (fun m => conj (chol a i m) * chol a j m)]
    · refine (Finset.sum_subset (Finset.range_subset_range.2 ?_) fun m _ hm => ?_).symm
      · exact ((le_max_right _ N).trans (le_max_right _ _)).trans (Nat.le_succ _)
      · rw [chol_eq_zero_of_pivot a (hN m (by simpa using hm)), map_zero, zero_mul]
  rw [hY]
  exact (Matrix.rank_mul_le_right _ _).trans ((Matrix.rank_le_card_height Y).trans (by simp))

theorem single_pos_mem_span (a : ℕ → ℕ → ℂ) (K : ℕ) (hK : chol a K K ≠ 0) :
    e (pos a K) ∈ Submodule.span ℂ (Set.range (fib a)) := by
  induction K using Nat.strong_induction_on with
  | _ K ih =>
  have hfib : fib a K = ∑ k ∈ Finset.range K, chol a K k • e (pos a k) + chol a K K • e (pos a K) := by
    rw [fib, Finset.sum_range_succ]
  have hsum : ∑ k ∈ Finset.range K, chol a K k • e (pos a k) ∈ Submodule.span ℂ (Set.range (fib a)) := by
    refine Submodule.sum_mem _ fun k hk => ?_
    by_cases hk0 : chol a k k = 0
    · rw [chol_eq_zero_of_pivot a hk0, zero_smul]
      exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (ih k (by simpa using hk) hk0)
  have heq : e (pos a K) = (chol a K K)⁻¹ • (fib a K - ∑ k ∈ Finset.range K, chol a K k • e (pos a k)) := by
    rw [hfib, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hK, one_smul]
  rw [heq]
  exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span ⟨K, rfl⟩) hsum)

/-- **Totality.** With infinitely many nonzero pivots, every basis vector lies in the span of the fibre vectors. -/
theorem single_mem_span (a : ℕ → ℕ → ℂ) (hinf : {m | chol a m m ≠ 0}.Infinite) (j : ℕ) :
    e j ∈ Submodule.span ℂ (Set.range (fib a)) := by
  have h := single_pos_mem_span a _ (Nat.nth_mem_of_infinite hinf j)
  rwa [pos, Nat.count_nth_of_infinite hinf] at h

theorem eq_zero_of_inner_fib (a : ℕ → ℕ → ℂ) (hinf : {m | chol a m m ≠ 0}.Infinite) {g : L2N}
    (hg : ∀ n, ⟪g, fib a n⟫_ℂ = 0) : g = 0 := by
  have hle : Submodule.span ℂ (Set.range (fib a)) ≤ LinearMap.ker (innerSL ℂ g).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hg n
  ext j
  have hj := hle (single_mem_span a hinf j)
  rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, innerSL_apply_apply, lp.inner_single_right] at hj
  simpa using hj

theorem measurable_pos {a : ℕ → ℕ → ℝ → ℂ} (ha : ∀ i j, Measurable (a i j)) (k : ℕ) :
    Measurable fun s => pos (fun i j => a i j s) k := by
  have h : (fun s => pos (fun i j => a i j s) k) = fun s =>
      ∑ m ∈ Finset.range k, if chol (fun i j => a i j s) m m ≠ 0 then 1 else 0 := by
    funext s
    rw [pos, Nat.count_eq_card_filter_range, Finset.card_filter]
  rw [h]
  refine Finset.measurable_sum _ fun m _ => Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_eq_fun (measurable_chol ha m m) measurable_const).compl

theorem stronglyMeasurable_fib {a : ℕ → ℕ → ℝ → ℂ} (ha : ∀ i j, Measurable (a i j)) (n : ℕ) :
    StronglyMeasurable fun s => fib (fun i j => a i j s) n := by
  have h : (fun s => fib (fun i j => a i j s) n) = fun s => ∑ k ∈ Finset.range (n + 1),
      chol (fun i j => a i j s) n k • e (pos (fun i j => a i j s) k) := rfl
  rw [h]
  refine Finset.stronglyMeasurable_fun_sum (f := fun k s => chol (fun i j => a i j s) n k • e (pos (fun i j => a i j s) k))
    _ fun k _ => ?_
  have h1 : StronglyMeasurable fun s => e (pos (fun i j => a i j s) k) :=
    StronglyMeasurable.comp_measurable (f := fun j : ℕ => e j) .of_discrete (measurable_pos ha k)
  exact (measurable_chol ha n k).stronglyMeasurable.smul h1

end UnboundedSpectral.MultiplicityEquivalence
