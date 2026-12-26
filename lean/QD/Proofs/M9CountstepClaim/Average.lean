module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination

/-!
# `M9CountstepClaim`: a random choice of sites (proof of Proposition 14.1)

"Draw `N_*` distinct sites uniformly from these sites. The expected sum of squared Hilbert–Schmidt norms of the off-diagonal blocks
of the compression is bounded by …". Averaged over all `N`-element subsets `A` of a set `s` of `n` sites, a pair of distinct
sites lies in `A` for at most `C(n-2, N-2)` of the `C(n, N)` subsets, a fraction `N(N-1)/(n(n-1))`. So some subset has
off-diagonal sum at most that fraction of the off-diagonal sum over `s`.
-/

@[expose] public section

namespace QD.M9CountstepClaim

variable {α : Type*} [DecidableEq α]

/-- The off-diagonal sum `∑_{x ≠ y, x, y ∈ A} w x y`, written over a fixed set `s ⊇ A`. -/
noncomputable def offSum (s A : Finset α) (w : α → α → ℝ) : ℝ :=
  ∑ x ∈ s, ∑ y ∈ s, if x ∈ A ∧ y ∈ A ∧ x ≠ y then w x y else 0

lemma choose_two_mul (m k : ℕ) : (m + 2) * (m + 1) * m.choose k = (m + 2).choose (k + 2) * ((k + 2) * (k + 1)) := by
  have h1 := Nat.add_one_mul_choose_eq m k
  have h2 := Nat.add_one_mul_choose_eq (m + 1) (k + 1)
  calc (m + 2) * (m + 1) * m.choose k = (m + 2) * ((m + 1) * m.choose k) := by ring
    _ = (m + 1 + 1) * (m + 1).choose (k + 1) * (k + 1) := by rw [h1]; ring
    _ = (m + 2).choose (k + 2) * ((k + 2) * (k + 1)) := by rw [h2]; ring

/-- Two distinct sites of `s` lie in at most `C(n-2, N-2)` of the `N`-element subsets of `s`. -/
lemma card_filter_pair_le (s : Finset α) (N : ℕ) {x y : α} (hxy : x ≠ y) (hx : x ∈ s) (hy : y ∈ s) :
    ((s.powersetCard N).filter fun A => x ∈ A ∧ y ∈ A).card ≤ (s.card - 2).choose (N - 2) := by
  have hc : ((s.erase x).erase y).card = s.card - 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hy⟩), Finset.card_erase_of_mem hx]
    omega
  rw [← hc, ← Finset.card_powersetCard]
  refine Finset.card_le_card_of_injOn (fun A => (A.erase x).erase y) ?_ ?_
  · intro A hA
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hA
    obtain ⟨⟨hAs, hAN⟩, hxA, hyA⟩ := hA
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    refine ⟨Finset.erase_subset_erase _ (Finset.erase_subset_erase _ hAs), ?_⟩
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨Ne.symm hxy, hyA⟩), Finset.card_erase_of_mem hxA, hAN]
    omega
  · intro A hA B hB hAB
    rw [Finset.mem_coe, Finset.mem_filter] at hA hB
    have hA' : A = insert x (insert y ((A.erase x).erase y)) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hA.2.2⟩), Finset.insert_erase hA.2.1]
    have hB' : B = insert x (insert y ((B.erase x).erase y)) := by
      rw [Finset.insert_erase (Finset.mem_erase.2 ⟨Ne.symm hxy, hB.2.2⟩), Finset.insert_erase hB.2.1]
    rw [hA', hB']
    change insert x (insert y ((A.erase x).erase y)) = insert x (insert y ((B.erase x).erase y))
    rw [show (A.erase x).erase y = (B.erase x).erase y from hAB]

/-- **Some `N`-element subset has at most the average off-diagonal sum** (proof of Proposition
14.1). -/
lemma exists_subset_offSum_le (s : Finset α) {N : ℕ} (hN2 : 2 ≤ N) (hNs : N ≤ s.card) (w : α → α → ℝ)
    (hw : ∀ x y, 0 ≤ w x y) :
    ∃ A ⊆ s, A.card = N ∧ (s.card : ℝ) * (s.card - 1) * offSum s A w ≤ N * (N - 1) * offSum s s w := by
  classical
  set P := s.powersetCard N with hP
  have hPne : P.Nonempty := Finset.powersetCard_nonempty.2 hNs
  obtain ⟨m, hm⟩ : ∃ m, s.card = m + 2 := ⟨s.card - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  set c : ℕ := (s.card - 2).choose (N - 2) with hc
  -- swapping the sums
  have hswap : ∑ A ∈ P, offSum s A w ≤ c * offSum s s w := by
    unfold offSum
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    by_cases hxy : x = y
    · simp [hxy]
    · have hcount : ∑ A ∈ P, (if x ∈ A ∧ y ∈ A ∧ x ≠ y then w x y else 0) =
          ((P.filter fun A => x ∈ A ∧ y ∈ A).card : ℝ) * w x y := by
        rw [Finset.card_filter, Nat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun A _ => ?_
        by_cases h : x ∈ A ∧ y ∈ A
        · simp [h, hxy]
        · have h'' : ¬ (x ∈ A ∧ y ∈ A ∧ x ≠ y) := fun h' => h ⟨h'.1, h'.2.1⟩
          simp only [h, h'', ite_false, Nat.cast_zero, zero_mul]
      have hb := card_filter_pair_le s N hxy hx hy
      have hin : x ∈ s ∧ y ∈ s ∧ x ≠ y := ⟨hx, hy, hxy⟩
      rw [hcount]
      simp only [hin, ne_eq, not_false_eq_true, and_self, ite_true]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (hw x y)
  have hid : (s.card : ℝ) * (s.card - 1) * c = P.card * ((N : ℝ) * (N - 1)) := by
    rw [hP, Finset.card_powersetCard, hc, hm, hk]
    have := choose_two_mul m k
    simp only [Nat.add_sub_cancel] at this ⊢
    have h' : ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) * (m.choose k : ℝ) =
        ((m + 2).choose (k + 2) : ℝ) * (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ)) := by exact_mod_cast this
    push_cast at h' ⊢
    linear_combination h'
  have hsum : ∑ A ∈ P, (s.card : ℝ) * (s.card - 1) * offSum s A w ≤ ∑ A ∈ P, (N : ℝ) * (N - 1) * offSum s s w := by
    rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    have hn1 : (0 : ℝ) ≤ (s.card : ℝ) * (s.card - 1) := by
      rw [hm]; push_cast; nlinarith
    calc (s.card : ℝ) * (s.card - 1) * ∑ A ∈ P, offSum s A w ≤ (s.card : ℝ) * (s.card - 1) * (c * offSum s s w) :=
          mul_le_mul_of_nonneg_left hswap hn1
      _ = P.card * ((N : ℝ) * (N - 1) * offSum s s w) := by rw [← mul_assoc, hid]; ring
  obtain ⟨A, hA, hle⟩ := Finset.exists_le_of_sum_le hPne hsum
  rw [hP, Finset.mem_powersetCard] at hA
  exact ⟨A, hA.1, hA.2, hle⟩

end QD.M9CountstepClaim
