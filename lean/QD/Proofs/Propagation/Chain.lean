module

public import QD.Proofs.Propagation.Intervals

/-!
# Proposition 11.1: chains of times through the doubling intervals

Source: (Step 1): "We apply the second assertion of Proposition 7.3 at the time `s_a`, the
intervening doubling times and the time of comparison. ... The sum is bounded by `C ∑_{h₀} h₀^{-0.2} ≤ Ch_a^{-0.2}`, where the
first interval starts at length at least `h_a/2`." For `x ≤ y` before `1 + η` (with `x ≥ s_J`) the chain is
`ss₀ = x`, `ssᵢ = a_{k+i}` (`1 ≤ i ≤ j`), `ss_{j+1} = y`, where `a_k ≤ x < a_{k+1}` and `a_{k+j} ≤ y < a_{k+j+1}`; its `i`th step
lies in the doubling interval `k + i - 1`, and the sum of `c (2^{k+i-1} h_J)^{-p}` over the steps is at most
`c 2^p h(x)^{-p} / (1 - 2^{-p})`.
-/

@[expose] public section

namespace QD.Propagation

open QD.Lib.DoublingScales

/-- The chain of times from `x` through the doubling times `a_{k+1}, …, a_{k+j}` to `y`. -/
noncomputable def chainTimes (η hJ x y : ℝ) (k j : ℕ) (i : ℕ) : ℝ :=
  if i = 0 then x else if i ≤ j then dTime η hJ (k + i) else y

lemma chainTimes_zero (η hJ x y : ℝ) (k j : ℕ) : chainTimes η hJ x y k j 0 = x := by simp [chainTimes]

lemma chainTimes_last (η hJ x y : ℝ) (k j : ℕ) : chainTimes η hJ x y k j (j + 1) = y := by simp [chainTimes]

lemma chainTimes_mid (η hJ x y : ℝ) (k j : ℕ) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ j) :
    chainTimes η hJ x y k j i = dTime η hJ (k + i) := by
  have : i ≠ 0 := by omega
  simp [chainTimes, this, h2]

lemma chainTimes_high (η hJ x y : ℝ) (k j : ℕ) {i : ℕ} (h : j < i) : chainTimes η hJ x y k j i = y := by
  have : i ≠ 0 := by omega
  have h' : ¬ i ≤ j := by omega
  simp [chainTimes, this, h']

/-- The chain exists: `x` and `y` lie in doubling intervals `k ≤ k + j`, and the steps of the chain lie in the doubling
intervals `k + i - 1`, `i = 1, …, j + 1`. -/
theorem exists_chain {η sJ x y : ℝ} (hJpos : 0 < 1 - sJ + η) (hx : sJ ≤ x) (hxy : x ≤ y) (hy : y < 1 + η) :
    ∃ k j : ℕ,
      let hJ := heightLength (1 - sJ) η
      let ss := chainTimes η hJ x y k j
      dTime η hJ k ≤ x ∧ x < dTime η hJ (k + 1) ∧
      (∀ i < j + 1, ss i ≤ ss (i + 1)) ∧
      ∀ i, 1 ≤ i → i ≤ j + 1 → dTime η hJ (k + (i - 1)) ≤ ss (i - 1) ∧ ss i ≤ dTime η hJ (k + (i - 1) + 1) := by
  set hJ := heightLength (1 - sJ) η with hhJ
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  have hd0 : dTime η hJ 0 = sJ := dTime_zero hJpos
  have hmono := dTime_mono η hJ0
  obtain ⟨k, hkx, hxk⟩ := exists_dTime_le η (hJ := hJ) (t := x) (by rw [hd0]; exact hx) (by linarith)
  obtain ⟨m, hmy, hym⟩ := exists_dTime_le η (hJ := hJ) (t := y) (by rw [hd0]; linarith) hy
  have hkm : k ≤ m := by
    by_contra h
    have : dTime η hJ (m + 1) ≤ dTime η hJ k := hmono (by omega)
    linarith
  refine ⟨k, m - k, ?_⟩
  intro hJ' ss
  set j := m - k with hj
  have hss : ∀ i, ss i = chainTimes η hJ x y k j i := fun i => rfl
  refine ⟨hkx, hxk, ?_, ?_⟩
  · intro i hi
    rw [hss, hss]
    rcases Nat.eq_zero_or_pos i with hi0 | hi0
    · subst hi0
      rw [chainTimes_zero]
      by_cases hj0 : 1 ≤ j
      · rw [chainTimes_mid η hJ x y k j le_rfl hj0]
        exact hxk.le.trans (hmono (by omega))
      · rw [chainTimes_high η hJ x y k j (by omega)]
        exact hxy
    · rw [chainTimes_mid η hJ x y k j hi0 (by omega)]
      by_cases hij : i + 1 ≤ j
      · rw [chainTimes_mid η hJ x y k j (by omega) hij]
        exact hmono (by omega)
      · rw [chainTimes_high η hJ x y k j (by omega)]
        have : k + i = m := by omega
        rw [this]
        exact hmy
  · intro i hi1 hij
    rw [hss, hss]
    constructor
    · by_cases hi : i - 1 = 0
      · rw [hi, chainTimes_zero, Nat.add_zero]
        exact hkx
      · rw [chainTimes_mid η hJ x y k j (by omega) (by omega)]
    · by_cases hij' : i ≤ j
      · rw [chainTimes_mid η hJ x y k j hi1 hij']
        exact le_of_eq (congrArg _ (by omega))
      · rw [chainTimes_high η hJ x y k j (by omega)]
        have : k + (i - 1) + 1 = m + 1 := by omega
        rw [this]
        exact hym.le

/-- The sum over the steps of a chain: `∑_{i=1}^{j+1} c (2^{k+i-1} h_J)^{-p} ≤ c 2^p h(x)^{-p} / (1 - 2^{-p})` when
`h(x) < 2^{k+1} h_J`. -/
theorem chain_sum_le {c hJ hx p : ℝ} (hc : 0 ≤ c) (hJ0 : 0 < hJ) (hx0 : 0 < hx) (hp : 0 < p) {k : ℕ}
    (hxk : hx < 2 * ((2 : ℝ) ^ k * hJ)) (j : ℕ) :
    ∑ i ∈ Finset.Icc 1 (j + 1), c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) ≤
      c * ((2 : ℝ) ^ p * hx ^ (-p)) / (1 - (2 : ℝ) ^ (-p)) := by
  have hshift : ∑ i ∈ Finset.Icc 1 (j + 1), c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p) =
      ∑ i ∈ Finset.range (j + 1), c * ((2 : ℝ) ^ (k + i) * hJ) ^ (-p) := by
    rw [Finset.range_eq_Ico, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr (by simp) fun i _ => ?_
    congr 4
    omega
  rw [hshift]
  refine (sum_geom_le hc hJ0 hp j k).trans ?_
  have hden : 0 < 1 - (2 : ℝ) ^ (-p) := by
    have : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    linarith
  have hcmp : ((2 : ℝ) ^ k * hJ) ^ (-p) ≤ (2 : ℝ) ^ p * hx ^ (-p) := by
    have h1 : hx / 2 ≤ (2 : ℝ) ^ k * hJ := by linarith
    have h2 := Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith : -p ≤ 0)
    rw [Real.div_rpow hx0.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at h2
    exact h2.trans_eq (mul_comm _ _)
  gcongr

end QD.Propagation
