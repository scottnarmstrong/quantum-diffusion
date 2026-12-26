module

public import QD.Proofs.M6DistanceClaim.Doubling

/-!
# `M6DistanceClaim`: the doubling times as times of the path

The doubling times `t_k` as nonnegative times, the comparisons they allow (`h(u) ≤ 2h(t_j)` for `t_j ≤ u ≤ t_{j+1}`), and the
last doubling time `t_K ≤ s ≤ t_{K+1}` with `K ≤ C_b(1 + log M)` when `h(s) ≤ M^b` (§10.4, `M6TraceClaim`).
-/

@[expose] public section

open scoped NNReal

namespace QD.M6DistanceClaim

/-- The doubling time `t_k` as a time of the path. -/
noncomputable def ndt (η : ℝ) (k : ℕ) : ℝ≥0 :=
  (dtime η k).toNNReal

variable {η : ℝ}

lemma coe_ndt (hη : 0 ≤ η) (k : ℕ) : (ndt η k : ℝ) = dtime η k :=
  Real.coe_toNNReal _ (dtime_nonneg hη k)

lemma ndt_zero : ndt η 0 = 0 := by
  simp [ndt, dtime_zero]

lemma ndt_mono (hη : 0 ≤ η) : Monotone (ndt η) := fun _ _ h => Real.toNNReal_le_toNNReal (dtime_mono hη h)

lemma height_ndt (hη : 0 ≤ η) (k : ℕ) : heightLength (1 - ndt η k) η = heightLength 1 η * 2 ^ k := by
  rw [coe_ndt hη, height_dtime hη]

/-- The height at zero, `h(1 - 0) = h(1)`. -/
lemma height_zero_time : heightLength (1 - ((0 : ℝ≥0) : ℝ)) η = heightLength 1 η := by
  simp

/-- Between `t_j` and `t_{j+1}` the height at most doubles. -/
lemma height_le_two (hη : 0 ≤ η) {u : ℝ≥0} (hu : 0 < 1 - u + η) {j : ℕ} (hj : u ≤ ndt η (j + 1)) :
    heightLength (1 - u) η ≤ 2 * heightLength (1 - ndt η j) η := by
  have hp : 0 < 1 - dtime η (j + 1) + η := by
    rw [one_sub_dtime_add]
    have : (0 : ℝ) < 1 + η := by linarith
    positivity
  have h1 := (height_le_iff hu (by rwa [← coe_ndt hη] at hp)).2 (NNReal.coe_le_coe.2 hj)
  rw [height_ndt hη, pow_succ] at h1
  rw [height_ndt hη]
  linarith

/-- The last doubling time before `s`, with `K ≤ L` when `h(1) 2^k ≤ B` implies `k ≤ L`. -/
lemma doubling_steps (hη : 0 ≤ η) {s : ℝ≥0} (hpos : 0 < 1 - s + η) {B L : ℝ}
    (hsB : heightLength (1 - s) η ≤ B) (hN : ∀ k : ℕ, heightLength 1 η * 2 ^ k ≤ B → (k : ℝ) ≤ L) :
    ∃ K : ℕ, (K : ℝ) ≤ L ∧ ndt η K ≤ s ∧ s ≤ ndt η (K + 1) := by
  have hp : ∀ k, 0 < 1 - dtime η k + η := fun k => by
    rw [one_sub_dtime_add]
    have : (0 : ℝ) < 1 + η := by linarith
    positivity
  have hk : ∀ k, dtime η k ≤ s → (k : ℝ) ≤ L := fun k hk => by
    refine hN k ?_
    rw [← height_dtime hη]
    exact ((height_le_iff (hp k) hpos).2 hk).trans hsB
  obtain ⟨K, -, hKs, hh⟩ := exists_last hη s.2 hpos ⌊L⌋₊ fun k h => Nat.le_floor (hk k h)
  refine ⟨K, hk K hKs, ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, coe_ndt hη]
    exact hKs
  · rw [← NNReal.coe_le_coe, coe_ndt hη]
    refine (height_le_iff hpos (hp _)).1 ?_
    rw [height_dtime hη, pow_succ]
    rw [height_dtime hη] at hh
    exact hh.trans_eq (by ring)

end QD.M6DistanceClaim
