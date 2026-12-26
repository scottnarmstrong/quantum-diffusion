module

public import QD.Proofs.Propagation.Chain

/-!
# Proposition 11.1: adding up increments along the doubling intervals

Source: (Step 1: "We apply ... at the time `s_a`, the intervening doubling times and the time of
comparison ... The sum is bounded by `C ∑_{h₀} h₀^{-0.2} ≤ Ch_a^{-0.2}`"). If a quantity `f` in `[0, ∞]` grows by at most
`c (2^k h_J)^{-p}` over every step inside the `k`th doubling interval, then from `x` to `y` it grows by at most
`c 2^p h(x)^{-p} / (1 - 2^{-p})`: run along the chain of times of `QD.Propagation.chainTimes` and sum
(`QD.Propagation.chain_sum_le`).
-/

@[expose] public section

open scoped ENNReal

namespace QD.Propagation

open QD.Lib.DoublingScales

/-- **Increments along the chain of doubling times.** -/
theorem chain_add {η sJ x y c p : ℝ} (f : ℝ → ℝ≥0∞) (hJpos : 0 < 1 - sJ + η) (hc : 0 ≤ c) (hp : 0 < p)
    (hx : sJ ≤ x) (hxy : x ≤ y) (hy : y < 1 + η)
    (hstep : ∀ (k : ℕ) (a b : ℝ), x ≤ a → dTime η (heightLength (1 - sJ) η) k ≤ a → a ≤ b →
      b ≤ dTime η (heightLength (1 - sJ) η) (k + 1) → b ≤ y →
      f b ≤ f a + ENNReal.ofReal (c * ((2 : ℝ) ^ k * heightLength (1 - sJ) η) ^ (-p))) :
    f y ≤ f x + ENNReal.ofReal (c * ((2 : ℝ) ^ p * heightLength (1 - x) η ^ (-p)) / (1 - (2 : ℝ) ^ (-p))) := by
  set hJ := heightLength (1 - sJ) η with hhJ
  have hJ0 : 0 < hJ := heightLength_pos' hJpos
  obtain ⟨k, j, hkx, hxk, hmono, hin⟩ := exists_chain (η := η) hJpos hx hxy hy
  set ss := chainTimes η hJ x y k j with hss
  have hss0 : ss 0 = x := chainTimes_zero _ _ _ _ _ _
  have hssl : ss (j + 1) = y := chainTimes_last _ _ _ _ _ _
  have hmono' : Monotone fun i : Fin (j + 2) => ss i := by
    refine Fin.monotone_iff_le_succ.2 fun i => ?_
    simpa using hmono i (by omega)
  have hrange : ∀ i ≤ j + 1, x ≤ ss i ∧ ss i ≤ y := by
    intro i hi
    have h1 := hmono' (show (0 : Fin (j + 2)) ≤ ⟨i, by omega⟩ from Fin.zero_le _)
    have h2 := hmono' (show (⟨i, by omega⟩ : Fin (j + 2)) ≤ ⟨j + 1, by omega⟩ from Fin.mk_le_mk.2 hi)
    simp only [Fin.val_zero] at h1 h2
    rw [hss0] at h1
    rw [hssl] at h2
    exact ⟨h1, h2⟩
  set β : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal (c * ((2 : ℝ) ^ (k + (i - 1)) * hJ) ^ (-p)) with hβ
  have hind : ∀ i, i ≤ j + 1 → f (ss i) ≤ f x + ∑ i' ∈ Finset.Icc 1 i, β i' := by
    intro i
    induction i with
    | zero => intro _; rw [hss0]; simp
    | succ i ih =>
      intro hi
      obtain ⟨hlo, hhi⟩ := hin (i + 1) (by omega) hi
      simp only [Nat.add_sub_cancel] at hlo hhi
      have hle : ss i ≤ ss (i + 1) := hmono i (by omega)
      have hs := hstep (k + i) (ss i) (ss (i + 1)) (hrange i (by omega)).1 hlo hle hhi (hrange (i + 1) hi).2
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ i + 1)]
      have hβi : β (i + 1) = ENNReal.ofReal (c * ((2 : ℝ) ^ (k + i) * hJ) ^ (-p)) := by
        simp only [hβ, Nat.add_sub_cancel]
      rw [hβi, ← add_assoc]
      exact hs.trans (add_le_add_left (ih (by omega)) _)
  have hfin := hind (j + 1) le_rfl
  rw [hssl] at hfin
  refine hfin.trans (add_le_add le_rfl ?_)
  have hxpos : 0 < 1 - x + η := by linarith
  have hhx : heightLength (1 - x) η < 2 * ((2 : ℝ) ^ k * hJ) := by
    have := heightLength_lt hxk (one_sub_dTime_add_pos η hJ0 (k + 1))
    rw [heightLength_dTime η hJ0, pow_succ] at this
    linarith
  rw [hβ, ← ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg hc (Real.rpow_nonneg (by positivity) _)]
  exact ENNReal.ofReal_le_ofReal (chain_sum_le hc hJ0 (heightLength_pos' hxpos) hp hhx j)

end QD.Propagation
