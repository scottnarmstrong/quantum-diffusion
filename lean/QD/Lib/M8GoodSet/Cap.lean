module

public import QD.Defs.M8.Setup
public import QD.Lib.BlockDecay
public import QD.Lib.PersistShared
public import QD.Lib.Walk
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# `QD.Lib.M8GoodSet`: the cap of the stop, the doubling of `h̃` on a stretch, `‖G‖ ≤ ℓ²`

proof of Lemma 13.8. Lemma 7.12 is applied on `[s_a, σ ∧ r]` for rational times `r < t` close to the reached
time `t` (`capStop`, `capStop_facts`, `exists_rat_cap`): on `[s_a, σ ∧ r] ⊆ [s_a, t)` every upper bound `u_*` of the errors on
`[s_a, t]` bounds `𝗆ᵢ`, and countably many caps keep the exceptional sets null. On a stretch between consecutive correction
times `h̃ = (1 - s)^{-1/2}` at most doubles (`one_sub_le_four_mul`, `heightLength_le_two_mul`, §13.2, Step 1 of
Lemma 13.8). The resolvent at an upper parameter is bounded by `η⁻¹`, at `z_j` by `ℓ²` (`norm_shifted_param_le`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix Matrix.Norms.L2Operator

namespace QD.Lib.M8GoodSet

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The cap of the stop at a deterministic time -/

/-! ### `h̃` at most doubles between consecutive correction times -/

lemma rpow_neg_two {x : ℝ} (hx : 0 < x) : x ^ (-2 : ℝ) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_two]

lemma le_finTime {ℓ ℓin s : ℝ} (hL : 0 < ℓin) (hLℓ : ℓin ≤ ℓ) (h : M8.IsCorrectionTime ℓ ℓin s) :
    s ≤ M8.finTime ℓ := by
  have hℓ : 0 < ℓ := hL.trans_le hLℓ
  unfold M8.finTime
  rcases h with rfl | ⟨i, -, hi, rfl⟩ | rfl
  · unfold M8.startTime
    rw [rpow_neg_two hL, rpow_neg_two hℓ]
    have := inv_anti₀ (pow_pos hL 2) (pow_le_pow_left₀ hL.le hLℓ 2)
    linarith
  · have h2 : 0 < 2 ^ i * ℓin := by positivity
    rw [rpow_neg_two h2, rpow_neg_two hℓ]
    have := inv_anti₀ (pow_pos h2 2) (pow_le_pow_left₀ h2.le hi.le 2)
    linarith
  · exact le_rfl

/-- **`h̃` at most doubles on a stretch**: `1 - s_a ≤ 4(1 - s_b)` for consecutive correction times `s_a < s_b`. -/
theorem one_sub_le_four_mul {ℓ ℓin sa sb : ℝ} (hL : 0 < ℓin) (hLℓ : ℓin ≤ ℓ) (ha : M8.IsCorrectionTime ℓ ℓin sa)
    (hb : M8.IsCorrectionTime ℓ ℓin sb) (hab : sa < sb)
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) : 1 - sa ≤ 4 * (1 - sb) := by
  have hℓ : 0 < ℓ := hL.trans_le hLℓ
  have hbF := le_finTime hL hLℓ hb
  -- `s_a = 1 - (2^i ℓ_in)^{-2}`
  obtain ⟨i, hi⟩ : ∃ i : ℕ, 1 - sa = ((2 ^ i * ℓin) ^ 2)⁻¹ := by
    rcases ha with rfl | ⟨i, -, -, rfl⟩ | rfl
    · exact ⟨0, by simp [M8.startTime, rpow_neg_two hL]⟩
    · exact ⟨i, by rw [rpow_neg_two (by positivity)]; ring⟩
    · exact absurd hbF (not_le.2 hab)
  have hq : ((2 ^ (i + 1) * ℓin) ^ 2)⁻¹ = ((2 ^ i * ℓin) ^ 2)⁻¹ / 4 := by
    rw [pow_succ]
    field_simp
    ring
  have h2 : 0 < 2 ^ (i + 1) * ℓin := by positivity
  suffices h : ((2 ^ (i + 1) * ℓin) ^ 2)⁻¹ ≤ 1 - sb by rw [hi]; rw [hq] at h; linarith
  by_cases hlt : 2 ^ (i + 1) * ℓin < ℓ
  · have hc : M8.IsCorrectionTime ℓ ℓin (1 - (2 ^ (i + 1) * ℓin) ^ (-2 : ℝ)) :=
      Or.inr (Or.inl ⟨i + 1, by omega, hlt, rfl⟩)
    rw [rpow_neg_two h2] at hc
    have hsa : sa < 1 - ((2 ^ (i + 1) * ℓin) ^ 2)⁻¹ := by
      have : 0 < ((2 ^ i * ℓin) ^ 2)⁻¹ := by positivity
      rw [hq]
      linarith
    have := hcons _ hc
    push Not at this
    linarith [this hsa]
  · push Not at hlt
    have := inv_anti₀ (pow_pos hℓ 2) (pow_le_pow_left₀ hℓ.le hlt 2)
    unfold M8.finTime at hbF
    rw [rpow_neg_two hℓ] at hbF
    linarith

/-- `h̃(t) ≤ 2h̃(s_a)` at every time of a stretch `[s_a, s_b]` between consecutive correction times. -/
theorem heightLength_le_two_mul {ℓ ℓin sa sb : ℝ} (hL : 0 < ℓin) (hLℓ : ℓin ≤ ℓ) (ha : M8.IsCorrectionTime ℓ ℓin sa)
    (hb : M8.IsCorrectionTime ℓ ℓin sb) (hab : sa < sb)
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ (sa < s' ∧ s' < sb)) {t : ℝ} (htb : t ≤ sb) :
    heightLength (1 - t) 0 ≤ 2 * heightLength (1 - sa) 0 := by
  have hℓ : 0 < ℓ := hL.trans_le hLℓ
  have h4 := one_sub_le_four_mul hL hLℓ ha hb hab hcons
  have hb1 : sb < 1 := by
    have := le_finTime hL hLℓ hb
    unfold M8.finTime at this
    rw [rpow_neg_two hℓ] at this
    have : 0 < (ℓ ^ 2)⁻¹ := by positivity
    linarith
  have ht : 0 < 1 - t + 0 := by linarith
  have hs : 0 < 1 - sa + 0 := by linarith
  have e1 := QD.Lib.PersistShared.heightLength_sq ht
  have e2 := QD.Lib.PersistShared.heightLength_sq hs
  have hp : heightLength (1 - t) 0 ^ 2 ≤ (2 * heightLength (1 - sa) 0) ^ 2 := by
    rw [mul_pow, e1, e2, add_zero, add_zero]
    rw [inv_le_iff_one_le_mul₀' (by linarith)]
    rw [show (1 - t) * (2 ^ 2 * (1 - sa)⁻¹) = 4 * (1 - t) / (1 - sa) by field_simp; ring]
    rw [one_le_div (by linarith)]
    linarith
  exact (pow_le_pow_iff_left₀ (Real.rpow_nonneg (by linarith) _)
    (mul_nonneg zero_le_two (Real.rpow_nonneg (by linarith) _)) two_ne_zero).1 hp

/-! ### The resolvent at an upper parameter -/

/-- `‖G_s(z)‖ ≤ (Im z)⁻¹` for an upper solution of a Hermitian input, `s ≤ 1`. -/
lemma norm_shifted_le_inv_im {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s : ℝ} (hs : s ≤ 1) {z : ℂ} {g : Λ → ℂ}
    (hg : IsUpperSolution H (walkMatrix c Λ) s z g) : ‖shiftedResolvent H (walkMatrix c Λ) s z g‖ ≤ z.im⁻¹ := by
  refine QD.Lib.BlockDecay.norm_shifted_le hH _ s z g hg.2.1.1 hg.1 fun x => ?_
  refine le_add_of_nonneg_right (mul_nonneg (by linarith) ?_)
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun y _ => mul_nonneg (QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y) (hg.2.2 y)

end QD.Lib.M8GoodSet
