module

public import QD.Proofs.M8Distances.CBound
public import QD.Proofs.M8Distances.DispJump
public import QD.Lib.M8Path

/-!
# Lemma 13.8, Step 4: the correction time before a correction (§13.2)

The correction times are `s₀`, `1 - (2^iℓ_in)^{-2}` (`i ≥ 1`, `2^iℓ_in < ℓ`) and `s_fin`. Each correction time `c > s₀` has a
previous one `c'` (`IsCorrectionInterval c' c`); either the interval is a full doubling of `h̃`, `1 - c' = 4(1 - c)`, or
`c = s_fin` (the last interval, shortened): `prev_correction`.
-/

@[expose] public section

namespace QD.M8Distances

/-- The time `1 - (2^kℓ_in)^{-2}`. -/
noncomputable def dyadicTime (ℓin : ℝ) (k : ℕ) : ℝ := 1 - (2 ^ k * ℓin) ^ (-2 : ℝ)

lemma dyadicTime_zero (ℓin : ℝ) : dyadicTime ℓin 0 = M8.startTime ℓin := by
  simp [dyadicTime, M8.startTime]

lemma dyadicTime_strictMono {ℓin : ℝ} (hL : 0 < ℓin) : StrictMono (dyadicTime ℓin) := by
  intro k m hkm
  have h1 : 2 ^ k * ℓin < 2 ^ m * ℓin :=
    mul_lt_mul_of_pos_right (pow_lt_pow_right₀ one_lt_two hkm) hL
  have hk0 : 0 < 2 ^ k * ℓin := by positivity
  have h2 : (2 ^ k * ℓin) ^ 2 < (2 ^ m * ℓin) ^ 2 := pow_lt_pow_left₀ h1 hk0.le (by norm_num)
  have h3 : ((2 ^ m * ℓin) ^ 2)⁻¹ < ((2 ^ k * ℓin) ^ 2)⁻¹ := (inv_lt_inv₀ (by positivity) (by positivity)).2 h2
  unfold dyadicTime
  rw [rpow_neg_two_eq hk0, rpow_neg_two_eq (by positivity)]
  linarith

lemma dyadicTime_lt_finTime {ℓ ℓin : ℝ} (hL : 0 < ℓin) {k : ℕ} (hk : 2 ^ k * ℓin < ℓ) :
    dyadicTime ℓin k < M8.finTime ℓ := by
  have hk0 : 0 < 2 ^ k * ℓin := by positivity
  have h2 : (2 ^ k * ℓin) ^ 2 < ℓ ^ 2 := pow_lt_pow_left₀ hk hk0.le (by norm_num)
  have h3 : (ℓ ^ 2)⁻¹ < ((2 ^ k * ℓin) ^ 2)⁻¹ := (inv_lt_inv₀ (pow_pos (hk0.trans hk) 2) (by positivity)).2 h2
  unfold dyadicTime M8.finTime
  rw [rpow_neg_two_eq hk0, rpow_neg_two_eq (hk0.trans hk)]
  linarith

lemma one_sub_dyadicTime_succ {ℓin : ℝ} (hL : 0 < ℓin) (k : ℕ) :
    1 - dyadicTime ℓin k = 4 * (1 - dyadicTime ℓin (k + 1)) := by
  unfold dyadicTime
  rw [rpow_neg_two_eq (by positivity), rpow_neg_two_eq (by positivity), pow_succ]
  field_simp
  ring

/-- The dyadic time `k` is a correction time when `2^kℓ_in < ℓ`. -/
lemma isCorrectionTime_dyadic {ℓ ℓin : ℝ} {k : ℕ} (hk : 2 ^ k * ℓin < ℓ) :
    M8.IsCorrectionTime ℓ ℓin (dyadicTime ℓin k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact Or.inl (dyadicTime_zero ℓin)
  · exact Or.inr (Or.inl ⟨k, hk0, hk, rfl⟩)

/-- **The previous correction time.** -/
lemma prev_correction {ℓ ℓin c : ℝ} (hL : 1 ≤ ℓin) (hc : M8.IsCorrectionTime ℓ ℓin c)
    (h0 : M8.startTime ℓin < c) :
    ∃ c', IsCorrectionInterval ℓ ℓin c' c ∧ (1 - c' = 4 * (1 - c) ∨ c = M8.finTime ℓ) := by
  have hL0 : 0 < ℓin := by linarith
  have hmono := dyadicTime_strictMono hL0
  rcases hc with h | ⟨i, hi1, hiℓ, rfl⟩ | h
  · exact absurd h (ne_of_gt h0)
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    have hkℓ : 2 ^ k * ℓin < ℓ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (Nat.le_succ k)) hL0.le) hiℓ
    refine ⟨dyadicTime ℓin k, ⟨isCorrectionTime_dyadic hkℓ, Or.inr (Or.inl ⟨k + 1, hi1, hiℓ, rfl⟩),
      hmono (Nat.lt_succ_self k), ?_⟩, Or.inl (one_sub_dyadicTime_succ hL0 k)⟩
    rintro s hs ⟨h1, h2⟩
    change s < dyadicTime ℓin (k + 1) at h2
    rcases hs with rfl | ⟨m, -, -, rfl⟩ | rfl
    · rw [← dyadicTime_zero] at h1
      exact absurd (hmono.lt_iff_lt.1 h1) (Nat.not_lt_zero k)
    · have a1 := hmono.lt_iff_lt.1 h1
      have a2 := hmono.lt_iff_lt.1 h2
      omega
    · exact absurd h2 (not_lt.2 (dyadicTime_lt_finTime hL0 hiℓ).le)
  · obtain ⟨c', ⟨hc', hlt⟩, hmax⟩ := Set.exists_max_image {s : ℝ | M8.IsCorrectionTime ℓ ℓin s ∧ s < c} id
      ((QD.Lib.M8Path.finite_correctionTimes hL).subset fun s hs => hs.1) ⟨M8.startTime ℓin, Or.inl rfl, h0⟩
    exact ⟨c', ⟨hc', Or.inr (Or.inr h), hlt, fun s hs hb => not_le.2 hb.1 (hmax s ⟨hs, hb.2⟩)⟩, Or.inr h⟩

end QD.M8Distances
