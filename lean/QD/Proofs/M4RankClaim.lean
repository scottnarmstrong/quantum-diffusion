module

public import QD.Statements.M4.M4RankClaim

/-!
# Proof of `M4RankClaim` ((8.6))

For the continuation `M ≤ R ≤ L ≤ 2h`, the box has side at most `⌈h₀⁴⌉ ≤ 2h⁴`, and `q_pol = 10⁹`, so the left side is at most
`h^{17/(2q_pol)}`. With jumps the inequality is the choice of `q_pol`.
-/

public section

namespace QD.M4RankClaim

/-- A box with all sides of length `k` has `k³` sites. -/
private lemma card_box_of_side (lo hi : Fin 3 → ℤ) (k : ℕ) (h : ∀ i, boxSide lo hi i = (k : ℤ)) :
    (box lo hi).card = k ^ 3 := by
  have h' : ∀ i, (hi i + 1 - lo i).toNat = k := by
    intro i
    have := h i
    unfold boxSide at this
    omega
  rw [box, Pi.card_Icc]
  simp only [Int.card_Icc, h', Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- The start of the doubling interval is at most the current length. -/
private lemma doublingStart_le {hIn hFin h : ℝ} (h0 : 0 < hIn) (hle : hIn ≤ h) : M4.doublingStart hIn hFin h ≤ h := by
  have h1 : 1 ≤ h / hIn := (one_le_div h0).2 hle
  have h2 : (M4.doublingIndex hIn hFin h : ℝ) ≤ Real.logb 2 (h / hIn) := by
    refine le_trans ?_ (Nat.floor_le (Real.logb_nonneg one_lt_two h1))
    exact_mod_cast min_le_left _ _
  have h3 := (Real.le_logb_iff_rpow_le one_lt_two (lt_of_lt_of_le one_pos h1)).1 h2
  rw [Real.rpow_natCast] at h3
  rw [M4.doublingStart, mul_comm]
  exact (le_div_iff₀ h0).1 h3

/-- The numerics of (8.6) for the continuation. -/
private lemma rank_le {N h : ℝ} (hN : 0 ≤ N) (hh : 1 ≤ h) (hNh : N ≤ h ^ 17) :
    N ^ (1 / (2 * (10 ^ 9 : ℝ))) ≤ (h ^ (1 / 10 ^ 4 : ℝ)) ^ (1 / 20 : ℝ) := by
  have h0 : 0 ≤ h := zero_le_one.trans hh
  refine (Real.rpow_le_rpow hN hNh (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul h0, ← Real.rpow_mul h0]
  exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)

theorem proof : QD.M4RankClaim.Stmt := by
  intro cstar _ _ a b _ _ _
  refine ⟨4, by norm_num, ?_⟩
  intro qpol qstar Cd fo ν₀ _ hν L hL n Λ _ c _ _ M _ E η _ hη _ s₀ sIn sFin s _ _ hInFin hFin1 hη0 hIns hsFin _ _ _ _ _ _ _ _
    cont J fc qmax further _ hcont hjump hf h ff fF h₀ 𝒦 hL2 Λ' hΛ'
  cases cont with
  | false =>
    obtain ⟨_, _, _, hrank, _, _⟩ := hjump rfl
    have hΛ : Λ' = Λ := hΛ'
    have hfF : fF = L ^ (1 / 10 ^ 4 : ℝ) := rfl
    rw [hΛ, hfF, ← Real.rpow_mul (by linarith)]
    refine hrank.trans_eq ?_
    norm_num
  | true =>
    obtain ⟨_, _, hM, hq, _⟩ := hcont rfl
    have hΛ : M4.IsContinuationBox Λ n h₀ Λ' := hΛ'
    have hfF : fF = h ^ (1 / 10 ^ 4 : ℝ) := rfl
    rw [hfF, hq, Nat.cast_pow, Nat.cast_ofNat]
    have hh : 2 ≤ h := by linarith
    have hpos : ∀ t, t ≤ sFin → 0 < 1 - t + η := by
      intro t ht
      rcases hη.eq_or_lt with h1 | h1
      · have := hη0 h1.symm
        linarith
      · linarith
    have hInpos : 0 < hf sIn := Real.rpow_pos_of_pos (hpos sIn hInFin.le) _
    have hmono : hf sIn ≤ h :=
      Real.rpow_le_rpow_of_nonpos (hpos s hsFin) (by linarith) (by norm_num)
    have h₀le : h₀ ≤ h := doublingStart_le hInpos hmono
    have h₀0 : 0 ≤ h₀ := mul_nonneg hInpos.le (by positivity)
    obtain ⟨_, lo, hi, _, hbox, hside⟩ := hΛ
    have hcard : Λ'.card = (min n ⌈h₀ ^ 4⌉₊) ^ 3 := by
      rw [hbox]
      exact card_box_of_side lo hi _ hside
    refine rank_le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (one_le_two.trans hh) ?_
    have hMh : (M : ℝ) ≤ h ^ 2 := by
      have h1 : M3.lengthR L ν₀ ≤ L := by
        refine (Real.rpow_le_rpow_of_exponent_le (by linarith) (show ν₀ ≤ 1 by linarith)).trans_eq (Real.rpow_one L)
      have h2 : 2 * h ≤ h ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hh (by linarith)
      linarith
    have hside' : ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℝ) ≤ h ^ 5 := by
      have h1 : ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℝ) ≤ (⌈h₀ ^ 4⌉₊ : ℝ) := by exact_mod_cast min_le_right _ _
      have h2 := Nat.ceil_lt_add_one (show 0 ≤ h₀ ^ 4 by positivity)
      have h3 : h₀ ^ 4 ≤ h ^ 4 := pow_le_pow_left₀ h₀0 h₀le 4
      have h4 : (1 : ℝ) ≤ h ^ 4 := one_le_pow₀ (by linarith)
      have h5 : 2 * h ^ 4 ≤ h ^ 5 := by
        rw [pow_succ' h 4]
        exact mul_le_mul_of_nonneg_right hh (by positivity)
      linarith
    have hcard' : (Λ'.card : ℝ) ≤ h ^ 15 := by
      rw [hcard, Nat.cast_pow, show h ^ 15 = (h ^ 5) ^ 3 by ring]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hside' 3
    rw [show h ^ 17 = h ^ 2 * h ^ 15 by ring]
    exact mul_le_mul hMh hcard' (Nat.cast_nonneg _) (by positivity)

end QD.M4RankClaim
