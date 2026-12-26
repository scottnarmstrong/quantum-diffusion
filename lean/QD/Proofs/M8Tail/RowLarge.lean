module

public import QD.Proofs.M8Tail.RowNumProb
public import QD.Proofs.M8Tail.Step1Cuts
public import QD.Defs.M1.Shifted
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The eventual numerics of Step 1 (proof of Lemma 13.9), plan item (P0)

"… with probability at least `1 - Cn³e^{-cℓ_in^{0.001}}`", "`≤ ℓ_in^{-0.015}h(s')²`". For a large length `L = ℓ_in`:
`4k(2C + 4) ≤ L^{0.003}` and `8C ≤ L^{0.0009}` with `k ≤ 2C_vol log L + 4` stretches, and the union bound
`4kL^{C_vol}e^{-L^{0.001}} ≤ L^{-K}` (`eventually_row`). The ratio `Q = (1 - s₁)/(1 - s')` is in `[1, L^{10^{-7}}]` and
`(s' - s₁)h(s')² ≤ Q` from the two hypotheses of `RowBound` on `s₁`, `s'` (`ratio_bounds`); the number of stretches of
`exists_cuts` is at most one more than the number of inner points (`cuts_card_le`); `h` increases in time (`height_mono`).
-/

@[expose] public section

open Filter Real

namespace QD.M8Tail

lemma eventually_log_le {r : ℝ} (hr : 0 < r) (A : ℝ) : ∀ᶠ L : ℝ in atTop, A * Real.log L ≤ L ^ r / 2 := by
  have h := ((isLittleO_log_rpow_atTop hr).const_mul_left A).def (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with L h hL
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL _)] at h
  linarith [Real.le_norm_self (A * Real.log L)]

lemma eventually_const_le {r : ℝ} (hr : 0 < r) (B : ℝ) : ∀ᶠ L : ℝ in atTop, B ≤ L ^ r / 2 := by
  filter_upwards [(tendsto_rpow_atTop hr).eventually_ge_atTop (2 * B)] with L h
  linarith

/-- **The eventual numerics of Step 1.** -/
theorem eventually_row {Cvol : ℝ} (hCvol : 0 ≤ Cvol) (C K : ℝ) : ∀ᶠ L : ℝ in atTop,
    1 ≤ L ∧ 4 * (2 * Cvol * Real.log L + 4) * (2 * C + 4) ≤ L ^ (0.003 : ℝ) ∧ 8 * C ≤ L ^ (9 / 10000 : ℝ) ∧
      4 * (2 * Cvol * Real.log L + 4) * L ^ Cvol * Real.exp (-(L ^ (1 / 1000 : ℝ))) ≤ L ^ (-K) := by
  have hl := (isLittleO_log_id_atTop.const_mul_left (2 * Cvol)).def (show (0 : ℝ) < 1 / 2 by norm_num)
  filter_upwards [eventually_ge_atTop (8 : ℝ), eventually_log_le (show (0 : ℝ) < 0.003 by norm_num) (8 * Cvol * (2 * C + 4)),
    eventually_const_le (show (0 : ℝ) < 0.003 by norm_num) (16 * (2 * C + 4)),
    (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10000 by norm_num)).eventually_ge_atTop (8 * C), hl,
    eventually_log_le (show (0 : ℝ) < 1 / 1000 by norm_num) (|Cvol + 1 + K|),
    eventually_const_le (show (0 : ℝ) < 1 / 1000 by norm_num) (Real.log 4)] with L hL8 h1 h2 h3 h4 h5 h6
  have hL0 : 0 < L := by linarith
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  refine ⟨by linarith, by nlinarith, h3, ?_⟩
  -- the number of stretches is at most `L`
  have hA : 2 * Cvol * Real.log L + 4 ≤ L := by
    rw [id, Real.norm_of_nonneg hL0.le] at h4
    linarith [Real.le_norm_self (2 * Cvol * Real.log L)]
  set x := L ^ (1 / 1000 : ℝ)
  set a := Cvol + 1 + K
  have key : 4 * L ^ a ≤ Real.exp x := by
    rw [Real.rpow_def_of_pos hL0, show (4 : ℝ) = Real.exp (Real.log 4) by rw [Real.exp_log (by norm_num)], ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have : Real.log L * a ≤ |a| * Real.log L := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (le_abs_self a) hlog
    linarith
  have hpos : 0 ≤ 4 * (2 * Cvol * Real.log L + 4) := by
    have := mul_nonneg (mul_nonneg zero_le_two hCvol) hlog
    linarith
  have hsplit : L ^ Cvol * L = L ^ a * L ^ (-K) := by
    rw [← Real.rpow_add_one hL0.ne', ← Real.rpow_add hL0]
    congr 1
    simp only [a]
    ring
  calc 4 * (2 * Cvol * Real.log L + 4) * L ^ Cvol * Real.exp (-x)
      ≤ 4 * L * L ^ Cvol * Real.exp (-x) := by gcongr
    _ = (4 * L ^ a * Real.exp (-x)) * L ^ (-K) := by rw [mul_assoc 4 L, mul_comm L, hsplit]; ring
    _ ≤ 1 * L ^ (-K) := by
        gcongr
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos x)]
        exact key
    _ = L ^ (-K) := one_mul _

/-- **The ratio `Q = (1 - s₁)/(1 - s')` and the length of the time interval.** -/
theorem ratio_bounds {L η s₁ s' : ℝ} (hL : 1 ≤ L) (hη : 0 < η) (hs : s₁ < s') (hs' : s' < 1)
    (hh : heightLength (1 - s') 0 ≤ heightLength (1 - s') η * L ^ ((10 : ℝ) ^ (-8 : ℤ)))
    (h₁ : 1 - s₁ + η ≤ L ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) * (1 - s' + η)) :
    1 ≤ (1 - s₁) / (1 - s') ∧ (1 - s₁) / (1 - s') ≤ L ^ (1 / 10 ^ 7 : ℝ) ∧
      (s' - s₁) * heightLength (1 - s') η ^ 2 ≤ (1 - s₁) / (1 - s') := by
  have hτ : 0 < 1 - s' := by linarith
  have hL0 : 0 < L := by linarith
  have hsq : ∀ y : ℝ, 0 < y → (y ^ (-(1 / 2 : ℝ))) ^ 2 = y⁻¹ := fun y hy => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy.le]
    norm_num [Real.rpow_neg_one]
  -- `1 - s' + η ≤ L^{2·10^{-8}}(1 - s')`
  have h2 : 1 - s' + η ≤ L ^ (2 * (10 : ℝ) ^ (-8 : ℤ)) * (1 - s') := by
    have hp : 0 ≤ heightLength (1 - s') 0 := Real.rpow_nonneg (by linarith) _
    have hsq' := pow_le_pow_left₀ hp hh 2
    rw [mul_pow, heightLength, heightLength, add_zero, hsq _ hτ, hsq _ (by linarith), ← Real.rpow_natCast,
      ← Real.rpow_mul hL0.le] at hsq'
    rw [inv_le_iff_one_le_mul₀ hτ] at hsq'
    have e : (1 - s' + η)⁻¹ * L ^ ((10 : ℝ) ^ (-8 : ℤ) * ((2 : ℕ) : ℝ)) * (1 - s') =
        (L ^ (2 * (10 : ℝ) ^ (-8 : ℤ)) * (1 - s')) / (1 - s' + η) := by
      rw [show (10 : ℝ) ^ (-8 : ℤ) * ((2 : ℕ) : ℝ) = 2 * (10 : ℝ) ^ (-8 : ℤ) by push_cast; ring]
      field_simp
    rw [e, one_le_div (by linarith)] at hsq'
    exact hsq'
  have hQ : 1 - s₁ ≤ L ^ (1 / 10 ^ 7 : ℝ) * (1 - s') := by
    have e : L ^ (1 / 10 ^ 7 : ℝ) = L ^ (8 * (10 : ℝ) ^ (-8 : ℤ)) * L ^ (2 * (10 : ℝ) ^ (-8 : ℤ)) := by
      rw [← Real.rpow_add hL0]
      norm_num
    rw [e, mul_assoc]
    nlinarith [Real.rpow_nonneg hL0.le (8 * (10 : ℝ) ^ (-8 : ℤ))]
  refine ⟨(one_le_div hτ).2 (by linarith), (div_le_iff₀ hτ).2 hQ, ?_⟩
  rw [heightLength, hsq _ (by linarith), ← div_eq_mul_inv, div_le_div_iff₀ (by linarith) hτ]
  nlinarith

/-- `h` increases in time. -/
lemma height_mono {η r s' : ℝ} (hpos : 0 < 1 - s' + η) (hr : r ≤ s') :
    heightLength (1 - r) η ≤ heightLength (1 - s') η :=
  Real.rpow_le_rpow_of_nonpos hpos (by linarith) (by norm_num)

/-- The number of stretches of `exists_cuts` is at most one more than the number of inner points. -/
lemma cuts_card_le {T : Finset ℝ} {k : ℕ} {c : ℕ → ℝ} (hc : ∀ i < k, c i < c (i + 1))
    (hT : ∀ i, 0 < i → i < k → c i ∈ T) : k ≤ T.card + 1 := by
  have hmono : StrictMonoOn c (Set.Iic k) := by
    have : ∀ i j, i < j → j ≤ k → c i < c j := by
      intro i j hij hjk
      induction j with
      | zero => omega
      | succ j ih =>
        rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h | rfl
        · exact (ih h (by omega)).trans (hc j (by omega))
        · exact hc i (by omega)
    exact fun i _ j hj hij => this i j hij hj
  have hinj : Set.InjOn c (Finset.Ioo 0 k : Set ℕ) :=
    hmono.injOn.mono fun i hi => by simp at hi ⊢; omega
  have h1 := Finset.card_le_card_of_injOn c (fun i hi => by simp at hi; exact hT i hi.1 hi.2) hinj
  simp at h1
  omega

end QD.M8Tail
