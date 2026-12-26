module

public import QD.Defs.M8.Setup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 13.13: the sizes of the cells and the inequalities which hold for large `Θ`

proof of Lemma 13.13.
-/

public section

open Filter Real

namespace QD.M8Transport

/-- The inequalities of the proof that hold for large `Θ`; `cm = c_many`. -/
structure Large (cm D Θ : ℝ) : Prop where
  ge : 64 ≤ Θ
  logle : log Θ ≤ Θ ^ (0.15 : ℝ)
  dlog : D + 5 ≤ 5 * log Θ
  pairs : 64 ≤ Θ ^ (0.2 : ℝ)
  pivots : 32 ≤ Θ ^ (0.7 : ℝ)
  strips : 48 ≤ cm * Θ ^ (0.15 : ℝ)
  paths : 6000000 ≤ cm * Θ ^ (0.135 : ℝ)
  greedy : 1000000 ≤ cm * Θ ^ (1.135 : ℝ)

lemma eventually_le_mul_rpow {cm : ℝ} (hcm : 0 < cm) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    ∀ᶠ Θ : ℝ in atTop, a ≤ cm * Θ ^ y :=
  ((tendsto_rpow_atTop hy).const_mul_atTop hcm).eventually_ge_atTop a

lemma eventually_large {cm D : ℝ} (hcm : 0 < cm) : ∀ᶠ Θ : ℝ in atTop, Large cm D Θ := by
  have h1 : ∀ᶠ Θ : ℝ in atTop, log Θ ≤ Θ ^ (0.15 : ℝ) := by
    filter_upwards [(isLittleO_log_rpow_atTop (r := 0.15) (by norm_num)).bound one_pos,
      eventually_ge_atTop (1 : ℝ)] with Θ h hΘ
    rw [one_mul, norm_of_nonneg (log_nonneg hΘ),
      norm_of_nonneg (rpow_nonneg (zero_le_one.trans hΘ) _)] at h
    exact h
  have h2 : ∀ᶠ Θ : ℝ in atTop, D + 5 ≤ 5 * log Θ :=
    (tendsto_log_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 5)).eventually_ge_atTop _
  have h3 : ∀ᶠ Θ : ℝ in atTop, (64 : ℝ) ≤ Θ ^ (0.2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  have h4 : ∀ᶠ Θ : ℝ in atTop, (32 : ℝ) ≤ Θ ^ (0.7 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _
  filter_upwards [eventually_ge_atTop (64 : ℝ), h1, h2, h3, h4,
    eventually_le_mul_rpow hcm (y := 0.15) (by norm_num) 48,
    eventually_le_mul_rpow hcm (y := 0.135) (by norm_num) 6000000,
    eventually_le_mul_rpow hcm (y := 1.135) (by norm_num) 1000000] with Θ a b c d e f g h
  exact ⟨a, b, c, d, e, f, g, h⟩

lemma rpow_mul_rpow_eq {Θ : ℝ} (h : 0 < Θ) {a b c : ℝ} (habc : a + b = c) : Θ ^ a * Θ ^ b = Θ ^ c := by
  rw [← rpow_add h, habc]

/-- The sizes `k`, `⌊Θ^{1.05}/k⌋`, `⌊Θ^{0.90}/k⌋`, `m_cells`, `m_rows`. -/
lemma sizes {Θ : ℝ} (h : 64 ≤ Θ) :
    (2 ≤ M8.cellSide Θ ∧ Θ ^ (0.25 : ℝ) / 2 ≤ M8.cellSide Θ ∧ (M8.cellSide Θ : ℝ) ≤ Θ ^ (0.25 : ℝ)) ∧
      (Θ ^ (0.8 : ℝ) / 2 ≤ (⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ : ℝ) ∧
        (⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ : ℝ) ≤ 2 * Θ ^ (0.8 : ℝ)) ∧
      (Θ ^ (0.65 : ℝ) / 2 ≤ (⌊Θ ^ (0.90 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ : ℝ) ∧
        (⌊Θ ^ (0.90 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ : ℝ) ≤ 2 * Θ ^ (0.65 : ℝ)) ∧
      (1 ≤ ⌊Θ ^ (0.90 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ ∧
        ⌊Θ ^ (0.90 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊ ≤ ⌊Θ ^ (1.05 : ℝ) / (M8.cellSide Θ : ℝ)⌋₊) := by
  have hΘ : 0 < Θ := lt_of_lt_of_le (by norm_num) h
  have h1 : 1 ≤ Θ := le_trans (by norm_num) h
  set t := Θ ^ (0.25 : ℝ) with ht
  have ht2 : (2 : ℝ) ≤ t := by
    have h16 : (16 : ℝ) ^ (0.25 : ℝ) = 2 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℝ) by norm_num, ← rpow_mul zero_le_two]
      norm_num
    exact h16 ▸ rpow_le_rpow (by norm_num) (le_trans (by norm_num) h) (by norm_num)
  have hk2 : 2 ≤ M8.cellSide Θ := by
    rw [M8.cellSide, Nat.le_floor_iff (rpow_nonneg hΘ.le _), show (1 / 4 : ℝ) = 0.25 by norm_num, ← ht]
    exact_mod_cast ht2
  have hku : (M8.cellSide Θ : ℝ) ≤ t := by
    rw [M8.cellSide, show (1 / 4 : ℝ) = 0.25 by norm_num, ← ht]
    exact Nat.floor_le (rpow_nonneg hΘ.le _)
  have hkl : t / 2 ≤ (M8.cellSide Θ : ℝ) := by
    have h2 : t < (M8.cellSide Θ : ℝ) + 1 := by
      rw [M8.cellSide, show (1 / 4 : ℝ) = 0.25 by norm_num, ← ht]
      exact Nat.lt_floor_add_one t
    linarith
  set k := (M8.cellSide Θ : ℝ) with hk
  have hk0 : 0 < k := lt_of_lt_of_le (by linarith) hkl
  have key : ∀ a b : ℝ, a = b + 0.25 → Θ ^ b ≤ Θ ^ a / k ∧ Θ ^ a / k ≤ 2 * Θ ^ b := by
    intro a b hab
    have e : Θ ^ a = Θ ^ b * t := (rpow_mul_rpow_eq hΘ hab.symm).symm
    have hb : 0 < Θ ^ b := rpow_pos_of_pos hΘ _
    constructor
    · rw [le_div_iff₀ hk0, e]
      exact mul_le_mul_of_nonneg_left hku hb.le
    · rw [div_le_iff₀ hk0, e]
      have := mul_le_mul_of_nonneg_left (show t ≤ 2 * k by linarith) hb.le
      linarith
  have big : ∀ b : ℝ, 0.25 ≤ b → 2 ≤ Θ ^ b := fun b hb => ht2.trans (rpow_le_rpow_of_exponent_le h1 hb)
  have fl : ∀ a b : ℝ, a = b + 0.25 → 0.25 ≤ b →
      Θ ^ b / 2 ≤ (⌊Θ ^ a / k⌋₊ : ℝ) ∧ (⌊Θ ^ a / k⌋₊ : ℝ) ≤ 2 * Θ ^ b := by
    intro a b hab hb
    obtain ⟨h2, h3⟩ := key a b hab
    have h4 := Nat.lt_floor_add_one (Θ ^ a / k)
    have h5 := big b hb
    exact ⟨by linarith, (Nat.floor_le (div_nonneg (rpow_nonneg hΘ.le _) hk0.le)).trans h3⟩
  refine ⟨⟨hk2, hkl, hku⟩, fl 1.05 0.8 (by norm_num) (by norm_num), fl 0.90 0.65 (by norm_num) (by norm_num),
    ?_, ?_⟩
  · refine Nat.le_floor ?_
    rw [Nat.cast_one]
    exact le_trans (le_trans one_le_two (big 0.65 (by norm_num))) (key 0.90 0.65 (by norm_num)).1
  · exact Nat.floor_le_floor (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le h1 (by norm_num)) hk0.le)

/-- `ρ = ⌊2 k^{0.02}⌋ + 7` separates the enlarged sets and is at most `9 Θ^{0.005}`. -/
lemma radius_bounds {Θ : ℝ} (h : 64 ≤ Θ) :
    2 * ⌈(M8.cellSide Θ : ℝ) ^ (1.02 : ℝ)⌉₊ + 2 + 3 * M8.cellSide Θ <
        M8.cellSide Θ * (⌊2 * (M8.cellSide Θ : ℝ) ^ (0.02 : ℝ)⌋₊ + 7) ∧
      2 * ((⌊2 * (M8.cellSide Θ : ℝ) ^ (0.02 : ℝ)⌋₊ + 7 : ℕ) : ℝ) + 1 ≤ 19 * Θ ^ (0.005 : ℝ) := by
  have hΘ : 0 < Θ := lt_of_lt_of_le (by norm_num) h
  have h1 : 1 ≤ Θ := le_trans (by norm_num) h
  obtain ⟨⟨hk2, -, hku⟩, -⟩ := sizes h
  set k := M8.cellSide Θ with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (zero_lt_two.trans_le hk2)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (one_le_two.trans hk2)
  set v := (k : ℝ) ^ (0.02 : ℝ) with hv
  have hv0 : 0 ≤ v := rpow_nonneg hk0.le _
  have hfl := Nat.floor_le (mul_nonneg zero_le_two hv0)
  have hfl' := Nat.lt_floor_add_one (2 * v)
  constructor
  · have hL := Nat.ceil_lt_add_one (rpow_nonneg hk0.le (1.02 : ℝ))
    have e : (k : ℝ) ^ (1.02 : ℝ) = k * v := by
      rw [hv]
      nth_rewrite 2 [← rpow_one (k : ℝ)]
      rw [← rpow_add hk0]
      norm_num
    have h2 : (k : ℝ) * (2 * v + 6) ≤ k * ((⌊2 * v⌋₊ : ℝ) + 7) :=
      mul_le_mul_of_nonneg_left (by linarith) hk0.le
    have h3 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h4 : 2 * (⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ : ℝ) + 2 + 3 * k < k * ((⌊2 * v⌋₊ : ℝ) + 7) := by
      rw [e] at hL ⊢
      linarith
    exact_mod_cast h4
  · have h2 : v ≤ Θ ^ (0.005 : ℝ) := by
      refine (rpow_le_rpow hk0.le hku (by norm_num)).trans_eq ?_
      rw [← rpow_mul hΘ.le]
      norm_num
    have h3 : 1 ≤ Θ ^ (0.005 : ℝ) := one_le_rpow h1 (by norm_num)
    push_cast
    linarith

end QD.M8Transport
