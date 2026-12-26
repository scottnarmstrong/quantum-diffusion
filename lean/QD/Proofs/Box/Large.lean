module

public import QD.Defs.M8.Setup
public import QD.Lib.M8Lengths

/-!
# Proposition 13.2: the numerical conditions for large `M`

The orders of (13.10) (`ℓ ≤ Θ^{b₂}` and `Θ ≤ ℓ_in^{10^{34}}`) and the smallness conditions used by the assembly.
-/

@[expose] public section

open Filter
open scoped ENNReal

namespace QD.Box

/-- Conditions on `ℓ_in` alone. -/
lemma large_L {κ Cr Cs : ℝ} (hκ : 0 < κ) : ∀ᶠ L : ℝ in atTop,
    2 ≤ L ∧ 2 * (L ^ ((10 : ℝ) ^ (-16 : ℤ)) + 1 + 3) ^ 3 ≤ L ∧ L ^ (-0.01 : ℝ) ≤ κ / 4 ∧ L ^ (-0.01 : ℝ) ≤ 1 ∧
      Cr * L ^ (-8 : ℝ) ≤ 1 / 10 ∧ Cs * (L ^ ((10 : ℝ) ^ (-16 : ℤ))) ^ (8 : ℕ) / L ^ (10 : ℕ) ≤ 1 / 10 := by
  set r : ℝ := (10 : ℝ) ^ (-16 : ℤ) with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : 0 < 1 - r * 3 := by rw [hr]; norm_num
  have hr2 : 0 < 10 - r * 8 := by rw [hr]; norm_num
  have h0 : ∀ a : ℝ, 0 < a → ∀ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop, C * x ^ (-a) ≤ ε := by
    intro a ha C ε hε
    have h := (tendsto_rpow_neg_atTop ha).const_mul C
    rw [mul_zero] at h
    exact h.eventually_le_const hε
  filter_upwards [eventually_ge_atTop (2 : ℝ), (tendsto_rpow_atTop hr1).eventually_ge_atTop 250,
    h0 0.01 (by norm_num) 1 (κ / 4) (by positivity), h0 0.01 (by norm_num) 1 1 one_pos,
    h0 8 (by norm_num) Cr (1 / 10) (by norm_num), h0 (10 - r * 8) hr2 Cs (1 / 10) (by norm_num)]
    with L hL h1 h2 h3 h4 h5
  have hL0 : 0 < L := by linarith
  rw [one_mul] at h2 h3
  refine ⟨hL, ?_, h2, h3, h4, ?_⟩
  · set R := L ^ r with hR
    have hR1 : 1 ≤ R := Real.one_le_rpow (by linarith) hr0
    have h6 : (R + 1 + 3) ^ 3 ≤ (5 * R) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
    have e : L ^ (1 - r * 3) * R ^ 3 = L := by
      rw [hR, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_add hL0, Nat.cast_ofNat, sub_add_cancel, Real.rpow_one]
    have h7 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ R ^ 3 by positivity)
    rw [e] at h7
    nlinarith only [h6, h7]
  · have e : Cs * (L ^ r) ^ (8 : ℕ) / L ^ (10 : ℕ) = Cs * L ^ (-(10 - r * 8)) := by
      rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_natCast L 10, mul_div_assoc, ← Real.rpow_sub hL0]
      push_cast
      ring_nf
    rw [e]
    exact h5

/-- The count of sites of the observation cube: the smallness `2 r ℓ_in^{10} ≤ (κ/4)² M n_obs` of the rank. -/
lemma large_nObs {κ cbox : ℝ} (hκ : 0 < κ) (hcbox : 0 < cbox) : ∀ᶠ M : ℕ in atTop,
    ∀ Θ : ℝ, (M : ℝ) ^ (0.9 : ℝ) ≤ Θ → 1 ≤ M8.cellSide Θ →
      0 < M8.nObs M Θ cbox ∧
      2 * (Θ * M8.ellIn M Θ ^ (20050 : ℝ)) * M8.ellIn M Θ ^ (10 : ℕ) ≤ (κ / 4) ^ 2 * M * M8.nObs M Θ cbox := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  set r : ℝ := (10 : ℝ) ^ (-9 : ℤ) with hr
  have hr0 : 0 < r := by positivity
  have ha : (0 : ℝ) < 0.05 - r * 20060 := by rw [hr]; norm_num
  have hb : (0 : ℝ) < 1 / 2 - r * 20060 := by rw [hr]; norm_num
  -- the first case: conditions on `Θ`
  have h1 : ∀ᶠ Θ : ℝ in atTop, 4 ≤ Θ ∧ 64 ≤ κ ^ 2 * Θ ^ (0.05 - r * 20060) := by
    filter_upwards [eventually_ge_atTop (4 : ℝ), ((tendsto_rpow_atTop ha).const_mul_atTop
      (show 0 < κ ^ 2 by positivity)).eventually_ge_atTop 64] with Θ h h'
    exact ⟨h, h'⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.1 h1
  have h09 : (0 : ℝ) < 0.9 := by norm_num
  have h2 : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ T₀ ≤ x ^ (0.9 : ℝ) ∧ 1 + Real.log x ≤ x ^ (1 / 2 : ℝ) ∧
      1 ≤ cbox * x ^ (0.9 - 1 / 2 : ℝ) ∧ 64 ≤ κ ^ 2 * cbox * x ^ (1 / 2 - r * 20060) := by
    have hh : (0 : ℝ) < 1 / 2 := by norm_num
    have h3 := (isLittleO_log_rpow_atTop hh).def (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop h09).eventually_ge_atTop T₀, h3,
      (tendsto_rpow_atTop hh).eventually_ge_atTop 2,
      ((tendsto_rpow_atTop (show (0 : ℝ) < 0.9 - 1 / 2 by norm_num)).const_mul_atTop hcbox).eventually_ge_atTop 1,
      ((tendsto_rpow_atTop hb).const_mul_atTop
        (show 0 < κ ^ 2 * cbox by positivity)).eventually_ge_atTop 64] with x hx h4 h5 h6 h7 h8
    refine ⟨hx, h4, ?_, h7, h8⟩
    rw [Real.norm_of_nonneg (Real.log_nonneg hx), Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at h5
    linarith
  filter_upwards [hcast.eventually h2] with M hM Θ hΘ hcell
  obtain ⟨hM1, hMT, hlog, hbox9, hbig⟩ := hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hΘT : T₀ ≤ Θ := hMT.trans hΘ
  obtain ⟨hΘ4, hΘbig⟩ := hT₀ Θ hΘT
  have hΘ0 : 0 < Θ := by linarith
  have hpow : ∀ x : ℝ, 0 < x → (x ^ r) ^ (20050 : ℝ) * (x ^ r) ^ (10 : ℕ) = x ^ (r * 20060) := by
    intro x hx
    rw [← Real.rpow_natCast (x ^ r) 10, ← Real.rpow_add (Real.rpow_pos_of_pos hx _), ← Real.rpow_mul hx.le]
    congr 1
    push_cast
    ring
  have key : 0 < M8.nObs M Θ cbox ∧ 32 * (Θ * M8.ellIn M Θ ^ (20050 : ℝ) * M8.ellIn M Θ ^ (10 : ℕ)) ≤
      κ ^ 2 * M * M8.nObs M Θ cbox := by
    unfold M8.nObs M8.ellIn
    by_cases hs : M8.IsSmallOrbitalCase M Θ
    · rw [ite_eq_left hs, ite_eq_left hs, ← hr, mul_assoc Θ, hpow Θ hΘ0]
      set k := M8.cellSide Θ with hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hcell
      have hk4 : (k : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := Nat.floor_le (Real.rpow_nonneg hΘ0.le _)
      set P := Θ ^ (1.05 : ℝ) with hP
      have hP0 : 0 < P := Real.rpow_pos_of_pos hΘ0 _
      have h3 : P / 2 ≤ ((k * ⌊P / (k : ℝ)⌋₊ : ℕ) : ℝ) := by
        have h4 : P / (k : ℝ) - 1 < (⌊P / (k : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor _
        have h5 := mul_lt_mul_of_pos_left h4 hk0
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hk0.ne'] at h5
        have h6 : Θ ^ (1 / 4 : ℝ) * 2 ≤ P := by
          have e : P = Θ ^ (1 / 4 : ℝ) * Θ ^ (0.8 : ℝ) := by
            rw [hP, ← Real.rpow_add hΘ0]
            norm_num
          rw [e]
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hΘ0.le _)
          have h7 : (4 : ℝ) ^ (1 / 2 : ℝ) ≤ Θ ^ (0.8 : ℝ) :=
            (Real.rpow_le_rpow (by norm_num) hΘ4 (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
          have e4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
            rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          linarith
        push_cast
        linarith
      have h8 : (0 : ℝ) < ((k * ⌊P / (k : ℝ)⌋₊ : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) h3
      refine ⟨by exact_mod_cast h8, ?_⟩
      have e : P = Θ * Θ ^ (r * 20060) * Θ ^ (0.05 - r * 20060) := by
        rw [hP]
        nth_rewrite 2 [← Real.rpow_one Θ]
        rw [← Real.rpow_add hΘ0, ← Real.rpow_add hΘ0]
        congr 1
        ring
      have h9 := mul_le_mul_of_nonneg_left hΘbig
        (show 0 ≤ Θ * Θ ^ (r * 20060) by positivity)
      have h10 : κ ^ 2 * P / 2 ≤ κ ^ 2 * M * ((k * ⌊P / (k : ℝ)⌋₊ : ℕ) : ℝ) := by
        have h11 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ κ ^ 2 by positivity)
        have h12 : κ ^ 2 * ((k * ⌊P / (k : ℝ)⌋₊ : ℕ) : ℝ) ≤ κ ^ 2 * M * ((k * ⌊P / (k : ℝ)⌋₊ : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hM1) h8.le
        linarith
      refine le_trans ?_ h10
      rw [e]
      nlinarith only [h9]
    · rw [ite_eq_right hs, ite_eq_right hs, ← hr, mul_assoc Θ, hpow M hM0]
      set l := Real.log (Real.exp 1 * M) with hl
      have hl1 : l = 1 + Real.log M := by
        rw [hl, Real.log_mul (Real.exp_pos 1).ne' hM0.ne', Real.log_exp]
      have hl0 : 0 < l := by
        rw [hl1]
        linarith [Real.log_nonneg hM1]
      have h3 : 1 ≤ cbox * Θ / l := by
        rw [one_le_div hl0, hl1]
        refine hlog.trans ?_
        have h4 : (M : ℝ) ^ (1 / 2 : ℝ) * 1 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (cbox * (M : ℝ) ^ (0.9 - 1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hbox9 (Real.rpow_nonneg hM0.le _)
        have e : (M : ℝ) ^ (1 / 2 : ℝ) * (cbox * (M : ℝ) ^ (0.9 - 1 / 2 : ℝ)) = cbox * (M : ℝ) ^ (0.9 : ℝ) := by
          rw [mul_left_comm, ← Real.rpow_add hM0]
          norm_num
        rw [mul_one, e] at h4
        exact h4.trans (mul_le_mul_of_nonneg_left hΘ hcbox.le)
      have h5 : cbox * Θ / l / 2 ≤ (⌊cbox * Θ / l⌋₊ : ℝ) := by
        have h6 : cbox * Θ / l - 1 < (⌊cbox * Θ / l⌋₊ : ℝ) := Nat.sub_one_lt_floor _
        have h7 : (1 : ℝ) ≤ (⌊cbox * Θ / l⌋₊ : ℝ) := by exact_mod_cast Nat.le_floor (by simpa using h3)
        linarith
      have h8 : (0 : ℝ) < (⌊cbox * Θ / l⌋₊ : ℝ) := lt_of_lt_of_le (by positivity) h5
      refine ⟨by exact_mod_cast h8, ?_⟩
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h5 (by positivity))
      have e : κ ^ 2 * M * (cbox * Θ / l / 2) = Θ * (κ ^ 2 * cbox * M) / (2 * l) := by
        field_simp
      rw [e, le_div_iff₀ (by positivity)]
      have e2 : (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (r * 20060) * (M : ℝ) ^ (1 / 2 - r * 20060) := by
        rw [← Real.rpow_add hM0, ← Real.rpow_add hM0]
        conv_lhs => rw [← Real.rpow_one (M : ℝ)]
        congr 1
        ring
      have h9 := mul_le_mul hlog hbig (by norm_num) (Real.rpow_nonneg hM0.le _)
      rw [← hl1] at h9
      have h10 := mul_le_mul_of_nonneg_left h9 (show 0 ≤ Θ * (M : ℝ) ^ (r * 20060) by positivity)
      have e3 : Θ * (κ ^ 2 * cbox * M) = Θ * (M : ℝ) ^ (r * 20060) *
          ((M : ℝ) ^ (1 / 2 : ℝ) * (κ ^ 2 * cbox * (M : ℝ) ^ (1 / 2 - r * 20060))) := by
        conv_lhs => rw [e2]
        ring
      rw [e3]
      refine le_trans (le_of_eq ?_) h10
      ring
  refine ⟨key.1, ?_⟩
  have h := key.2
  have e : (κ / 4) ^ 2 * M * M8.nObs M Θ cbox = (κ ^ 2 * M * M8.nObs M Θ cbox) / 16 := by ring
  rw [e, le_div_iff₀ (by norm_num)]
  nlinarith only [h]

/-- The volume conditions of (13.10) and `ℓ ≤ M^{10^{25} b₂}` in the second case. -/
lemma volume_bounds {M : ℕ} {b₁ b₂ cbox Θ ℓ : ℝ} (hM : 1 ≤ M) (hset : M8.IsSetup M b₁ b₂ cbox Θ ℓ)
    (hL : 2 ≤ M8.ellIn M Θ) :
    1 ≤ Θ ∧ M8.ellIn M Θ ≤ ℓ ∧ M8.ellIn M Θ ^ (10 : ℕ) ≤ ℓ ∧ ℓ ≤ (M8.sideLength ℓ : ℝ) ∧
      Θ + ℓ ^ 2 + (M8.sideLength ℓ : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤
        M8.ellIn M Θ ^ ((10 : ℝ) ^ (34 : ℕ) * (300 * b₂ + 20)) ∧
      (¬ M8.IsSmallOrbitalCase M Θ → ℓ ≤ (M : ℝ) ^ ((10 : ℝ) ^ (25 : ℕ) * b₂)) := by
  obtain ⟨hb1, hb12, -, hΘ, hℓ1, hℓ2⟩ := hset
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hΘ1 : 1 ≤ Θ := (Real.one_le_rpow hMr (by norm_num)).trans hΘ
  have hΘ0 : 0 < Θ := by linarith
  have hb2 : 2 ≤ b₂ := hb1.trans hb12
  -- `M ≤ Θ²`
  have hMΘ : ∀ e : ℝ, 0 ≤ e → (M : ℝ) ^ e ≤ Θ ^ (e / 0.9) := by
    intro e he
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hM0.le _) hΘ (show 0 ≤ e / 0.9 by positivity)
    rwa [← Real.rpow_mul hM0.le, mul_div_cancel₀ _ (by norm_num : (0.9 : ℝ) ≠ 0)] at h1
  have hΘ2 : Θ ^ (2 : ℝ) ≤ ℓ := (Real.rpow_le_rpow_of_exponent_le hΘ1 hb1).trans hℓ1
  have hM2 : (M : ℝ) ≤ Θ ^ (2 : ℝ) := by
    have h1 := hMΘ 1 zero_le_one
    rw [Real.rpow_one] at h1
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num))
  have hΘℓ : Θ ≤ ℓ := by
    refine le_trans ?_ hΘ2
    conv_lhs => rw [← Real.rpow_one Θ]
    exact Real.rpow_le_rpow_of_exponent_le hΘ1 one_le_two
  have hℓ0 : 1 ≤ ℓ := hΘ1.trans hΘℓ
  have h10 : M8.ellIn M Θ ^ (10 : ℕ) ≤ ℓ := by
    refine le_trans ?_ hΘ2
    rw [← Real.rpow_natCast]
    unfold M8.ellIn
    split_ifs
    · rw [← Real.rpow_mul hΘ0.le]
      exact Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num)
    · rw [← Real.rpow_mul hM0.le]
      exact (hMΘ _ (by positivity)).trans (Real.rpow_le_rpow_of_exponent_le hΘ1 (by norm_num))
  have hLℓ : M8.ellIn M Θ ≤ ℓ := (le_self_pow₀ (by linarith) (by norm_num)).trans h10
  set L := M8.ellIn M Θ with hLd
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  set T := L ^ ((10 : ℝ) ^ (34 : ℕ)) with hT
  have hside : ℓ ^ (100 : ℝ) ≤ (M8.sideLength ℓ : ℝ) := Nat.le_ceil _
  have hℓn : ℓ ≤ (M8.sideLength ℓ : ℝ) := by
    refine le_trans ?_ hside
    conv_lhs => rw [← Real.rpow_one ℓ]
    exact Real.rpow_le_rpow_of_exponent_le hℓ0 (by norm_num)
  have hlarge : ¬ M8.IsSmallOrbitalCase M Θ → Θ ≤ (M : ℝ) ^ ((10 : ℝ) ^ (25 : ℕ)) := by
    intro hs
    have h1 : Θ ^ ((10 : ℝ) ^ (-25 : ℤ)) ≤ M := (not_le.1 hs).le
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hΘ0.le _) h1 (show (0 : ℝ) ≤ (10 : ℝ) ^ (25 : ℕ) by positivity)
    rw [← Real.rpow_mul hΘ0.le] at h2
    have e : (10 : ℝ) ^ (-25 : ℤ) * (10 : ℝ) ^ (25 : ℕ) = 1 := by norm_num
    rwa [e, Real.rpow_one] at h2
  have hΘT : Θ ≤ T := by
    by_cases hs : M8.IsSmallOrbitalCase M Θ
    · have e : L = Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
        rw [hLd, M8.ellIn, ite_eq_left hs]
      have h1 : L ^ ((10 : ℝ) ^ (9 : ℕ)) = Θ := by
        rw [e, ← Real.rpow_mul hΘ0.le]
        have e1 : (10 : ℝ) ^ (-9 : ℤ) * (10 : ℝ) ^ (9 : ℕ) = 1 := by norm_num
        rw [e1, Real.rpow_one]
      rw [← h1, hT]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    · have e : L = (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
        rw [hLd, M8.ellIn, ite_eq_right hs]
      have h1 : L ^ ((10 : ℝ) ^ (34 : ℕ)) = (M : ℝ) ^ ((10 : ℝ) ^ (25 : ℕ)) := by
        rw [e, ← Real.rpow_mul hM0.le]
        congr 1
        norm_num
      rw [hT, h1]
      exact hlarge hs
  have hT2 : 2 ≤ T := by
    refine hL.trans ?_
    conv_lhs => rw [← Real.rpow_one L]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (one_le_pow₀ (by norm_num))
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hℓT : ℓ ≤ T ^ b₂ := hℓ2.trans (Real.rpow_le_rpow hΘ0.le hΘT (by linarith))
  refine ⟨hΘ1, hLℓ, h10, hℓn, ?_, fun hs => ?_⟩
  · have e : L ^ ((10 : ℝ) ^ (34 : ℕ) * (300 * b₂ + 20)) = T ^ (300 * b₂ + 20) := by
      rw [hT, ← Real.rpow_mul hL0.le]
    rw [e]
    set U := T ^ (300 * b₂ + 4) with hU
    have hmono : ∀ a : ℝ, a ≤ 300 * b₂ + 4 → T ^ a ≤ U := fun a ha => Real.rpow_le_rpow_of_exponent_le hT1 ha
    have h1 : Θ ≤ U := by
      refine hΘT.trans ?_
      conv_lhs => rw [← Real.rpow_one T]
      exact hmono 1 (by linarith)
    have h2 : ℓ ^ 2 ≤ U := by
      refine (pow_le_pow_left₀ (by linarith) hℓT 2).trans ?_
      rw [← Real.rpow_mul_natCast hT0.le]
      exact hmono _ (by push_cast; linarith)
    have h3 : (M8.sideLength ℓ : ℝ) ^ 3 ≤ 8 * U := by
      have h4 : (M8.sideLength ℓ : ℝ) ≤ 2 * ℓ ^ (100 : ℝ) := by
        have h5 : (M8.sideLength ℓ : ℝ) < ℓ ^ (100 : ℝ) + 1 := Nat.ceil_lt_add_one (Real.rpow_nonneg (by linarith) _)
        have h6 : 1 ≤ ℓ ^ (100 : ℝ) := Real.one_le_rpow hℓ0 (by norm_num)
        linarith
      have h7 : ℓ ^ (100 : ℝ) ≤ T ^ (b₂ * 100) := by
        rw [Real.rpow_mul hT0.le]
        exact Real.rpow_le_rpow (by linarith) hℓT (by norm_num)
      have h8 := pow_le_pow_left₀ (Nat.cast_nonneg _) (h4.trans (mul_le_mul_of_nonneg_left h7 zero_le_two)) 3
      refine h8.trans ?_
      rw [mul_pow, ← Real.rpow_mul_natCast hT0.le]
      norm_num only
      exact mul_le_mul_of_nonneg_left (hmono _ (by linarith)) (by norm_num)
    have h9 : (M : ℝ) ^ 2 ≤ U := by
      refine (pow_le_pow_left₀ hM0.le (hM2.trans (Real.rpow_le_rpow hΘ0.le hΘT zero_le_two)) 2).trans ?_
      rw [← Real.rpow_mul_natCast hT0.le]
      exact hmono _ (by push_cast; linarith)
    have h11 : 11 * U ≤ T ^ (300 * b₂ + 20) := by
      have e2 : T ^ (300 * b₂ + 20) = T ^ (16 : ℕ) * U := by
        rw [hU, ← Real.rpow_natCast T 16, ← Real.rpow_add hT0]
        congr 1
        push_cast
        ring
      rw [e2]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hT0.le _)
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two hT2 16)
    linarith
  · rw [mul_comm, Real.rpow_mul hM0.le, ← Real.rpow_mul hM0.le, mul_comm, Real.rpow_mul hM0.le]
    refine hℓ2.trans ?_
    exact Real.rpow_le_rpow hΘ0.le (hlarge hs) (by linarith)

end QD.Box
