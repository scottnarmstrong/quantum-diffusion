module

public import QD.Defs.M8.Setup
public import QD.Defs.M9.Parameters
public import QD.Lib.M9CellsShared
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The numerical facts of the count

proof of Lemma 14.5: with `k = ⌊Θ^{1/4}⌋` and `M ≤ Θ^{0.001}`, the cell side `k` is at least `M`; the auxiliary
cube of side `n' = ⌈k^{100}⌉` fits in `Λ`; `|Ω⁺| ≤ k^{3.1}`; the Gaussian norm bound and the failure probabilities of the three
ranges are at most `k^{-41}`, and three of them are at most `Θ^{-10}`.
-/

@[expose] public section

open Filter

namespace QD.M9Cells

/-- The cell side is at least `M`. -/
lemma le_cellSide {M : ℕ} {Θ : ℝ} (hΘ0 : 0 < Θ) (hM : 2 ≤ M) (hΘ : (M : ℝ) ≤ Θ ^ (0.001 : ℝ)) : M ≤ M8.cellSide Θ ∧
    (2 : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := by
  have hM2 : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have h1 : (M : ℝ) ^ (250 : ℝ) ≤ Θ ^ (1 / 4 : ℝ) := by
    have := Real.rpow_le_rpow (by linarith) hΘ (show (0 : ℝ) ≤ 250 by norm_num)
    rwa [← Real.rpow_mul hΘ0.le, show (0.001 : ℝ) * 250 = 1 / 4 by norm_num] at this
  have h2 : (M : ℝ) + 1 ≤ (M : ℝ) ^ (250 : ℝ) := by
    have h3 : (M : ℝ) ^ (2 : ℝ) ≤ (M : ℝ) ^ (250 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h3
    nlinarith
  refine ⟨?_, by linarith⟩
  unfold M8.cellSide
  refine Nat.le_floor ?_
  linarith

/-- `Θ^{-10} ≥ 16^{-10} k^{-40}`. -/
lemma theta_bound {Θ : ℝ} (hΘ0 : 0 < Θ) (h : (2 : ℝ) ≤ Θ ^ (1 / 4 : ℝ)) :
    (M8.cellSide Θ : ℝ) ^ (-40 : ℝ) / 16 ^ 10 ≤ Θ ^ (-10 : ℝ) := by
  set x := Θ ^ (1 / 4 : ℝ) with hx
  have hk : x / 2 ≤ M8.cellSide Θ := by
    have := Nat.lt_floor_add_one x
    unfold M8.cellSide
    linarith
  have hk0 : 0 < (M8.cellSide Θ : ℝ) := by linarith
  have hΘx : Θ = x ^ (4 : ℝ) := by
    rw [hx, ← Real.rpow_mul hΘ0.le]
    norm_num
  have h1 : Θ ≤ 16 * (M8.cellSide Θ : ℝ) ^ (4 : ℝ) := by
    refine hΘx.le.trans ?_
    have := Real.rpow_le_rpow (by linarith) (show x ≤ 2 * M8.cellSide Θ by linarith) (show (0 : ℝ) ≤ 4 by norm_num)
    rw [Real.mul_rpow (by norm_num) hk0.le] at this
    norm_num at this ⊢
    linarith
  have h2 : Θ ^ (-10 : ℝ) ≥ (16 * (M8.cellSide Θ : ℝ) ^ (4 : ℝ)) ^ (-10 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hΘ0 h1 (by norm_num)
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hk0.le] at h2
  have e : (16 : ℝ) ^ (-10 : ℝ) = 1 / 16 ^ 10 := by
    rw [Real.rpow_neg (by norm_num), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    ring
  rw [e] at h2
  norm_num at h2 ⊢
  linarith

/-- The facts eventually in `k`. -/
lemma eventually_k {C c : ℝ} (hC : 0 < C) (hc : 0 < c) : ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
    ((2 * ((2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 1) ^ 3 ≤ (k : ℝ) ^ (3.1 : ℝ)) ∧
    2 * (2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 2) + 1 ≤ ⌈(k : ℝ) ^ (100 : ℝ)⌉₊ ∧
    (∀ M : ℕ, 1 ≤ M → M ≤ k → C * ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) ^ 3 *
      Real.exp (C * M - c * M * ((k : ℝ) / 27) ^ 2) ≤ (k : ℝ) ^ (-41 : ℝ)) ∧
    3 * (k : ℝ) ^ (-41 : ℝ) ≤ (k : ℝ) ^ (-40 : ℝ) / 16 ^ 10 ∧ 3 * (k : ℝ) ^ (-100 : ℝ) ≤ (k : ℝ) ^ (-41 : ℝ) := by
  have hlim := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 341).eventually
    (eventually_le_nhds (show (0 : ℝ) < 1 / (8 * C) by positivity))
  obtain ⟨K₃, hK₃⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually hlim)
  refine ⟨max (max (1331 ^ 25) 13) (max K₃ (max ⌈729 * (C + 1) / c⌉₊ (3 * 16 ^ 10))), fun k hk => ?_⟩
  simp only [max_le_iff] at hk
  obtain ⟨⟨hk1331, hk13⟩, hk3, hkc, hk16⟩ := hk
  have hkR : (13 : ℝ) ≤ k := by exact_mod_cast hk13
  have hk0 : (0 : ℝ) < k := by linarith
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hpow : ∀ a b : ℝ, a ≤ b → (k : ℝ) ^ a ≤ (k : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hk1 h
  have hkk : (k : ℝ) ≤ (k : ℝ) ^ (1.02 : ℝ) := by
    simpa only [Real.rpow_one] using hpow 1 1.02 (by norm_num)
  have h1k : (1 : ℝ) ≤ (k : ℝ) ^ (1.02 : ℝ) := hk1.trans hkk
  have ht := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) ^ (1.02 : ℝ) by positivity)
  have hsplit : ∀ a b : ℝ, (k : ℝ) ^ (a + b) = (k : ℝ) ^ a * (k : ℝ) ^ b := fun a b => Real.rpow_add hk0 a b
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hA : (2 * ((2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 1) ≤ 11 * (k : ℝ) ^ (1.02 : ℝ) := by
      push_cast
      linarith
    have h0 : (0 : ℝ) ≤ 2 * ((2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 1 : ℕ) : ℝ) + 1 := by positivity
    refine (pow_le_pow_left₀ h0 hA 3).trans ?_
    have h4 : (1331 : ℝ) ≤ (k : ℝ) ^ (0.04 : ℝ) := by
      have h5 : ((1331 ^ 25 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk1331
      have h6 := Real.rpow_le_rpow (by positivity) h5 (show (0 : ℝ) ≤ 0.04 by norm_num)
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)] at h6
      norm_num at h6
      rwa [show (1 / 25 : ℝ) = 0.04 by norm_num] at h6
    have e : (11 * (k : ℝ) ^ (1.02 : ℝ)) ^ 3 = 1331 * (k : ℝ) ^ (3.06 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (1.02 : ℝ)), ← Real.rpow_mul hk0.le]
      norm_num
    rw [e, show (3.1 : ℝ) = 3.06 + 0.04 by norm_num, hsplit, mul_comm ((k : ℝ) ^ (3.06 : ℝ))]
    exact mul_le_mul_of_nonneg_right h4 (by positivity)
  · have h2 : 13 * (k : ℝ) ^ (1.02 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) := by
      rw [show (100 : ℝ) = 98.98 + 1.02 by norm_num, hsplit]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      exact hkR.trans (by simpa only [Real.rpow_one] using hpow 1 98.98 (by norm_num))
    have h3 : ((2 * (2 * k + ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊ + 2) + 1 : ℕ) : ℝ) ≤ (⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℝ) := by
      push_cast
      have := Nat.le_ceil ((k : ℝ) ^ (100 : ℝ))
      linarith
    exact_mod_cast h3
  · intro M hM1 hMk
    have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    have hMk' : (M : ℝ) ≤ k := by exact_mod_cast hMk
    have hkc' : 729 * (C + 1) / c ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hkc)
    have hbr : C - c * ((k : ℝ) / 27) ^ 2 ≤ -k := by
      have : 729 * (C + 1) ≤ c * k := by
        rw [div_le_iff₀ hc] at hkc'
        linarith
      have : (C + 1) * k ≤ c * k ^ 2 / 729 := by nlinarith
      nlinarith
    have hE : C * M - c * M * ((k : ℝ) / 27) ^ 2 ≤ -k := by
      have : C * M - c * M * ((k : ℝ) / 27) ^ 2 = M * (C - c * ((k : ℝ) / 27) ^ 2) := by ring
      rw [this]
      nlinarith
    have hn : ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) ≤ 2 * (k : ℝ) ^ (100 : ℝ) := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) by positivity)
      have : (1 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      linarith
    have hn3 : ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) ^ 3 ≤ 8 * ((k : ℝ) ^ (341 : ℝ) * (k : ℝ) ^ (-41 : ℝ)) := by
      rw [← hsplit]
      refine (pow_le_pow_left₀ (by positivity) hn 3).trans (le_of_eq ?_)
      rw [mul_pow, ← Real.rpow_natCast ((k : ℝ) ^ (100 : ℝ)), ← Real.rpow_mul hk0.le]
      norm_num
    have hlimk := hK₃ k hk3
    rw [show ((k : ℝ) ^ (341 : ℕ)) = (k : ℝ) ^ (341 : ℝ) by
      rw [← Real.rpow_natCast]; norm_num] at hlimk
    have hexp : Real.exp (C * M - c * M * ((k : ℝ) / 27) ^ 2) ≤ Real.exp (-k) := Real.exp_le_exp.2 hE
    have hkk41 : 0 ≤ (k : ℝ) ^ (-41 : ℝ) := by positivity
    calc C * ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) ^ 3 * Real.exp (C * M - c * M * ((k : ℝ) / 27) ^ 2)
        ≤ C * (8 * ((k : ℝ) ^ (341 : ℝ) * (k : ℝ) ^ (-41 : ℝ))) * Real.exp (-k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hn3 hC.le) hexp (by positivity) (by positivity)
      _ = (8 * C) * ((k : ℝ) ^ (341 : ℝ) * Real.exp (-k)) * (k : ℝ) ^ (-41 : ℝ) := by ring
      _ ≤ (8 * C) * (1 / (8 * C)) * (k : ℝ) ^ (-41 : ℝ) := by gcongr
      _ = _ := by field_simp
  · have hk' : (3 * 16 ^ 10 : ℝ) ≤ k := by exact_mod_cast hk16
    rw [show (-40 : ℝ) = -41 + 1 by norm_num, hsplit, Real.rpow_one]
    have h0 : 0 ≤ (k : ℝ) ^ (-41 : ℝ) := by positivity
    rw [le_div_iff₀ (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left hk' h0]
  · rw [show (-41 : ℝ) = -100 + 59 by norm_num, hsplit, mul_comm (3 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hk0.le _)
    exact (show (3 : ℝ) ≤ 13 by norm_num).trans (hkR.trans (by simpa only [Real.rpow_one] using hpow 1 59 (by norm_num)))

/-- The facts eventually in `M`. -/
lemma eventually_M (e b₃ : ℝ) (he : 0 < e) (hb₃ : 0 < b₃) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ k : ℕ, 1 ≤ k →
    ((k : ℝ) ≤ (M : ℝ) ^ e ∨ (k : ℝ) < Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ b₃) →
    Real.log (((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) ∧
    ((k : ℝ) < Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ b₃ → Real.exp (-(M : ℝ) ^ (2 : ℝ)) ≤ (k : ℝ) ^ (-41 : ℝ) / 2) := by
  set A : ℝ := e / 0.9 + b₃ with hA
  have hA0 : 0 < A := by positivity
  set D : ℝ := 3 + 100 * A + 41 * b₃ with hD
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.1 (QD.Lib.M9CellsShared.eventually_mul_rpow_le D (p := 0.05) (by norm_num)
    one_pos)
  refine ⟨max M₁ 1, fun M hM k hk hcase => ?_⟩
  rw [max_le_iff] at hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM.2
  have hM0 : (0 : ℝ) < M := by linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hM09 : 0 ≤ (M : ℝ) ^ (0.9 : ℝ) := by positivity
  have hDM : D * (M : ℝ) ^ (0.9 : ℝ) ≤ (M : ℝ) ^ (0.95 : ℝ) := by
    have h := mul_le_mul_of_nonneg_right (hM₁ M hM.1) (show 0 ≤ (M : ℝ) ^ (0.95 : ℝ) by positivity)
    rw [mul_assoc, ← Real.rpow_add hM0, one_mul] at h
    convert h using 3
    norm_num
  have hlogk2 : (k : ℝ) < Real.exp ((M : ℝ) ^ (0.9 : ℝ)) ^ b₃ → Real.log k ≤ b₃ * (M : ℝ) ^ (0.9 : ℝ) := by
    intro h
    have := Real.log_lt_log hk0 h
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at this
    linarith
  have hlogk : Real.log k ≤ A * (M : ℝ) ^ (0.9 : ℝ) := by
    rcases hcase with h | h
    · have h1 := Real.log_le_log hk0 h
      rw [Real.log_rpow hM0] at h1
      have h2 := Real.log_le_rpow_div hM0.le (show (0 : ℝ) < 0.9 by norm_num)
      have h3 : e * Real.log M ≤ e / 0.9 * (M : ℝ) ^ (0.9 : ℝ) := by
        rw [div_mul_eq_mul_div, mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h2 he.le
      nlinarith [mul_nonneg hb₃.le hM09]
    · nlinarith [hlogk2 h, mul_nonneg (show 0 ≤ e / 0.9 by positivity) hM09]
  have hlog0 : 0 ≤ Real.log k := Real.log_nonneg hk1
  have hM95 : (M : ℝ) ^ (0.95 : ℝ) ≤ (M : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
  refine ⟨?_, fun h => ?_⟩
  · have hn : ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) + 1 ≤ 3 * (k : ℝ) ^ (100 : ℝ) := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) by positivity)
      have : (1 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
      linarith
    refine (Real.log_le_log (by positivity) hn).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hk0]
    have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h5 : (2 + 100 * A) * (M : ℝ) ^ (0.9 : ℝ) ≤ D * (M : ℝ) ^ (0.9 : ℝ) :=
      mul_le_mul_of_nonneg_right (by rw [hD]; nlinarith) hM09
    have : 1 ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    nlinarith
  · have h2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h4 := hlogk2 h
    have h5 : (1 + 41 * b₃) * (M : ℝ) ^ (0.9 : ℝ) ≤ D * (M : ℝ) ^ (0.9 : ℝ) :=
      mul_le_mul_of_nonneg_right (by rw [hD]; nlinarith) hM09
    have h6 : 1 ≤ (M : ℝ) ^ (0.9 : ℝ) := Real.one_le_rpow hM1 (by norm_num)
    have key : -(M : ℝ) ^ (2 : ℝ) + Real.log 2 ≤ Real.log k * (-41) := by nlinarith
    calc Real.exp (-(M : ℝ) ^ (2 : ℝ)) = Real.exp (-(M : ℝ) ^ (2 : ℝ) + Real.log 2) / 2 := by
          rw [Real.exp_add, Real.exp_log (by norm_num)]
          ring
      _ ≤ Real.exp (Real.log k * (-41)) / 2 := by gcongr
      _ = _ := by rw [Real.rpow_def_of_pos hk0]

/-- `J_j ≥ M` for `M ≥ 4`. -/
lemma le_lengthJ {M : ℕ} (hM2 : 4 ≤ M) {B : ℝ} (hB : 1 ≤ B) (j : ℕ) : (M : ℝ) ≤ lengthJ M B j := by
  have hMR : (4 : ℝ) ≤ M := by exact_mod_cast hM2
  refine le_trans ?_ (QD.Lib.BulkInterval.lengthJ_zero_le hB j)
  have hM0 : (0 : ℝ) ≤ M := by linarith
  have h1 := Real.quadratic_le_exp_of_nonneg (Real.rpow_nonneg hM0 Numbers.lengthExp)
  have h2 : ((M : ℝ) ^ Numbers.lengthExp) ^ 2 = (M : ℝ) * (M : ℝ) ^ (0.8 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hM0, Numbers.lengthExp]
    conv_rhs => arg 1; rw [← Real.rpow_one (M : ℝ)]
    rw [← Real.rpow_add (by linarith)]
    norm_num
  have h3 : (2 : ℝ) ≤ (M : ℝ) ^ (0.8 : ℝ) := by
    have h4 : (4 : ℝ) ^ (0.8 : ℝ) ≤ (M : ℝ) ^ (0.8 : ℝ) := Real.rpow_le_rpow (by norm_num) hMR (by norm_num)
    have h5 : (2 : ℝ) ≤ (4 : ℝ) ^ (0.8 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    linarith
  have h6 : 0 ≤ (M : ℝ) ^ Numbers.lengthExp := Real.rpow_nonneg hM0 _
  nlinarith

/-- The side `⌈k^{100}⌉` of the auxiliary cube is at most `n`. -/
lemma aux_side_le {k n : ℕ} {Ccnt J Θ : ℝ} (hΘ : Θ = countTheta Ccnt J) (hΘ0 : 0 < Θ) (hJ2 : 2 ≤ J) (hJC : Ccnt ≤ J)
    (hkΘ : (k : ℝ) ≤ Θ ^ (1 / 4 : ℝ)) (hk0 : (0 : ℝ) < k) (hJn : J ^ (80 : ℝ) ≤ n) : ⌈(k : ℝ) ^ (100 : ℝ)⌉₊ ≤ n := by
  have h1 : (k : ℝ) ^ (100 : ℝ) ≤ Θ ^ (25 : ℝ) := by
    have := Real.rpow_le_rpow hk0.le hkΘ (show (0 : ℝ) ≤ 100 by norm_num)
    rwa [← Real.rpow_mul hΘ0.le, show (1 / 4 : ℝ) * 100 = 25 by norm_num] at this
  have h2 : Θ ≤ J ^ (2 : ℝ) := by
    rw [hΘ, countTheta, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    exact mul_le_mul hJC ((Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith))
      (Real.log_nonneg (by linarith)) (by linarith)
  have h3 : Θ ^ (25 : ℝ) ≤ J ^ (50 : ℝ) := by
    have := Real.rpow_le_rpow hΘ0.le h2 (show (0 : ℝ) ≤ 25 by norm_num)
    rwa [← Real.rpow_mul (by linarith), show (2 : ℝ) * 25 = 50 by norm_num] at this
  have h4 : J ^ (50 : ℝ) + 1 ≤ J ^ (80 : ℝ) := by
    rw [show (80 : ℝ) = 50 + 30 by norm_num, Real.rpow_add (by linarith)]
    have h5 : (2 : ℝ) ≤ J ^ (30 : ℝ) := hJ2.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ J)
        (show (1 : ℝ) ≤ 30 by norm_num))
    have h6 : (1 : ℝ) ≤ J ^ (50 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  have h7 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) by positivity)
  have h8 : ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) ≤ n := by linarith
  exact_mod_cast h8

/-- The failure probabilities of the three ranges are at most `2k^{-41}`. -/
lemma prob_ranges {k n' M : ℕ} (hk : 1 ≤ k) (hn' : (k : ℝ) ^ (100 : ℝ) ≤ n')
    (h3 : 3 * (k : ℝ) ^ (-100 : ℝ) ≤ (k : ℝ) ^ (-41 : ℝ)) :
    ((n' : ℝ) + M) ^ (-(1 : ℝ)) ≤ 2 * (k : ℝ) ^ (-41 : ℝ) ∧
    (∀ x : ℝ, x ≤ (k : ℝ) ^ (-41 : ℝ) / 2 → ((n' : ℝ) + M) ^ (-(1 : ℝ)) + x ≤ 2 * (k : ℝ) ^ (-41 : ℝ)) ∧
    ∀ D₀ : ℝ, 1 ≤ D₀ → 3 * (n' : ℝ) ^ (-D₀) ≤ 2 * (k : ℝ) ^ (-41 : ℝ) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hk100 : (1 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
  have hn1 : (1 : ℝ) ≤ n' := hk100.trans hn'
  have hinv : (n' : ℝ) ^ (-(1 : ℝ)) ≤ (k : ℝ) ^ (-100 : ℝ) := by
    rw [show (-100 : ℝ) = 100 * (-1) by norm_num, Real.rpow_mul hk0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hn' (by norm_num)
  have h100 : 0 ≤ (k : ℝ) ^ (-100 : ℝ) := by positivity
  have h41 : 0 ≤ (k : ℝ) ^ (-41 : ℝ) := by positivity
  have hM : ((n' : ℝ) + M) ^ (-(1 : ℝ)) ≤ (n' : ℝ) ^ (-(1 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by linarith) (by simp) (by norm_num)
  refine ⟨by linarith, fun x hx => by linarith, fun D₀ hD₀ => ?_⟩
  have : (n' : ℝ) ^ (-D₀) ≤ (n' : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  linarith

/-- The level of `M9PrecedingClaim` below `k^{1/b₃}`. -/
lemma level_facts {Ji : ℝ} {k : ℕ} {b₃ : ℝ} (hb₃ : 90 ≤ b₃) (hJ1 : 1 ≤ Ji) (hk : 2 ≤ k)
    (hJk : Ji ≤ (k : ℝ) ^ (1 / b₃)) :
    Ji ^ (40 : ℝ) ≤ k ∧ Ji ^ (25 : ℝ) ≤ k ∧ (k : ℝ) ^ (-2 : ℝ) ≤ Ji ^ (-10 : ℝ) ∧ ellOf Ji ≤ k ∧ 0 < ellOf Ji := by
  have hk1 : (1 : ℝ) ≤ k := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hb0 : 0 < b₃ := by linarith
  have h40 : Ji ^ (40 : ℝ) ≤ k := by
    have h1 := Real.rpow_le_rpow (by linarith) hJk (show (0 : ℝ) ≤ 40 by norm_num)
    rw [← Real.rpow_mul hk0.le] at h1
    refine h1.trans ?_
    conv_rhs => rw [← Real.rpow_one (k : ℝ)]
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    rw [one_div_mul_eq_div, div_le_one hb0]
    linarith
  have hJpow : ∀ a b : ℝ, a ≤ b → Ji ^ a ≤ Ji ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hJ1 h
  have hJk1 : Ji ≤ k := by
    simpa only [Real.rpow_one] using (hJpow 1 40 (by norm_num)).trans h40
  refine ⟨h40, (hJpow 25 40 (by norm_num)).trans h40, ?_, ?_, ?_⟩
  · rw [Real.rpow_neg hk0.le, Real.rpow_neg (by linarith)]
    refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ?_
    refine ((hJpow 10 40 (by norm_num)).trans h40).trans ?_
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hk1 (show (1 : ℝ) ≤ 2 by norm_num)
  · unfold ellOf
    refine Nat.ceil_le.2 (le_trans ?_ hJk1)
    simpa only [Real.rpow_one] using hJpow Numbers.cellExp 1 (by unfold Numbers.cellExp; norm_num)
  · unfold ellOf
    exact Nat.ceil_pos.2 (Real.rpow_pos_of_pos (by linarith) _)

/-- The side `n' = ⌈k^{100}⌉` lies in `[k, k^{B²/b₃}]`. -/
lemma side_window {k : ℕ} {B b₃ : ℝ} (hk : 2 ≤ k) (hb₃ : 90 ≤ b₃) (hB : 300 * 10 ^ 9 * b₃ ≤ B) :
    (k : ℝ) ≤ (⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) ∧ ((⌈(k : ℝ) ^ (100 : ℝ)⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) ^ (B ^ 2 / b₃) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  have hpow : ∀ a b : ℝ, a ≤ b → (k : ℝ) ^ a ≤ (k : ℝ) ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le hk1 h
  have hc := Nat.le_ceil ((k : ℝ) ^ (100 : ℝ))
  have hc' := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) by positivity)
  refine ⟨le_trans (by simpa only [Real.rpow_one] using hpow 1 100 (by norm_num)) hc, ?_⟩
  have h1 : (k : ℝ) ^ (100 : ℝ) + 1 ≤ (k : ℝ) ^ (101 : ℝ) := by
    rw [show (101 : ℝ) = 100 + 1 by norm_num, Real.rpow_add hk0, Real.rpow_one]
    have : (1 : ℝ) ≤ (k : ℝ) ^ (100 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    nlinarith
  have hb0 : 0 < b₃ := by linarith
  have h2 : (101 : ℝ) ≤ B ^ 2 / b₃ := by
    rw [le_div_iff₀ hb0]
    have hB0 : 300 * 10 ^ 9 * 90 ≤ B := by nlinarith
    nlinarith
  linarith [hpow _ _ h2]

end QD.M9Cells
