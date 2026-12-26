module

public import QD.Statements.M9.M9PrecedingClaim
import QD.Lib.BulkInterval

/-!
# Proof of `M9PrecedingClaim` (§14.3)

The lengths `J_j = exp(M^{0.9} B^j)` increase without bound, so there is a largest level `J_- ≤ ℓ^{1/b₃}`; `ℓ^{1/b₃} < J_-^B`
gives the lower bound, and the two bounds on `n'` follow from `90 ≤ b₃`. If the level of `J_-` were at least `k`, then
`J_k^{90} ≤ ℓ ≤ C_cnt log J_k`, which fails once `log J_k ≥ M^{0.9} > 2C_cnt`.
-/

public section

open Filter

namespace QD.M9PrecedingClaim

private lemma lengthJ_pos (M : ℕ) (B : ℝ) (j : ℕ) : 0 < lengthJ M B j := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp]
  exact Real.exp_pos _

private lemma one_le_lengthJ (M : ℕ) {B : ℝ} (hB : 1 ≤ B) (j : ℕ) : 1 ≤ lengthJ M B j :=
  (Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg M) _)).trans (QD.Lib.BulkInterval.lengthJ_zero_le hB j)

private lemma lengthJ_le_lengthJ (M : ℕ) {B : ℝ} (hB : 1 ≤ B) {i j : ℕ} (hij : i ≤ j) : lengthJ M B i ≤ lengthJ M B j := by
  rw [QD.Lib.BulkInterval.lengthJ_eq_exp, QD.Lib.BulkInterval.lengthJ_eq_exp, Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hij) (Real.rpow_nonneg (Nat.cast_nonneg M) _)

/-- There is exactly one largest level at most `x ≥ J₀`. -/
private lemma existsUnique_level {M : ℕ} {B x : ℝ} (hM : 1 ≤ M) (hB : 1 < B) (hx : lengthJ M B 0 ≤ x) :
    ∃! j : ℕ, IsLargestLevelBelow M B x j := by
  have hm : 0 < (M : ℝ) ^ Numbers.lengthExp := Real.rpow_pos_of_pos (by exact_mod_cast hM) _
  have htop : Tendsto (fun j : ℕ => lengthJ M B j) atTop atTop := by
    simp only [QD.Lib.BulkInterval.lengthJ_eq_exp]
    exact Real.tendsto_exp_atTop.comp ((tendsto_pow_atTop_atTop_of_one_lt hB).const_mul_atTop hm)
  have hex : ∃ n : ℕ, x < lengthJ M B n := (htop.eventually_gt_atTop x).exists
  classical
  have hfind : Nat.find hex ≠ 0 := fun h => by
    have h' := Nat.find_spec hex
    rw [h] at h'
    exact absurd h' (not_lt.2 hx)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hfind
  have hlt : x < lengthJ M B (j + 1) := by
    have h' := Nat.find_spec hex
    rwa [hj] at h'
  have hle : lengthJ M B j ≤ x := not_lt.1 (Nat.find_min hex (by omega))
  refine ⟨j, ⟨hle, hlt⟩, fun k hk => ?_⟩
  obtain ⟨hk1, hk2⟩ := hk
  rcases lt_trichotomy k j with h | h | h
  · exact absurd (hk2.trans_le ((lengthJ_le_lengthJ M hB.le (Nat.succ_le_of_lt h)).trans hle)) (lt_irrefl x)
  · exact h
  · exact absurd (hlt.trans_le ((lengthJ_le_lengthJ M hB.le (Nat.succ_le_of_lt h)).trans hk1)) (lt_irrefl x)

/-- `J₀ ≤ ℓ^{1/b₃}` and `(ℓ^{1/b₃})^{b₃} = ℓ` for `ℓ ≥ J₀^{b₃}`. -/
private lemma root_facts {M : ℕ} {B b₃ ℓ : ℝ} (hb : 0 < b₃) (hℓ : lengthJ M B 0 ^ b₃ ≤ ℓ) :
    0 < ℓ ∧ lengthJ M B 0 ≤ ℓ ^ (1 / b₃) ∧ (ℓ ^ (1 / b₃)) ^ b₃ = ℓ := by
  have h0 := lengthJ_pos M B 0
  have hℓ0 : 0 < ℓ := (Real.rpow_pos_of_pos h0 _).trans_le hℓ
  refine ⟨hℓ0, ?_, ?_⟩
  · have h := Real.rpow_le_rpow (Real.rpow_nonneg h0.le _) hℓ (one_div_nonneg.2 hb.le)
    rwa [← Real.rpow_mul h0.le, mul_one_div_cancel hb.ne', Real.rpow_one] at h
  · rw [← Real.rpow_mul hℓ0.le, one_div_mul_cancel hb.ne', Real.rpow_one]

/-- `J_j^{90} ≤ ℓ` when `J_j ≤ ℓ^{1/b₃}` and `b₃ ≥ 90`. -/
private lemma pow_le_of_le_root {J ℓ b₃ : ℝ} (hJ : 1 ≤ J) (hb : 90 ≤ b₃) (hJℓ : J ≤ ℓ ^ (1 / b₃))
    (hroot : (ℓ ^ (1 / b₃)) ^ b₃ = ℓ) : J ^ (90 : ℝ) ≤ ℓ :=
  calc J ^ (90 : ℝ) ≤ J ^ b₃ := Real.rpow_le_rpow_of_exponent_le hJ hb
    _ ≤ (ℓ ^ (1 / b₃)) ^ b₃ := Real.rpow_le_rpow (by linarith) hJℓ (by linarith)
    _ = ℓ := hroot

/-- The bounds on the preceding level `J_-` (§14.3). -/
private lemma level_bounds {M : ℕ} {B b₃ ℓ : ℝ} {j : ℕ} (hB : 1 < B) (hb : 90 ≤ b₃) (hℓ : lengthJ M B 0 ^ b₃ ≤ ℓ)
    (hj : IsLargestLevelBelow M B (ℓ ^ (1 / b₃)) j) :
    ℓ ^ (1 / (b₃ * B)) < lengthJ M B j ∧ lengthJ M B j ≤ ℓ ^ (1 / b₃) ∧
      ∀ n' : ℝ, ℓ ≤ n' → n' ≤ ℓ ^ (B ^ 2 / b₃) → lengthJ M B j ^ (90 : ℝ) ≤ n' ∧ n' ≤ lengthJ M B j ^ (B ^ 3) := by
  have hb0 : 0 < b₃ := by linarith
  have hB0 : 0 < B := by linarith
  obtain ⟨hℓ0, _, hroot⟩ := root_facts hb0 hℓ
  obtain ⟨hle, hlt⟩ := hj
  have hJ0 := lengthJ_pos M B j
  have hlow : ℓ ^ (1 / (b₃ * B)) < lengthJ M B j := by
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg hℓ0.le _) hlt (one_div_pos.2 hB0)
    rw [lengthJ, ← Real.rpow_mul hℓ0.le, ← Real.rpow_mul hJ0.le, mul_one_div_cancel hB0.ne', Real.rpow_one,
      one_div_mul_one_div] at h
    exact h
  refine ⟨hlow, hle, fun n' hn1 hn2 => ?_⟩
  refine ⟨(pow_le_of_le_root (one_le_lengthJ M hB.le j) hb hle hroot).trans hn1, hn2.trans ?_⟩
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hℓ0.le _) hlow.le (pow_nonneg hB0.le 3)
  rw [← Real.rpow_mul hℓ0.le] at h
  rwa [show 1 / (b₃ * B) * B ^ 3 = B ^ 2 / b₃ by field_simp] at h

/-- `C_cnt log J < J^{90}` once `log J > 2C_cnt`. -/
private lemma count_lt_pow {C t : ℝ} (hC : 0 < C) (ht : 2 * C < t) : C * t < Real.exp t ^ (90 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have h1 : C * t < Real.exp t := by
    have h2 := Real.quadratic_le_exp_of_nonneg ht0.le
    nlinarith [mul_lt_mul_of_pos_right ht ht0]
  refine h1.trans_le ?_
  rw [← Real.exp_mul, Real.exp_le_exp]
  linarith

/-- **`M9PrecedingClaim`** (§14.3). -/
theorem proof : QD.M9PrecedingClaim.Stmt := by
  intro M B b₃ hM hB hb
  have hb0 : 0 < b₃ := by linarith
  refine ⟨fun ℓ hℓ => ⟨existsUnique_level hM hB (root_facts hb0 hℓ).2.1, fun j hj => level_bounds hB hb hℓ hj⟩,
    fun Ccnt hC => ?_⟩
  have hm : Tendsto (fun M : ℕ => (M : ℝ) ^ Numbers.lengthExp) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num [Numbers.lengthExp])).comp tendsto_natCast_atTop_atTop
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 (hm.eventually_gt_atTop (2 * Ccnt))
  refine ⟨M₀, fun M' hM' k _ ℓ hℓ hΘ j hj => ?_⟩
  by_contra hjk
  obtain ⟨_, _, hroot⟩ := root_facts hb0 hℓ
  have hJk : lengthJ M' B k ≤ ℓ ^ (1 / b₃) := (lengthJ_le_lengthJ M' hB.le (not_lt.1 hjk)).trans hj.1
  have h90 := pow_le_of_le_root (one_le_lengthJ M' hB.le k) hb hJk hroot
  set t : ℝ := (M' : ℝ) ^ Numbers.lengthExp * B ^ k with ht
  have hJt : lengthJ M' B k = Real.exp t := QD.Lib.BulkInterval.lengthJ_eq_exp M' B k
  have htlarge : 2 * Ccnt < t :=
    (hM₀ M' hM').trans_le (le_mul_of_one_le_right (Real.rpow_nonneg (Nat.cast_nonneg M') _) (one_le_pow₀ hB.le))
  rw [countTheta, hJt, Real.log_exp] at hΘ
  rw [hJt] at h90
  exact absurd ((h90.trans hΘ).trans_lt (count_lt_pow hC htlarge)) (lt_irrefl _)

end QD.M9PrecedingClaim
