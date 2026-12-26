module

public import QD.Proofs.M9Corrected.Sizes

/-!
# The conditions on the preceding length `J_-` in Lemma 14.16

Every condition of the proof on `J_-` alone holds for all large `J_-`; by `QD.Lib.LengthLarge.eventually_forall_lengthJ` they
then hold at every length `J_j` once `M` is large.
-/

@[expose] public section

open Filter Topology

namespace QD.M9Corrected

lemma ev_rpow_neg_le {y : ℝ} (hy : 0 < y) (c : ℝ) {η : ℝ} (hη : 0 < η) : ∀ᶠ x : ℝ in atTop, c * x ^ (-y) ≤ η := by
  have h := (tendsto_rpow_neg_atTop hy).const_mul c
  rw [mul_zero] at h
  exact h.eventually (ge_mem_nhds hη)

/-- **The conditions on `J_-`.** -/
lemma ev_large {ν₀ B η C Csel u₀ J₁ J₂ J₃ Cbulk δA : ℝ} (hν : 0 < ν₀) (hν' : ν₀ ≤ 1 / 100) (hB : 0 < B) (hη : 0 < η)
    (hCsel : 0 < Csel) (hδA : 0 < δA) :
    ∀ᶠ x : ℝ in atTop, 2 ≤ x ∧ J₁ ≤ x ∧ J₂ ≤ x ∧ J₃ ≤ x ∧ 2 ≤ x ^ (ν₀ / 2) ∧ 2 * x ^ ν₀ ≤ x ^ (1 / 4 : ℝ) ∧
      2 * x ^ (ν₀ / 2) ≤ x ∧ x ^ (-90 : ℝ) ≤ η ∧ 4 * x ^ (-0.1 : ℝ) ≤ η ∧ C * x ^ (-0.1 : ℝ) ≤ η ∧
      2 ≤ x ^ (0.4 : ℝ) ∧ Real.log 3 + 80 * B * Real.log x ≤ x ^ ν₀ ∧
      Real.log 3 + 80 * B * Real.log x ≤ x ^ ((10 : ℝ) ^ (-16 : ℤ)) ∧
      2 * x ^ (0.00002 : ℝ) ≤ x ^ (0.00003 : ℝ) ∧ Real.log 2 ≤ x ^ (0.00002 : ℝ) ∧
      u₀ ≤ Csel * (B * Real.log x) ∧ Csel * (B * Real.log x) ≤ x ∧ x ^ (-2 : ℝ) ≤ 1 / 2 ∧
      Cbulk * (2 * x ^ (-2 : ℝ)) ≤ δA := by
  have h5 : ∀ᶠ x : ℝ in atTop, 2 * x ^ (ν₀ / 2) ≤ x := by
    filter_upwards [ev_mul_rpow_le (show ν₀ / 2 < 1 by linarith) 2] with x hx
    rwa [Real.rpow_one] at hx
  have h6 : ∀ᶠ x : ℝ in atTop, x ^ (-90 : ℝ) ≤ η := by
    filter_upwards [ev_rpow_neg_le (show (0 : ℝ) < 90 by norm_num) 1 hη] with x hx
    rwa [one_mul] at hx
  have h14 : ∀ᶠ x : ℝ in atTop, u₀ ≤ Csel * (B * Real.log x) :=
    ((Real.tendsto_log_atTop.const_mul_atTop hB).const_mul_atTop hCsel).eventually_ge_atTop u₀
  have h15 : ∀ᶠ x : ℝ in atTop, Csel * (B * Real.log x) ≤ x := by
    filter_upwards [ev_log_le one_pos 0 (Csel * B)] with x hx
    rw [Real.rpow_one, zero_add] at hx
    linarith
  have h16 : ∀ᶠ x : ℝ in atTop, x ^ (-2 : ℝ) ≤ 1 / 2 := by
    filter_upwards [ev_rpow_neg_le (show (0 : ℝ) < 2 by norm_num) 1 (show (0 : ℝ) < 1 / 2 by norm_num)] with x hx
    rwa [one_mul] at hx
  have h17 : ∀ᶠ x : ℝ in atTop, Cbulk * (2 * x ^ (-2 : ℝ)) ≤ δA := by
    filter_upwards [ev_rpow_neg_le (show (0 : ℝ) < 2 by norm_num) (Cbulk * 2) hδA] with x hx
    rwa [mul_assoc] at hx
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop J₁, eventually_ge_atTop J₂, eventually_ge_atTop J₃,
    (tendsto_rpow_atTop (by linarith : 0 < ν₀ / 2)).eventually_ge_atTop 2,
    ev_mul_rpow_le (show ν₀ < 1 / 4 by linarith) 2, h5, h6,
    ev_rpow_neg_le (show (0 : ℝ) < 0.1 by norm_num) 4 hη, ev_rpow_neg_le (show (0 : ℝ) < 0.1 by norm_num) C hη,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.4)).eventually_ge_atTop 2, ev_log_le hν (Real.log 3) (80 * B),
    ev_log_le (by positivity : (0 : ℝ) < (10 : ℝ) ^ (-16 : ℤ)) (Real.log 3) (80 * B),
    ev_mul_rpow_le (show (0.00002 : ℝ) < 0.00003 by norm_num) 2,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 0.00002)).eventually_ge_atTop (Real.log 2), h14, h15, h16, h17]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19⟩

end QD.M9Corrected
