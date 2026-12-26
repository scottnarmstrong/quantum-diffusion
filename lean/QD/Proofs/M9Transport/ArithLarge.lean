module

public import QD.Proofs.M9Transport.Arith
public import QD.Lib.RpowEventually

/-!
# Lemma 14.8: the scalar error and the trace loss

"The final scalar error is `O(L(1 + log Θ)(Θ^{-100} + Θ^{-0.1b₀b₄})) = o(1)`." With the per-step errors bounded by `Θ⁻¹`,
`ε_arith`: `L K (Θ⁻¹ + Θ⁻¹) ≤ ε` for `M` large, uniformly in `Θ ≥ C_cnt M^{0.9}`.

"Dividing the total trace decrease by `M n_obs³` gives at most `C L^{50} (M n_obs)^{-1/2} (√(Θ/log Θ) + 1 + log Θ) = o(1)`."
`trace_arith` (crudely, with ranks at most `C_rk (Θ + 1)` per step): the trace loss is at most half the lower trace bound
`c_B M n_obs³` for `M` large, in both cases of (13.1).
-/

@[expose] public section

open Filter

namespace QD.M9Transport

/-- A property of all large reals holds for all large natural numbers. -/
lemma exists_nat_of_eventually {p : ℝ → Prop} (h : ∀ᶠ x : ℝ in atTop, p x) : ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → p M :=
  eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)

lemma eventually_one_le_mul_rpow {C a : ℝ} (hC : 0 < C) (ha : 0 < a) (T : ℝ) : ∀ᶠ x : ℝ in atTop, T ≤ C * x ^ a :=
  ((tendsto_rpow_atTop ha).const_mul_atTop hC).eventually_ge_atTop T

/-- `ℓ_in ≤ Θ^{10^{-9}} + M^{10^{-9}}`. -/
lemma ellIn_le_sum {M : ℕ} {Θ : ℝ} (hΘ : 0 ≤ Θ) :
    M8.ellIn M Θ ≤ Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) + (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ)) := by
  have h1 := Real.rpow_nonneg hΘ ((10 : ℝ) ^ (-9 : ℤ))
  have h2 := Real.rpow_nonneg (Nat.cast_nonneg M) ((10 : ℝ) ^ (-9 : ℤ))
  unfold M8.ellIn
  split_ifs <;> linarith

/-- `1 + 2 log Θ / log B ≤ (1 + 2/(δ log B)) Θ^δ` for `Θ ≥ 1`. -/
lemma steps_le_rpow {B Θ δ : ℝ} (hB : 1 < B) (hΘ : 1 ≤ Θ) (hδ : 0 < δ) :
    1 + 2 * Real.log Θ / Real.log B ≤ (1 + 2 / (δ * Real.log B)) * Θ ^ δ := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  have hl := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ Θ) hδ
  have h1 : 1 ≤ Θ ^ δ := Real.one_le_rpow hΘ hδ.le
  have e : 2 / (δ * Real.log B) * Θ ^ δ = 2 * (Θ ^ δ / δ) / Real.log B := by field_simp
  have h2 : 2 * Real.log Θ / Real.log B ≤ 2 * (Θ ^ δ / δ) / Real.log B :=
    div_le_div_of_nonneg_right (by linarith) hlB.le
  nlinarith

/-- `(C x^{0.9})^{-a} = C^{-a} x^{-0.9a}`. -/
lemma mul_rpow_neg {C x a : ℝ} (hC : 0 < C) (hx : 0 ≤ x) :
    (C * x ^ (0.9 : ℝ)) ^ (-a) = C ^ (-a) * x ^ (-(0.9 * a)) := by
  rw [Real.mul_rpow hC.le (Real.rpow_nonneg hx _), ← Real.rpow_mul hx]
  ring_nf

/-- **The scalar error** `L K (Θ⁻¹ + Θ⁻¹) ≤ ε` for `M` large, `Θ ≥ C_cnt M^{0.9}`. -/
theorem ε_arith {Ccnt B ε : ℝ} (hCcnt : 0 < Ccnt) (hB : 1 < B) (hε : 0 < ε) :
    ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M → ∀ Θ : ℝ, Ccnt * (M : ℝ) ^ (0.9 : ℝ) ≤ Θ → ∀ K : ℕ,
      (K : ℝ) ≤ 1 + 2 * Real.log Θ / Real.log B → M8.ellIn M Θ * (K * (Θ⁻¹ + Θ⁻¹)) ≤ ε := by
  have hlB : 0 < Real.log B := Real.log_pos hB
  set A : ℝ := 1 + 2 / (1 / 4 * Real.log B) with hA
  have hA0 : 0 < A := by positivity
  set Cc : ℝ := Ccnt ^ (-(1 / 2 : ℝ)) + Ccnt ^ (-(3 / 4 : ℝ)) with hCc
  have hCc0 : 0 < Cc := by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_of_eventually ((QD.Lib.RpowEventually.eventually_const_mul_rpow_lt (2 * A * Cc)
    (by norm_num : (-0.45 : ℝ) < 0) hε).and ((eventually_one_le_mul_rpow hCcnt (by norm_num : (0 : ℝ) < 0.9) 1).and
      (eventually_ge_atTop 1)))
  refine ⟨M₀, fun M hM Θ hΘ K hK => ?_⟩
  obtain ⟨hfin, hy1, hM1⟩ := hM₀ M hM
  have hΘ1 : 1 ≤ Θ := hy1.trans hΘ
  have hΘ0 : 0 < Θ := by linarith
  have hy0 : 0 < Ccnt * (M : ℝ) ^ (0.9 : ℝ) := by linarith
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hL := ellIn_le_sum (M := M) hΘ0.le
  have hK' : (K : ℝ) ≤ A * Θ ^ (1 / 4 : ℝ) := hK.trans (steps_le_rpow hB hΘ1 (by norm_num))
  have hLpos : 0 ≤ M8.ellIn M Θ := by
    unfold M8.ellIn; split_ifs <;> positivity
  set e9 : ℝ := (10 : ℝ) ^ (-9 : ℤ) with he9
  have he9v : e9 = 1e-9 := by rw [he9]; norm_num
  -- the two terms
  have t1 : Θ ^ e9 * Θ ^ (1 / 4 : ℝ) * Θ⁻¹ ≤ Ccnt ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-0.45 : ℝ) := by
    have e : Θ ^ e9 * Θ ^ (1 / 4 : ℝ) * Θ⁻¹ = Θ ^ (e9 + 1 / 4 - 1) := by
      rw [Real.rpow_sub hΘ0, Real.rpow_add hΘ0, Real.rpow_one]; ring
    rw [e]
    calc Θ ^ (e9 + 1 / 4 - 1) ≤ Θ ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hΘ1 (by rw [he9v]; norm_num)
      _ ≤ (Ccnt * (M : ℝ) ^ (0.9 : ℝ)) ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_nonpos hy0 hΘ (by norm_num)
      _ = Ccnt ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-0.45 : ℝ) := by rw [mul_rpow_neg hCcnt hM0]; norm_num
  have t2 : (M : ℝ) ^ e9 * Θ ^ (1 / 4 : ℝ) * Θ⁻¹ ≤ Ccnt ^ (-(3 / 4 : ℝ)) * (M : ℝ) ^ (-0.45 : ℝ) := by
    have e : (M : ℝ) ^ e9 * Θ ^ (1 / 4 : ℝ) * Θ⁻¹ = (M : ℝ) ^ e9 * Θ ^ (-(3 / 4 : ℝ)) := by
      rw [mul_assoc, show (-(3 / 4 : ℝ)) = 1 / 4 - 1 by norm_num, Real.rpow_sub hΘ0, Real.rpow_one]; ring
    rw [e]
    have h1 : Θ ^ (-(3 / 4 : ℝ)) ≤ Ccnt ^ (-(3 / 4 : ℝ)) * (M : ℝ) ^ (-(0.9 * (3 / 4)) : ℝ) := by
      rw [← mul_rpow_neg hCcnt hM0]; exact Real.rpow_le_rpow_of_nonpos hy0 hΘ (by norm_num)
    have h2 : (M : ℝ) ^ e9 * (M : ℝ) ^ (-(0.9 * (3 / 4)) : ℝ) ≤ (M : ℝ) ^ (-0.45 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hM1 (by rw [he9v]; norm_num)
    calc (M : ℝ) ^ e9 * Θ ^ (-(3 / 4 : ℝ)) ≤ (M : ℝ) ^ e9 * (Ccnt ^ (-(3 / 4 : ℝ)) * (M : ℝ) ^ (-(0.9 * (3 / 4)) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = Ccnt ^ (-(3 / 4 : ℝ)) * ((M : ℝ) ^ e9 * (M : ℝ) ^ (-(0.9 * (3 / 4)) : ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hinv : 0 ≤ Θ⁻¹ := by positivity
  calc M8.ellIn M Θ * (K * (Θ⁻¹ + Θ⁻¹)) ≤ (Θ ^ e9 + (M : ℝ) ^ e9) * (A * Θ ^ (1 / 4 : ℝ) * (Θ⁻¹ + Θ⁻¹)) := by
        gcongr
    _ = 2 * A * (Θ ^ e9 * Θ ^ (1 / 4 : ℝ) * Θ⁻¹ + (M : ℝ) ^ e9 * Θ ^ (1 / 4 : ℝ) * Θ⁻¹) := by ring
    _ ≤ 2 * A * (Ccnt ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (-0.45 : ℝ) + Ccnt ^ (-(3 / 4 : ℝ)) * (M : ℝ) ^ (-0.45 : ℝ)) := by
        gcongr
    _ = 2 * A * Cc * (M : ℝ) ^ (-0.45 : ℝ) := by ring
    _ ≤ ε := hfin.le

end QD.M9Transport
