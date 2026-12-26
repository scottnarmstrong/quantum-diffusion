module

public import QD.Proofs.PResponse.PairParams

/-!
# Proposition 17.1, Step 1: the net pairs are data of Theorem 3.3 and Proposition 11.1 (proof of Proposition 17.1)

"The bounds needed in Definition 10.2 follow from `J^{800} ≤ n ≤ J^{800B} + 1 ≤ J^{B³}`, `n^{-2} ≤ η ≤ J^{-10}`,
`|Δ| ≤ (3/2)J^{2ν}η ≤ J^{0.005}η`. Indeed, the last condition is the separation test … for both sign choices … Both `E_i` lie in
`I_j` by the bulk margin and are within `J^{-10}` of `E`."

`pair_data`: for a pair of (17.2) (`QD.IsM12Pair`, upper parameter first) with `r ≥ J^{200}`, `n = ⌈r⁴⌉`, `ν ≤ 1` and
`(3/2)J^{2ν} ≤ J^{0.005}`: `n^{-2} ≤ η ≤ J^{-10}`, the upper parameters `z₁`, `z̄₂` have the common height `η`, their real
parts are within `J^{-10}` of `E`, and `|Δ| ≤ J^{0.005}η`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PResponse

/-- **The parameter bounds of a net pair** (proof of Proposition 17.1). -/
theorem pair_data {J r ν E : ℝ} {z₁ z₂ : ℂ} (hJ : 1 ≤ J) (hr : J ^ (200 : ℝ) ≤ r) (hν : ν ≤ 1)
    (hsep : 3 / 2 * J ^ (2 * ν) ≤ J ^ (0.005 : ℝ)) (h : IsM12Pair J r ν E z₁ z₂) :
    ((⌈r ^ 4⌉₊ : ℕ) : ℝ) ^ (-2 : ℝ) ≤ z₁.im ∧ z₁.im ≤ J ^ (-10 : ℝ) ∧ (conj z₂).im = z₁.im ∧
      |z₁.re - E| ≤ J ^ (-10 : ℝ) ∧ |(conj z₂).re - E| ≤ J ^ (-10 : ℝ) ∧
      ‖(z₁ - z₂) / (2 * Complex.I)‖ ≤ J ^ (0.005 : ℝ) * z₁.im := by
  have hJ0 : 0 < J := one_pos.trans_le hJ
  have hJ200 : 1 ≤ J ^ (200 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hr1 : 1 ≤ r := hJ200.trans hr
  have hr0 : 0 < r := one_pos.trans_le hr1
  have hpp := pair_params hr0 hJ0 h one_pos one_pos le_rfl
  obtain ⟨E₁, E₂, η, rfl, rfl, hE, hlow, hup⟩ := h
  have hJν : J ^ ν ≤ J := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ hν
  have hJ1 : J ≤ J ^ (200 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le hJ (show (1 : ℝ) ≤ 200 by norm_num)
  have hr2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
    rw [Real.rpow_neg hr0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hr2le : r ^ (-2 : ℝ) ≤ J ^ (-400 : ℝ) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hr (show (-2 : ℝ) ≤ 0 by norm_num)
    rwa [← Real.rpow_mul hJ0.le, show (200 : ℝ) * -2 = -400 by norm_num] at h1
  have hsmall : J ^ ν * r ^ (-2 : ℝ) ≤ J ^ (-10 : ℝ) := by
    calc J ^ ν * r ^ (-2 : ℝ) ≤ J ^ ν * J ^ (-400 : ℝ) := by gcongr
      _ = J ^ (ν + -400) := (Real.rpow_add hJ0 _ _).symm
      _ ≤ J ^ (-10 : ℝ) := Real.rpow_le_rpow_of_exponent_le hJ (by linarith)
  have him1 : ((E₁ : ℂ) + (η : ℂ) * Complex.I).im = η := by simp
  have hre1 : ((E₁ : ℂ) + (η : ℂ) * Complex.I).re = E₁ := by simp
  have him2 : (conj ((E₂ : ℂ) - (η : ℂ) * Complex.I)).im = η := by simp
  have hre2 : (conj ((E₂ : ℂ) - (η : ℂ) * Complex.I)).re = E₂ := by simp
  rw [him1, hre1, him2, hre2]
  have hr2pos : 0 < r ^ 2 := by positivity
  have hJνpos : 0 < J ^ ν := Real.rpow_pos_of_pos hJ0 _
  have hηup : η ≤ J ^ ν * r ^ (-2 : ℝ) := by
    rw [hr2, ← div_eq_mul_inv, le_div_iff₀ hr2pos]
    linarith
  have hηlow : J ^ (-ν) * (r ^ 2)⁻¹ ≤ η := by
    rw [← div_eq_mul_inv, div_le_iff₀ hr2pos]
    linarith
  have hE₁ : |E₁ - E| ≤ J ^ ν * r ^ (-2 : ℝ) := by
    have := abs_nonneg (E₂ - E)
    linarith
  have hE₂ : |E₂ - E| ≤ J ^ ν * r ^ (-2 : ℝ) := by
    have := abs_nonneg (E₁ - E)
    linarith
  refine ⟨?_, hηup.trans hsmall, rfl, hE₁.trans hsmall, hE₂.trans hsmall, ?_⟩
  · -- `n^{-2} ≤ r^{-8} ≤ J^{-ν} r^{-2}`
    have hn : r ^ 4 ≤ ((⌈r ^ 4⌉₊ : ℕ) : ℝ) := Nat.le_ceil _
    have hn2 : ((⌈r ^ 4⌉₊ : ℕ) : ℝ) ^ (-2 : ℝ) ≤ (r ^ 4) ^ (-2 : ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hn (by norm_num)
    have h8 : (r ^ 4) ^ (-2 : ℝ) = (r ^ 6)⁻¹ * (r ^ 2)⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
        ← mul_inv, ← pow_add]
    have h6 : (r ^ 6)⁻¹ ≤ J ^ (-ν) := by
      rw [Real.rpow_neg hJ0.le]
      refine inv_anti₀ hJνpos ?_
      have : r ≤ r ^ 6 := le_self_pow₀ hr1 (by norm_num)
      linarith
    refine hn2.trans (h8 ▸ ?_)
    exact (mul_le_mul_of_nonneg_right h6 (by positivity)).trans hηlow
  · -- `|Δ| ≤ (3/2)J^ν r^{-2} ≤ (3/2)J^{2ν}η ≤ J^{0.005}η`
    obtain ⟨-, -, hΔ, -⟩ := hpp
    have hη0 : 0 ≤ η := le_trans (by positivity) hηlow
    have hrinv : (r ^ 2)⁻¹ ≤ J ^ ν * η := by
      have := mul_le_mul_of_nonneg_left hηlow hJνpos.le
      rwa [← mul_assoc, ← Real.rpow_add hJ0, add_neg_cancel, Real.rpow_zero, one_mul] at this
    have hΔ' : ‖((E₁ : ℂ) + (η : ℂ) * Complex.I - ((E₂ : ℂ) - (η : ℂ) * Complex.I)) / (2 * Complex.I)‖ ≤
        3 / 2 * J ^ ν * (r ^ 2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hr2pos, mul_comm]
      exact hΔ
    have h2ν : J ^ (2 * ν) = J ^ ν * J ^ ν := by
      rw [two_mul, Real.rpow_add hJ0]
    calc _ ≤ 3 / 2 * J ^ ν * (r ^ 2)⁻¹ := hΔ'
      _ ≤ 3 / 2 * J ^ ν * (J ^ ν * η) := by gcongr
      _ = 3 / 2 * J ^ (2 * ν) * η := by rw [h2ν]; ring
      _ ≤ J ^ (0.005 : ℝ) * η := mul_le_mul_of_nonneg_right hsep hη0

end QD.PResponse
