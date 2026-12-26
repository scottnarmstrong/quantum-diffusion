module

public import QD.Proofs.Propagation.Consts

/-!
# Proposition 11.1, Step 2: the arithmetic of the constants

`Δ ≤ h₀^{-0.2} ≤ 1/10` from `J ≥ J₀`; the thresholds `h₀'`, `Δ'` of `M3MomentconsClaim` (b) at
`δ = epsGrid ε / 2` from `J ≥ M₁(ε)`; on the last fraction (`h₀ ≥ J^{40}/2`) the error `ε₃'/101 + Δ ≤ ε/15` of (7.49); and
the final bound `(101/91)(4J^{-78}𝗆(s_J) + (4/3)δ + e) ≤ ε`.
-/

@[expose] public section

namespace QD.Propagation

/-- `h₀^{-0.2} ≤ 1/10` for `h₀ ≥ J/2`, `J ≥ J₀`. -/
lemma rpow_le_tenth {hy : Hyps} {B : Base} {qStar : ℕ} {Cd : ℝ} {q₀ : ℕ} {further : List (ℕ × ℝ)} {ν₀ J h₀ : ℝ}
    (hJ : jZero hy B qStar Cd q₀ further ν₀ ≤ J) (hh : J / 2 ≤ h₀) : h₀ ^ (-0.2 : ℝ) ≤ 1 / 10 := by
  have h8 := big_of_jZero hy B qStar Cd q₀ further ν₀ hJ
  have h6 : (8 : ℝ) ^ (6 : ℕ) ≤ (8 : ℝ) ^ (100000 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h5 : (10 : ℝ) ^ (5 : ℕ) ≤ h₀ := by
    have a1 : (8 : ℝ) ^ (6 : ℕ) = 262144 := by norm_num
    have a2 : (10 : ℝ) ^ (5 : ℕ) = 100000 := by norm_num
    generalize (8 : ℝ) ^ (100000 : ℕ) = A at h8 h6
    rw [a2]
    linarith only [h8, h6, hh, a1]
  have e1 := Real.rpow_le_rpow_of_nonpos (by positivity) h5 (show (-0.2 : ℝ) ≤ 0 by norm_num)
  have e2 : ((10 : ℝ) ^ (5 : ℕ)) ^ (-0.2 : ℝ) = 1 / 10 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg_one]
  linarith only [e1, e2]

/-- `J^{-0.1} ≤ omEps ε` for `J ≥ M₁(ε)`. -/
lemma rpow_le_omEps (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) {ε J : ℝ} (hε : 0 < ε)
    (hJ : mOneFn hy B qStar Cd ε ≤ J) : J ^ (-0.1 : ℝ) ≤ omEps hy B ε := by
  have h1 := rpow_le_of_mOneFn hy B qStar Cd hε hJ
  have he := omEps_pos hy B hε
  have := cDist_pos hy B
  have := cBig_pos hy B qStar Cd 0
  have h2 : omEps hy B ε / (4 * (cDist hy B + cBig hy B qStar Cd 0 + 1)) ≤ omEps hy B ε :=
    div_le_self he.le (by linarith)
  linarith only [h1, h2]

/-- `h₀' ≤ h₀` for `J ≥ M₁(ε)`, `h₀ ≥ J/2`. -/
lemma mcH0_le_of (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) {ε J h₀ : ℝ} (hJ : mOneFn hy B qStar Cd ε ≤ J)
    (hh : J / 2 ≤ h₀) : mcH0 hy B (epsGrid ε / 2) ≤ h₀ := by
  have := mcH0_le_mOneFn hy B qStar Cd ε
  linarith only [this, hJ, hh]

/-- `h₀^{-0.2} ≤ Δ'` for `J ≥ M₁(ε)`, `h₀ ≥ J/2`. -/
lemma rpow_le_mcDelta (hy : Hyps) (B : Base) (qStar : ℕ) (Cd : ℝ) {ε J h₀ : ℝ} (hJ : mOneFn hy B qStar Cd ε ≤ J)
    (hh : J / 2 ≤ h₀) : h₀ ^ (-0.2 : ℝ) ≤ mcDelta hy B (epsGrid ε / 2) := by
  have hd := mcDelta_pos hy B (epsGrid ε / 2)
  have h1 := mcDelta_le_mOneFn hy B qStar Cd ε
  have h2 : (mcDelta hy B (epsGrid ε / 2))⁻¹ ^ (5 : ℕ) ≤ h₀ := by linarith only [h1, hJ, hh]
  have e1 := Real.rpow_le_rpow_of_nonpos (by positivity) h2 (show (-0.2 : ℝ) ≤ 0 by norm_num)
  have e2 : ((mcDelta hy B (epsGrid ε / 2))⁻¹ ^ (5 : ℕ)) ^ (-0.2 : ℝ) = mcDelta hy B (epsGrid ε / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num [Real.rpow_neg_one, inv_inv]
  linarith only [e1, e2]

/-- `J^{10} ≤ J^{40}/2` for `J ≥ 2`. -/
lemma pow_ten_le {J : ℝ} (hJ2 : 2 ≤ J) : J ^ (10 : ℕ) ≤ J ^ (40 : ℝ) / 2 := by
  have h30 : (2 : ℝ) ≤ J ^ (30 : ℕ) :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hJ2 30)
  have e : J ^ (40 : ℝ) = J ^ (10 : ℕ) * J ^ (30 : ℕ) := by
    rw [show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_add]
  have h10 : 0 ≤ J ^ (10 : ℕ) := by positivity
  rw [e]
  nlinarith

/-- `J^{-2} ≤ ε/18` for `J ≥ 3/ε`, `ε ≤ 1/2`. -/
lemma rpow_neg_two_le {ε J : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hJε : 3 / ε ≤ J) : J ^ (-2 : ℝ) ≤ ε / 18 := by
  have h3 : 0 < 3 / ε := by positivity
  have hJ0 : 0 < J := lt_of_lt_of_le h3 hJε
  have hi : J⁻¹ ≤ ε / 3 := by
    have := inv_anti₀ h3 hJε
    rwa [inv_div] at this
  have e : J ^ (-2 : ℝ) = J⁻¹ ^ (2 : ℕ) := by
    rw [Real.rpow_neg hJ0.le, inv_pow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [e]
  have hi0 : 0 ≤ J⁻¹ := inv_nonneg.2 hJ0.le
  nlinarith

/-- **The error of (7.49) on the last fraction**: `ε₃'/101 + h₀^{-0.2} ≤ ε/15` for `h₀ ≥ J^{40}/2`. -/
lemma om_err_le (hy : Hyps) (B : Base) {ε ε₂ J h₀ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) (hJ2 : 2 ≤ J)
    (hJε : 3 / ε ≤ J) (hJom : J ^ (-0.1 : ℝ) ≤ omEps hy B ε) (hε₂0 : 0 ≤ ε₂) (hε₂ : ε₂ ≤ omEps hy B ε)
    (hh : J ^ (40 : ℝ) / 2 ≤ h₀) :
    1 / 101 * (momC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹)) + h₀ ^ (-0.2 : ℝ) ≤ ε / 15 := by
  have hJ0 : 0 < J := by linarith only [hJ2]
  have hC := momC200_pos hy B
  have h10 := (pow_ten_le hJ2).trans hh
  have hJ10 : 0 < J ^ (10 : ℕ) := by positivity
  -- `h₀^{-0.2} ≤ J^{-2}`
  have d1 := Real.rpow_le_rpow_of_nonpos hJ10 h10 (show (-0.2 : ℝ) ≤ 0 by norm_num)
  have d2 : (J ^ (10 : ℕ)) ^ (-0.2 : ℝ) = J ^ (-2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hJ0.le]
    norm_num
  have d3 := rpow_neg_two_le hε hε1 hJε
  -- `C h₀⁻¹ ≤ C J^{-0.0005} ≤ ε/20`
  have hJh : J ≤ h₀ := by
    have : J ≤ J ^ (10 : ℕ) := le_self_pow₀ (by linarith only [hJ2]) (by norm_num)
    linarith only [this, h10]
  have i1 : h₀⁻¹ ≤ J⁻¹ := inv_anti₀ hJ0 hJh
  have i2 : J⁻¹ ≤ (J ^ (-0.1 : ℝ)) ^ (1 / 200 : ℝ) := by
    rw [← Real.rpow_mul hJ0.le, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hJ2]) (by norm_num)
  have i3 := momC200_mul_rpow_le hy B hε (Real.rpow_nonneg hJ0.le _) hJom
  have i4 := momC200_mul_rpow_le hy B hε hε₂0 hε₂
  have i5 : momC200 hy B * h₀⁻¹ ≤ momC200 hy B * (J ^ (-0.1 : ℝ)) ^ (1 / 200 : ℝ) :=
    mul_le_mul_of_nonneg_left (i1.trans i2) hC.le
  have e : momC200 hy B * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹) = momC200 hy B * ε₂ ^ (1 / 200 : ℝ) + momC200 hy B * h₀⁻¹ := by
    ring
  rw [e]
  linarith only [d1, d2, d3, i3, i4, i5, hε]

/-- **The final bound of the `o_M(1)` clause.** -/
lemma om_final {m0 ε δ e x : ℝ} (hε : 0 < ε) (hm1 : m0 ≤ 1 / 4) (hx0 : 0 ≤ x) (hx : x ≤ ε / 18)
    (hδ : δ ≤ ε / 2) (he : e ≤ ε / 15) : 101 / 91 * (4 * x * m0 + 4 / 3 * δ + e) ≤ ε := by
  have h1 : 4 * x * m0 ≤ x := by nlinarith
  linarith only [h1, hx, hδ, he, hε]

end QD.Propagation
