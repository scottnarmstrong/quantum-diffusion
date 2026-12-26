module

public import QD.Defs.M8.Stopping
public import QD.Defs.Setting.Inputs
public import QD.Lib.Walk
public import QD.Lib.HeightLength
public import QD.Lib.ProfileBounds
public import QD.Lib.BranchRegularity.Limit
public import QD.Lib.M8TailShared

/-!
# Live data along the comparison path, part 1 (proof of Lemma 13.9)

Step 1 of Lemma 13.9 uses (7.27) and (7.30) along the comparison path, so the hypotheses of
`QD.M3Noise.Stmt` and `QD.M3Residual.Stmt` (`M3.DataBounds`, `M3.FourthPowerHyp`) must hold at the reached times. Here the parts
that come from the stop clauses and the initial estimate alone:

* `fourthPower_of_tests`: the strict fourth-power test of `M8.JumpTestsStrict` (threshold `L^{-0.08}h²`) gives
  `M3.FourthPowerHyp (L^{-0.04}) h`;
* `block_le_sq`: `‖G₀_{xy}‖ ≤ R` (`CrudeBoundsCore` with `profile ≤ 1`) and `‖(G - G₀)_{xy}‖ < b ≤ R² - R` give `‖G_{xy}‖ ≤ R²`;
* `im_siteTrace_bounds`: `R⁻¹ ⪯ Im G₀_{xx} ⪯ R` gives `R⁻¹ ≤ Im g₀ₓ ≤ R`; `norm_siteTrace_le`: `|⟨D⟩ₓ| ≤ ‖Dₓₓ‖`;
* `opNorm_sub_le_of_distSame`: `(τ + η)‖X - K‖ < μ` gives `‖X - K‖ ≤ μh²`;
* `log_le_radius`: `log(n + M) ≤ R` from `n³ + M² ≤ ℓ_in^{C_vol}` and `C_vol log ℓ_in ≤ R` (`QD.Lib.M8Shared.large_length`);
* `half_le_height`: `ℓ_in/2 ≤ h` at `t ≥ s₀` with `η ≤ 2ℓ_in^{-2}` (`QD.Lib.M8Shared.eta_le`).
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The strict fourth-power test with threshold `L^{-0.08}h²` gives `M3.FourthPowerHyp (L^{-0.04}) h`. -/
lemma fourthPower_of_tests {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {L η s : ℝ}
    {qpol qstar qmax : ℕ} (hL : 0 < L) (hh : 0 ≤ heightLength (1 - s) η)
    (h : M8.JumpTestsStrict S g₀ G₀ G L η s qpol qstar qmax) :
    M3.FourthPowerHyp (L ^ (-(4 / 100 : ℝ))) (heightLength (1 - s) η) G := by
  intro G' hG' x₀ ψ hψ
  have h1 := ((h G' hG').1 x₀ ψ hψ).1
  have e : (L ^ (-(4 / 100 : ℝ)) * heightLength (1 - s) η) ^ 2 = QD.M4.wJump L (heightLength (1 - s) η) := by
    rw [QD.M4.wJump, mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hL.le]
    norm_num
  have hb : 0 ≤ L ^ (-(4 / 100 : ℝ)) * heightLength (1 - s) η := mul_nonneg (Real.rpow_nonneg hL.le _) hh
  rw [← Real.sqrt_sq hb, e]
  exact Real.sqrt_le_sqrt h1.le

/-- `‖G₀_{xy}‖ ≤ R` and `‖(G - G₀)_{xy}‖ < b` with `R + b ≤ R²` give `‖G_{xy}‖ ≤ R²`. -/
lemma block_le_sq {G G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {R b : ℝ}
    (h0 : ∀ x y, matOpNorm (block G₀ x y) ≤ R) (hd : ∀ x y, matOpNorm (block (G - G₀) x y) < b)
    (hb : R + b ≤ R ^ 2) (x y : Λ) : matOpNorm (block G x y) ≤ R ^ 2 := by
  have e : block G x y = block G₀ x y + block (G - G₀) x y := by
    ext a c
    simp [block]
  rw [e]
  exact (QD.Lib.M8TailShared.matOpNorm_add_le' _ _).trans (by linarith [h0 x y, hd x y])

/-- The crude bound `‖G₀_{xy}‖ ≤ R p(x, y)` with `p ≤ 1`. -/
lemma block_le_of_crude {Cpr q J R : ℝ} {H₀ G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hC : 0 ≤ Cpr) (hq : 0 ≤ q)
    (hJ : 0 ≤ J) (hR : 0 ≤ R) (h : CrudeBoundsCore Cpr q J R H₀ G₀) (x y : Λ) : matOpNorm (block G₀ x y) ≤ R :=
  (h.2.2 x y).trans (mul_le_of_le_one_right hR (QD.Lib.ProfileBounds.profile_le_one hC hq hJ _ _))

lemma matImPart_diag {n : Type*} (A : Matrix n n ℂ) (a : n) : matImPart A a a = ((A a a).im : ℂ) := by
  rw [matImPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  change (2 * Complex.I)⁻¹ * (A a a - conj (A a a)) = _
  rw [Complex.sub_conj]
  field_simp
  push_cast
  ring

/-- `R⁻¹ ⪯ Im G₀_{xx} ⪯ R` gives `R⁻¹ ≤ Im ⟨G₀⟩ₓ ≤ R`. -/
lemma im_siteTrace_bounds (hM : 0 < M) {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {R : ℝ} (x : Λ)
    (hlo : (matImPart (block G₀ x x) - ((R⁻¹ : ℝ) : ℂ) • 1).PosSemidef)
    (hhi : (((R : ℝ) : ℂ) • 1 - matImPart (block G₀ x x)).PosSemidef) :
    R⁻¹ ≤ (siteTrace G₀ x).im ∧ (siteTrace G₀ x).im ≤ R := by
  have hd : ∀ a, R⁻¹ ≤ (G₀ (x, a) (x, a)).im ∧ (G₀ (x, a) (x, a)).im ≤ R := by
    intro a
    have h1 := hlo.diag_nonneg (i := a)
    have h2 := hhi.diag_nonneg (i := a)
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, matImPart_diag] at h1 h2
    exact ⟨by exact_mod_cast sub_nonneg.1 h1, by exact_mod_cast sub_nonneg.1 h2⟩
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (siteTrace G₀ x).im = (M : ℝ)⁻¹ * ∑ a : Fin M, (G₀ (x, a) (x, a)).im := by
    rw [siteTrace, show ((M : ℂ))⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_sum]
  have hs1 : (M : ℝ) * R⁻¹ ≤ ∑ a : Fin M, (G₀ (x, a) (x, a)).im := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (hd a).1
    simpa using this
  have hs2 : ∑ a : Fin M, (G₀ (x, a) (x, a)).im ≤ M * R := by
    have := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => (hd a).2
    simpa using this
  rw [e]
  constructor
  · rw [le_inv_mul_iff₀ hM']
    linarith
  · rw [inv_mul_le_iff₀ hM']
    linarith

/-- `(τ + η)‖X - K‖ < μ` gives `‖X - K‖ ≤ μh²` with `h = (τ + η)^{-1/2}`. -/
lemma opNorm_sub_le_of_distSame {X K : Matrix Λ Λ ℂ} {τ η μ : ℝ} (hτη : 0 < τ + η) (h : distSame τ η X K < μ) :
    matOpNorm (X - K) ≤ μ * heightLength τ η ^ 2 := by
  rw [QD.Lib.HeightLength.heightLength_sq hτη, ← div_eq_mul_inv, le_div_iff₀ hτη, mul_comm]
  exact h.le

/-- `log(n + M) ≤ R` from `n³ + M² ≤ ℓ_in^{C_vol}` and `C_vol log ℓ_in ≤ R`. -/
lemma log_le_radius {ℓin Cvol R : ℝ} {n M : ℕ} (hℓ : 0 < ℓin) (hM : 1 ≤ M) (hord : (n : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol)
    (hR : Cvol * Real.log ℓin ≤ R) : Real.log ((n : ℝ) + M) ≤ R := by
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 3 := by
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact le_self_pow₀ (by exact_mod_cast h) (by norm_num)
  have hM2 : (M : ℝ) ≤ (M : ℝ) ^ 2 := le_self_pow₀ hMr (by norm_num)
  have hpos : 0 < (n : ℝ) + M := by positivity
  calc Real.log ((n : ℝ) + M) ≤ Real.log (ℓin ^ Cvol) := Real.log_le_log hpos (by linarith)
    _ = Cvol * Real.log ℓin := Real.log_rpow hℓ _
    _ ≤ R := hR

/-- `ℓ_in/2 ≤ h(t)` at `s₀ = 1 - ℓ_in^{-2} ≤ t ≤ 1` with `0 < η ≤ 2ℓ_in^{-2}`. -/
lemma half_le_height {ℓin t η : ℝ} (hℓ : 0 < ℓin) (ht0 : 1 - ℓin ^ (-2 : ℝ) ≤ t) (ht1 : t ≤ 1) (hη : 0 < η)
    (hη2 : η ≤ 2 * ℓin ^ (-2 : ℝ)) : ℓin / 2 ≤ heightLength (1 - t) η := by
  have hpos : 0 < 1 - t + η := by linarith
  have hle : 1 - t + η ≤ (ℓin / 2) ^ (-2 : ℝ) := by
    rw [Real.div_rpow hℓ.le (by norm_num)]
    have e : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    rw [e]
    have h0 : 0 ≤ ℓin ^ (-2 : ℝ) := Real.rpow_nonneg hℓ.le _
    rw [div_div_eq_mul_div, div_one]
    linarith
  have h := Real.rpow_le_rpow_of_nonpos hpos hle (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  rw [← Real.rpow_mul (by positivity)] at h
  norm_num at h
  exact h

end QD.M8Tail
