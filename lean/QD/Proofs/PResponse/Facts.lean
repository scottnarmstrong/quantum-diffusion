module

public import QD.Lib.ContMeasurable
public import QD.Lib.M9RemovalBlocks
public import QD.Lib.M9RemovalProfile
public import QD.Defs.M11.Cube
public import QD.Proofs.PResponse.RespLines

/-!
# Proposition 17.1: small facts for the assembly (Steps 1 and 5)

* `contClauses_mono`: the time-one clauses are monotone in the bound `b` (the bound `Ch(s_J)^{-0.1}` of `time_one` depends on
  `η` only through `h = (τ + η)^{-1/2} ≥ (2τ)^{-1/2}`).
* `scaledNorm_test_le`: `‖f_r‖_{(r)} ≤ 6K³` for a test within `K ≥ 1`, `r ≥ 1` (proof of Proposition 17.1,
  "`‖f_{i,r}‖_{(r)} ≤ CJ^{5ν/2}`").
* `abs_massRatio_le`: `|υ| ≤ R/v_*` from the crude bound `Im G_{xx} ≤ R` of (G1) ("`‖υ‖_∞ ≤ CJ^{ν₀/2}` by (G1)").
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.PResponse

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The time-one clauses are monotone in the bound. -/
lemma contClauses_mono {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b b' : ℝ} {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (h : QD.Lib.ContMeasurable.contClauses S sJ U b H₀ H₁) (hb : b ≤ b') :
    QD.Lib.ContMeasurable.contClauses S sJ U b' H₀ H₁ := by
  intro ga hga z₁ h₁ z₂ h₂
  obtain ⟨a1, a2, a3, a4⟩ := h ga hga z₁ h₁ z₂ h₂
  exact ⟨a1, a2, a3.trans hb, a4.trans hb⟩

/-- `|υ_x| ≤ R/v` when the trace field is the site trace of `G` and `‖G_{xx}‖ ≤ R` (crude bounds, `profile x x = 1`). -/
lemma abs_massRatio_le {g : Λ → ℂ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hg : ∀ x, g x = siteTrace G x)
    {Cpr q J R v : ℝ} (hv : 0 < v) (hG : ∀ x y, matOpNorm (block G x y) ≤ R * profile Cpr q J x.1 y.1) (x : Λ) :
    |massRatio g v x| ≤ R / v := by
  unfold massRatio
  rw [abs_div, abs_of_pos hv]
  gcongr
  calc |(g x).im| ≤ ‖g x‖ := Complex.abs_im_le_norm _
    _ = ‖siteTrace G x‖ := by rw [hg x]
    _ ≤ ‖block G x x‖ := QD.Lib.M9RemovalBlocks.norm_siteTrace_le G x
    _ ≤ R := by
      have := hG x x
      rw [QD.Lib.M9RemovalProfile.profile_self, mul_one] at this
      exact this

/-- `‖f_r‖_{(r)} ≤ 6K³` for a test within `K ≥ 1` and `r ≥ 1`. -/
lemma scaledNorm_test_le {r K : ℝ} (hr : 1 ≤ r) (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin 3) → ℂ}
    (hf : IsTestFunctionWithin K f) : scaledNorm r (fun x : Λ => sampleScaled r f x.1) ≤ 6 * K ^ 3 := by
  have hr0 : 0 < r := by linarith
  refine (scaledNorm_sample_le hr0 (by linarith) hf).trans ?_
  have h1 : (2 * (r * K) + 1) ^ 3 ≤ (3 * r * K) ^ 3 := by
    have : 2 * (r * K) + 1 ≤ 3 * r * K := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 3
  have h2 : √((2 * (r * K) + 1) ^ 3) ≤ (3 * r * K) * √(3 * r * K) := by
    calc √((2 * (r * K) + 1) ^ 3) ≤ √((3 * r * K) ^ 3) := Real.sqrt_le_sqrt h1
      _ = (3 * r * K) * √(3 * r * K) := by
        rw [pow_succ, pow_two, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  have e : r ^ (-(3 / 2 : ℝ)) * √r * r = 1 := by
    rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add_one hr0.ne', ← Real.rpow_add hr0]
    norm_num
  have h3 : √(3 * r * K) = √r * √(3 * K) := by
    rw [show 3 * r * K = r * (3 * K) by ring, Real.sqrt_mul hr0.le]
  have h4 : √(3 * K) ≤ 2 * K := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hrp : 0 ≤ r ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg hr0.le _
  calc r ^ (-(3 / 2 : ℝ)) * (K * √((2 * (r * K) + 1) ^ 3))
      ≤ r ^ (-(3 / 2 : ℝ)) * (K * ((3 * r * K) * √(3 * r * K))) := by gcongr
    _ = (r ^ (-(3 / 2 : ℝ)) * √r * r) * (3 * K ^ 2 * √(3 * K)) := by rw [h3]; ring
    _ = 3 * K ^ 2 * √(3 * K) := by rw [e, one_mul]
    _ ≤ 3 * K ^ 2 * (2 * K) := by gcongr
    _ = 6 * K ^ 3 := by ring

end QD.PResponse
