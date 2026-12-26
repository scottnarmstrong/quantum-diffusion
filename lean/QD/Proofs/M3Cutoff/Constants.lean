module

public import QD.Defs.M3.Data
public import QD.Lib.CutoffMultiplier

/-!
# Lemma 7.13: the constants

`C_{200}` depends on the cutoff: one multiplier constant for the three directions
(`exists_multBound_all`). The final arithmetic (`final_arith`): with `v₀ = 8K²q²C_N R^{12}υ_* + 2u₁²`, `q = (n'/h₀)^{200}`,
`2√(2wv₀) + 4Kq C_R R^{1000}υ_* ≤ K(2√C_N + C_R) q · b + 4√w u₁` for `b = 4R^{2000}(√(wυ_*) + υ_*)` ((7.4) with `C = 4`).
-/

public section

namespace QD.M3Cutoff

open QD.Lib.CutoffMultiplier

/-- One multiplier constant for the three directions. -/
lemma exists_multBound_all (hF : QD.M7aFourierCutoffClaim.Stmt) {χ : (Fin 3 → ℝ) → ℝ} (hχ : M3.IsCubeCutoff χ) : ∃ K, 0 < K ∧ ∀ i, MultBound χ i K := by
  choose K hK hb using exists_multBound hF hχ
  refine ⟨∑ i, K i, Finset.sum_pos (fun i _ => hK i) Finset.univ_nonempty, fun i => (hb i).mono ?_⟩
  exact Finset.single_le_sum (f := K) (fun j _ => (hK j).le) (Finset.mem_univ i)

/-- `√(2w(8K²q²C_N R^{12}υ + 2u₁²)) ≤ 4Kq√C_N R⁶√(wυ) + 2√w u₁`. -/
lemma sqrt_level_le {K q Kn R υ w u₁ : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hKn : 0 ≤ Kn) (hυ : 0 ≤ υ) (hw : 0 ≤ w)
    (hu : 0 ≤ u₁) :
    √(2 * w * (8 * K ^ 2 * q ^ 2 * Kn * R ^ 12 * υ + 2 * u₁ ^ 2)) ≤
      4 * K * q * √Kn * R ^ 6 * √(w * υ) + 2 * √w * u₁ := by
  have h1 := Real.sq_sqrt hKn
  have h2 := Real.sq_sqrt (mul_nonneg hw hυ)
  have h3 := Real.sq_sqrt hw
  have hR6 : 0 ≤ R ^ 6 := by positivity
  have hx : 0 ≤ K * q * √Kn * R ^ 6 * √(w * υ) := by positivity
  have hy : 0 ≤ √w * u₁ := by positivity
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have e : (4 * K * q * √Kn * R ^ 6 * √(w * υ) + 2 * √w * u₁) ^ 2 =
      16 * K ^ 2 * q ^ 2 * (√Kn) ^ 2 * (R ^ 6) ^ 2 * (√(w * υ)) ^ 2 + 16 * (K * q * √Kn * R ^ 6 * √(w * υ)) * (√w * u₁) +
        4 * (√w) ^ 2 * u₁ ^ 2 := by ring
  rw [e, h1, h2, h3]
  have hxy := mul_nonneg hx hy
  have e2 : (R ^ 6) ^ 2 = R ^ 12 := by rw [← pow_mul]
  rw [e2]
  nlinarith

/-- **The final arithmetic.** -/
lemma final_arith {K q Kn Kr R υ w u₁ : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hKn : 0 ≤ Kn) (hKr : 0 ≤ Kr) (hR : 1 ≤ R)
    (hυ : 0 ≤ υ) (hw : 0 ≤ w) (hu : 0 ≤ u₁) :
    2 * √(2 * w * (8 * K ^ 2 * q ^ 2 * Kn * R ^ 12 * υ + 2 * u₁ ^ 2)) + 4 * K * q * Kr * R ^ 1000 * υ ≤
      K * (2 * √Kn + Kr) * q * M3.incrementBound 4 R w υ + 4 * √w * u₁ := by
  have hs := sqrt_level_le hK hq hKn hυ hw hu (R := R)
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have p6 : R ^ 6 ≤ R ^ 2000 := pow_le_pow_right₀ hR (by norm_num)
  have p1 : R ^ 1000 ≤ R ^ 2000 := pow_le_pow_right₀ hR (by norm_num)
  have hA : 0 ≤ K * q := mul_nonneg hK hq
  have hx : 0 ≤ √(w * υ) := Real.sqrt_nonneg _
  have hs1 : 0 ≤ √Kn := Real.sqrt_nonneg _
  have hP : 0 ≤ R ^ 2000 := pow_nonneg hR0 _
  have h1 : K * q * √Kn * √(w * υ) * R ^ 6 ≤ K * q * √Kn * √(w * υ) * R ^ 2000 :=
    mul_le_mul_of_nonneg_left p6 (mul_nonneg (mul_nonneg hA hs1) hx)
  have h2 : K * q * Kr * υ * R ^ 1000 ≤ K * q * Kr * υ * R ^ 2000 :=
    mul_le_mul_of_nonneg_left p1 (mul_nonneg (mul_nonneg hA hKr) hυ)
  have h3 : 0 ≤ K * q * √Kn * R ^ 2000 * υ := mul_nonneg (mul_nonneg (mul_nonneg hA hs1) hP) hυ
  have h4 : 0 ≤ K * q * Kr * R ^ 2000 * √(w * υ) := mul_nonneg (mul_nonneg (mul_nonneg hA hKr) hP) hx
  unfold M3.incrementBound
  nlinarith

end QD.M3Cutoff
