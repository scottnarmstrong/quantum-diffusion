module

public import QD.Statements.M7.M7bEveryJ0Claim
public import QD.Statements.M7.Everylength
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Claim `M7bEveryJ0Claim` (the initial estimate at `J₀ = exp(M^{0.9})`)

Paper: §12.3.

Proposition 12.4 is applied with `b = 10³/ν₀ + 1`. For large `M` (by the size facts
`size_eventually`):
* `M^b ≤ exp(M^{0.9})` (`rpow_le_exp`), since `log M ≤ M^{0.45}/0.45`;
* `log(n+1) ≤ log 2 + B³M^{0.9} ≤ M^{0.95}` for `n ≤ J^{B³}` (`log_succ_le`).
-/

public section

open Filter

namespace QD.M7bEveryJ0Claim

/-- `x^b ≤ exp(x^{0.9})` once `b/0.45 ≤ x^{0.45}`. -/
lemma rpow_le_exp {b x : ℝ} (hx : 1 ≤ x) (hb : 0 ≤ b) (h : b / 0.45 ≤ x ^ (0.45 : ℝ)) :
    x ^ b ≤ Real.exp (x ^ (0.9 : ℝ)) := by
  have hx0 : 0 < x := by linarith
  rw [Real.rpow_def_of_pos hx0]
  apply Real.exp_le_exp.2
  have hlog : Real.log x ≤ x ^ (0.45 : ℝ) / 0.45 := Real.log_le_rpow_div hx0.le (by norm_num)
  have hsplit : x ^ (0.9 : ℝ) = x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hp : 0 ≤ x ^ (0.45 : ℝ) := Real.rpow_nonneg hx0.le _
  calc Real.log x * b ≤ x ^ (0.45 : ℝ) / 0.45 * b := mul_le_mul_of_nonneg_right hlog hb
    _ = x ^ (0.45 : ℝ) * (b / 0.45) := by ring
    _ ≤ x ^ (0.45 : ℝ) * x ^ (0.45 : ℝ) := mul_le_mul_of_nonneg_left h hp
    _ = x ^ (0.9 : ℝ) := hsplit.symm

/-- `log(n+1) ≤ x^{0.95}` for `1 ≤ n ≤ exp(x^{0.9})^{B³}` once `B³ + 1 ≤ x^{0.05}`. -/
lemma log_succ_le {B x : ℝ} {n : ℕ} (hx : 1 ≤ x) (hB : 1 ≤ B) (h : B ^ 3 + 1 ≤ x ^ (0.05 : ℝ))
    (hn1 : 1 ≤ (n : ℝ)) (hn : (n : ℝ) ≤ Real.exp (x ^ (0.9 : ℝ)) ^ (B ^ 3)) :
    Real.log ((n : ℝ) + 1) ≤ x ^ (0.95 : ℝ) := by
  have hx0 : 0 < x := by linarith
  have hB3 : 0 ≤ B ^ 3 := by positivity
  rw [← Real.exp_mul] at hn
  have hlogn : Real.log n ≤ x ^ (0.9 : ℝ) * B ^ 3 := by
    rw [Real.log_le_iff_le_exp (by linarith)]; exact hn
  have h2 : Real.log ((n : ℝ) + 1) ≤ Real.log 2 + Real.log n := by
    rw [← Real.log_mul (by norm_num) (by linarith)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (x := 2) (by norm_num); linarith
  have h09 : 1 ≤ x ^ (0.9 : ℝ) := Real.one_le_rpow hx (by norm_num)
  have hsplit : x ^ (0.95 : ℝ) = x ^ (0.9 : ℝ) * x ^ (0.05 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hmul : x ^ (0.9 : ℝ) * (B ^ 3 + 1) ≤ x ^ (0.9 : ℝ) * x ^ (0.05 : ℝ) :=
    mul_le_mul_of_nonneg_left h (by linarith)
  rw [hsplit]
  nlinarith

/-- The size facts for large `x`. -/
lemma size_eventually (b B : ℝ) : ∃ M₁ : ℝ, ∀ x : ℝ, M₁ ≤ x →
    1 ≤ x ∧ b / 0.45 ≤ x ^ (0.45 : ℝ) ∧ B ^ 3 + 1 ≤ x ^ (0.05 : ℝ) :=
  eventually_atTop.1 ((eventually_ge_atTop 1).and
    (((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _).and
      ((tendsto_rpow_atTop (by norm_num)).eventually_ge_atTop _)))

end QD.M7bEveryJ0Claim

theorem QD.M7bEveryJ0Claim.proof : QD.Everylength.Stmt → QD.M7bEveryJ0Claim.Stmt := by
  intro hE cstar hc hc' a b' ha hab hb'
  obtain ⟨Cpr₀, hCpr⟩ := hE cstar hc hc' a b' ha hab hb'
  refine ⟨Cpr₀, fun Cpr hCpr' => ?_⟩
  obtain ⟨Cemp₀, hCemp⟩ := hCpr Cpr hCpr'
  refine ⟨Cemp₀, fun Cemp hCemp' => ?_⟩
  obtain ⟨q₀₀, hq⟩ := hCemp Cemp hCemp'
  refine ⟨q₀₀, fun q₀ hq₀ ν₀ hν hν' B hB D hD Cg hCg => ?_⟩
  have hb0 : 0 ≤ 10 ^ (3 : ℕ) / ν₀ := by positivity
  obtain ⟨M₀, hM⟩ := hq q₀ hq₀ ν₀ hν hν' (10 ^ (3 : ℕ) / ν₀ + 1) (by linarith) D hD Cg hCg
  obtain ⟨M₁, hM₁⟩ := size_eventually (10 ^ (3 : ℕ) / ν₀ + 1) B
  refine ⟨max M₀ M₁, fun M hMM J hJ n hn1 hn2 => ?_⟩
  obtain ⟨hx1, hxb, hxB⟩ := hM₁ M ((le_max_right _ _).trans hMM)
  have hJ1 : 1 ≤ J := hJ ▸ Real.one_le_exp (Real.rpow_nonneg (by linarith) _)
  have hn : (1 : ℝ) ≤ n := (Real.one_le_rpow hJ1 (by norm_num)).trans hn1
  refine hM M ((le_max_left _ _).trans hMM) J ?_ n hn1 ?_
  · rw [hJ]; exact rpow_le_exp hx1 (by linarith) hxb
  · exact log_succ_le hx1 hB hxB hn (hJ ▸ hn2)
