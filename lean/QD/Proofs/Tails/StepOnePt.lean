module

public import QD.Proofs.Tails.Prob
public import QD.Proofs.Tails.Shell
public import QD.Proofs.Tails.Profile

/-!
# Proposition 20.1, Step 1: the failure probability on one annulus at one point

proof of Proposition 20.1: "Since `T_{r²t} ≤ (1+T)r²`, estimate (20.6) at radius `R/4` and Markov's
inequality bound the failure probability at a single point … by `C r^{N+1}(r/R)^{2k-m-1}`. The factor `δ` has canceled."
`TailHyp` is the conclusion of Lemma 20.4 (20.6) for one family of calculi.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace QD.Tails

variable {M : ℕ}

/-- The tail bound (20.6) of Lemma 20.4 at order `k`, for the profiles of `L`, with constant `Ct`. -/
def TailHyp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Φf : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M)
    (L : List (ℝ → ℝ)) (margin : ℝ) (k : ℕ) (Ct : ℝ) : Prop :=
  ∀ χ ∈ L, ∀ E δ : ℝ, IsAdmissibleCenter margin χ E δ → 0 < δ → δ ≤ 1 → ∀ (u : ℝ) (x₀ : Site) (R : ℝ), 1 ≤ R →
    Integrable (fun w => (M : ℝ)⁻¹ * ∑' x, (if 4 * R < Site.norm (x - x₀) then
      hsNorm (siteBlock M (evol (Φf w) u ∘L Φf w (filterFn χ E δ)) x x₀) ^ 2 else 0)) P ∧
    ∫ w, (M : ℝ)⁻¹ * ∑' x, (if 4 * R < Site.norm (x - x₀) then
      hsNorm (siteBlock M (evol (Φf w) u ∘L Φf w (filterFn χ E δ)) x x₀) ^ 2 else 0) ∂P ≤
      Ct * δ * min 1 (√(max |u| δ⁻¹) * (√(max |u| δ⁻¹) / R) ^ (2 * k))

/-- Markov's inequality on one annulus, from a bound of the expected tail beyond its inner radius. -/
lemma shell_markov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] (hM : 0 < M)
    (T : Ω → Hil M →L[ℂ] Hil M) (x₀ : Site) (R₀ : ℝ) (j : ℕ) {R : ℝ} (hR : 4 * R = 2 ^ j * R₀)
    (hint : Integrable (fun w => (M : ℝ)⁻¹ * ∑' x, (if 4 * R < Site.norm (x - x₀) then
      hsNorm (siteBlock M (T w) x x₀) ^ 2 else 0)) P) {B : ℝ}
    (hB : ∫ w, (M : ℝ)⁻¹ * ∑' x, (if 4 * R < Site.norm (x - x₀) then
      hsNorm (siteBlock M (T w) x x₀) ^ 2 else 0) ∂P ≤ B) {a : ℝ} (ha : 0 < a) :
    P {w | a < ∑' x, shellPart (colSq (T w) x₀) (distTo x₀) R₀ j x} ≤ ENNReal.ofReal (M * B / a) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hsub : {w | a < ∑' x, shellPart (colSq (T w) x₀) (distTo x₀) R₀ j x} ⊆
      {w | a / M ≤ (M : ℝ)⁻¹ * ∑' x, (if 4 * R < Site.norm (x - x₀) then
        hsNorm (siteBlock M (T w) x x₀) ^ 2 else 0)} := by
    intro w hw
    have h1 := tsum_shellPart_le_tail (colSq_nonneg (T w) x₀) (colSq_summable (T w) x₀) (distTo x₀) R₀ j hR
    change a / M ≤ (M : ℝ)⁻¹ * ∑' x, (if 4 * R < distTo x₀ x then colSq (T w) x₀ x else 0)
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (le_of_lt (lt_of_lt_of_le hw h1)) (by positivity)
  refine (measure_mono hsub).trans ((markov (fun w => mul_nonneg (by positivity)
    (tsum_nonneg fun x => by split_ifs <;> positivity)) hint (by positivity)).trans (ENNReal.ofReal_le_ofReal ?_))
  rw [div_div_eq_mul_div, mul_comm]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hB hM'.le) ha.le

/-- The numerical bound at one point: `δ` cancels. -/
lemma pt_numeric {Mr Ct δ c' r T u N m y R : ℝ} {k : ℕ} (hM : 0 ≤ Mr) (hCt : 0 ≤ Ct) (hδ : 0 < δ) (hc' : 0 < c')
    (hr : 1 ≤ r) (hu : |u| ≤ r ^ 2 * T) (hδr : r ^ (-2 : ℝ) ≤ δ) (hy : 0 < y) (hR : 4 * R * y = r) :
    Mr * (Ct * δ * min 1 (√(max |u| δ⁻¹) * (√(max |u| δ⁻¹) / R) ^ (2 * k))) / (c' * δ * (r ^ (-N) * y ^ (m + 1))) ≤
      Mr * Ct / c' * (√(max T 1) * (4 * √(max T 1)) ^ (2 * k)) * (r ^ (N + 1) * y ^ ((2 * k : ℝ) - m - 1)) := by
  have hr0 : 0 < r := by linarith
  set T₁ := max T 1 with hT₁
  have hT₁1 : 1 ≤ T₁ := le_max_right _ _
  have hR0 : 0 < R := by
    by_contra h
    push Not at h
    nlinarith
  set Tu := max |u| δ⁻¹ with hTu
  have hTu0 : 0 ≤ Tu := le_max_of_le_left (abs_nonneg _)
  have hδinv : δ⁻¹ ≤ r ^ 2 := by
    have : (r ^ (-2 : ℝ))⁻¹ = r ^ 2 := by rw [Real.rpow_neg hr0.le, inv_inv]; norm_cast
    rw [← this]
    exact inv_anti₀ (by positivity) hδr
  have hTu1 : Tu ≤ r ^ 2 * T₁ := by
    refine max_le (hu.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity))) ?_
    exact hδinv.trans (le_mul_of_one_le_right (by positivity) hT₁1)
  have hsq : √Tu ≤ r * √T₁ := by
    calc √Tu ≤ √(r ^ 2 * T₁) := Real.sqrt_le_sqrt hTu1
      _ = r * √T₁ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hr0.le]
  have hsqR : √Tu / R ≤ 4 * √T₁ * y := by
    rw [div_le_iff₀ hR0]
    calc √Tu ≤ r * √T₁ := hsq
      _ = 4 * √T₁ * y * R := by rw [← hR]; ring
  have hmn : min 1 (√Tu * (√Tu / R) ^ (2 * k)) ≤ r * √T₁ * (4 * √T₁) ^ (2 * k) * y ^ (2 * k) := by
    refine (min_le_right _ _).trans ?_
    calc √Tu * (√Tu / R) ^ (2 * k) ≤ (r * √T₁) * (4 * √T₁ * y) ^ (2 * k) :=
          mul_le_mul hsq (pow_le_pow_left₀ (by positivity) hsqR _) (by positivity) (by positivity)
      _ = r * √T₁ * (4 * √T₁) ^ (2 * k) * y ^ (2 * k) := by rw [mul_pow]; ring
  have hX : 0 < r ^ (-N) * y ^ (m + 1) := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hy2k : y ^ (2 * k) = y ^ ((2 * k : ℝ) - m - 1) * y ^ (m + 1) := by
    rw [← Real.rpow_add hy]
    rw [show (2 * k : ℝ) - m - 1 + (m + 1) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hrN : r ^ (N + 1) * r ^ (-N) = r := by
    rw [← Real.rpow_add hr0, show N + 1 + -N = 1 by ring, Real.rpow_one]
  calc Mr * (Ct * δ * min 1 (√Tu * (√Tu / R) ^ (2 * k)))
      ≤ Mr * (Ct * δ * (r * √T₁ * (4 * √T₁) ^ (2 * k) * y ^ (2 * k))) := by gcongr
    _ = Mr * (Ct * δ * (r * √T₁ * (4 * √T₁) ^ (2 * k) * (y ^ ((2 * k : ℝ) - m - 1) * y ^ (m + 1)))) := by
        rw [hy2k]
    _ = Mr * (Ct * δ * ((r ^ (N + 1) * r ^ (-N)) * √T₁ * (4 * √T₁) ^ (2 * k) *
          (y ^ ((2 * k : ℝ) - m - 1) * y ^ (m + 1)))) := by rw [hrN]
    _ = Mr * Ct / c' * (√T₁ * (4 * √T₁) ^ (2 * k)) * (r ^ (N + 1) * y ^ ((2 * k : ℝ) - m - 1)) *
          (c' * δ * (r ^ (-N) * y ^ (m + 1))) := by
        field_simp

end QD.Tails
