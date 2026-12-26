module

public import QD.Defs.Model.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Row bounds and the Grönwall factor (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "The row estimates (7.27) and (7.30) give, for each row, a bracket rate for
`dN_s u_s` bounded by `CR^{1000}υh⁶‖u_s‖²_∞` and `‖Y_s u_s‖_∞ ≤ CR^{1000}υh⁴‖u_s‖_∞`" and "The factor is at most
`(h̃(s')/h̃(s₁))⁴`".

* `noise_row`: the second clause of `QD.M3Noise.Stmt` (for `‖f‖_∞ ≤ 1`) scaled to `‖u‖_∞ ≤ K`;
* `sq_re_le`, `sq_im_le`: the real and imaginary parts of a row of `dN u` have bracket rate at most the complex one;
* `norm_mulVec_le`, `norm_transpose_mulVec_le`: a row (column) sum bound, as in `QD.M3Residual.Stmt`, bounds `‖Zu‖_∞`;
* `gronwall_factor`: with the rate `a(s) = 2/(1 - s ∧ s')`, the factor `exp ∫_{t₀}^t a` is `((1 - t₀)/(1 - t))²`, which is
  `(h̃(t)/h̃(t₀))⁴` for `h̃ = (1 - s)^{-1/2}` (`heightLength_ratio`).
-/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace QD.M8Tail

section Rows

variable {Λ κ : Type*} [Fintype Λ]

/-- The noise row bound of `QD.M3Noise.Stmt`, scaled from `‖f‖_∞ ≤ 1` to `‖u‖_∞ ≤ K`. -/
lemma noise_row (D : Finset κ) (X' : κ → Matrix Λ Λ ℂ) {B : ℝ}
    (hN : ∀ f : Λ → ℂ, (∀ x, ‖f x‖ ≤ 1) → ∀ x : Λ,
      ∑ ι ∈ D, (‖(X' ι *ᵥ f) x‖ ^ 2 + ‖((X' ι)ᵀ *ᵥ f) x‖ ^ 2) ≤ B)
    {u : Λ → ℂ} {K : ℝ} (hK : 0 < K) (hu : ∀ x, ‖u x‖ ≤ K) (x : Λ) :
    ∑ ι ∈ D, ‖(X' ι *ᵥ u) x‖ ^ 2 ≤ B * K ^ 2 ∧ ∑ ι ∈ D, ‖((X' ι)ᵀ *ᵥ u) x‖ ^ 2 ≤ B * K ^ 2 := by
  set f : Λ → ℂ := ((K⁻¹ : ℝ) : ℂ) • u with hf
  have hf1 : ∀ y, ‖f y‖ ≤ 1 := by
    intro y
    rw [hf, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hK.le)]
    calc K⁻¹ * ‖u y‖ ≤ K⁻¹ * K := mul_le_mul_of_nonneg_left (hu y) (inv_nonneg.2 hK.le)
      _ = 1 := inv_mul_cancel₀ hK.ne'
  have hsc : ∀ A : Matrix Λ Λ ℂ, ‖(A *ᵥ f) x‖ ^ 2 = (K ^ 2)⁻¹ * ‖(A *ᵥ u) x‖ ^ 2 := by
    intro A
    rw [hf, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hK.le), mul_pow, inv_pow]
  have h := hN f hf1 x
  simp only [hsc, ← mul_add, ← Finset.mul_sum] at h
  have hK2 : 0 < K ^ 2 := pow_pos hK 2
  have hsum : ∑ ι ∈ D, (‖(X' ι *ᵥ u) x‖ ^ 2 + ‖((X' ι)ᵀ *ᵥ u) x‖ ^ 2) ≤ B * K ^ 2 := by
    rw [mul_comm B]
    exact (inv_mul_le_iff₀ hK2).1 h
  rw [Finset.sum_add_distrib] at hsum
  have h1 : 0 ≤ ∑ ι ∈ D, ‖(X' ι *ᵥ u) x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ ι ∈ D, ‖((X' ι)ᵀ *ᵥ u) x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact ⟨by linarith, by linarith⟩

lemma sq_re_le (D : Finset κ) (v : κ → ℂ) : ∑ ι ∈ D, (v ι).re ^ 2 ≤ ∑ ι ∈ D, ‖v ι‖ ^ 2 :=
  Finset.sum_le_sum fun ι _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (v ι).im]

lemma sq_im_le (D : Finset κ) (v : κ → ℂ) : ∑ ι ∈ D, (v ι).im ^ 2 ≤ ∑ ι ∈ D, ‖v ι‖ ^ 2 :=
  Finset.sum_le_sum fun ι _ => by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (v ι).re]

/-- A row sum bound bounds a row of `Zu`. -/
lemma norm_mulVec_le (Z : Matrix Λ Λ ℂ) {u : Λ → ℂ} {K B : ℝ} (hK : 0 ≤ K) (hu : ∀ x, ‖u x‖ ≤ K) (x : Λ)
    (hZ : ∑ y, ‖Z x y‖ ≤ B) : ‖(Z *ᵥ u) x‖ ≤ B * K := by
  calc ‖(Z *ᵥ u) x‖ = ‖∑ y, Z x y * u y‖ := rfl
    _ ≤ ∑ y, ‖Z x y‖ * ‖u y‖ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => (norm_mul _ _).le)
    _ ≤ ∑ y, ‖Z x y‖ * K := Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hu y) (norm_nonneg _)
    _ = (∑ y, ‖Z x y‖) * K := (Finset.sum_mul _ _ _).symm
    _ ≤ B * K := mul_le_mul_of_nonneg_right hZ hK

/-- A column sum bound bounds a row of `Zᵀu`. -/
lemma norm_transpose_mulVec_le (Z : Matrix Λ Λ ℂ) {u : Λ → ℂ} {K B : ℝ} (hK : 0 ≤ K) (hu : ∀ x, ‖u x‖ ≤ K)
    (y : Λ) (hZ : ∑ x, ‖Z x y‖ ≤ B) : ‖(Zᵀ *ᵥ u) y‖ ≤ B * K :=
  norm_mulVec_le Zᵀ hK hu y hZ

end Rows

section Factor

/-- `∫_{t₀}^t 2/(1 - s) ds = 2 log((1 - t₀)/(1 - t))` for `t₀ ≤ t < 1`. -/
lemma integral_two_div (t₀ t : ℝ) (h : t₀ ≤ t) (ht : t < 1) :
    ∫ s in t₀..t, 2 * (1 - s)⁻¹ = 2 * Real.log ((1 - t₀) / (1 - t)) := by
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left (fun x => x⁻¹),
    integral_inv_of_pos (by linarith) (by linarith)]

/-- The rate `2/(1 - s)`, frozen after `s'`. -/
noncomputable def rate (s' : ℝ) (s : ℝ) : ℝ := 2 * (1 - min s s')⁻¹

lemma continuous_rate {s' : ℝ} (hs' : s' < 1) : Continuous (rate s') := by
  refine continuous_const.mul (Continuous.inv₀ (continuous_const.sub (continuous_id.min continuous_const)) fun s => ?_)
  have : min s s' ≤ s' := min_le_right _ _
  linarith

lemma rate_nonneg {s' : ℝ} (hs' : s' < 1) (s : ℝ) : 0 ≤ rate s' s := by
  have : min s s' ≤ s' := min_le_right _ _
  exact mul_nonneg zero_le_two (inv_nonneg.2 (by linarith))

/-- The Grönwall factor: `exp ∫_{t₀}^t rate = ((1 - t₀)/(1 - t))²` for `t₀ ≤ t ≤ s' < 1`. -/
lemma gronwall_factor {s' : ℝ} (hs' : s' < 1) {t₀ t : ℝ} (h0 : t₀ ≤ t) (ht : t ≤ s') :
    Real.exp (∫ s in t₀..t, rate s' s) = ((1 - t₀) / (1 - t)) ^ 2 := by
  have hc : ∫ s in t₀..t, rate s' s = ∫ s in t₀..t, 2 * (1 - s)⁻¹ := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le h0] at hs
    simp only [rate, min_eq_left (hs.2.trans ht)]
  have hpos : 0 < (1 - t₀) / (1 - t) := div_pos (by linarith) (by linarith)
  rw [hc, integral_two_div t₀ t h0 (by linarith), mul_comm, Real.exp_mul, Real.exp_log hpos]
  norm_cast

end Factor

end QD.M8Tail
