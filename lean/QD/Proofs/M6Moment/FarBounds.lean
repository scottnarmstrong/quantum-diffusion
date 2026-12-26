module

public import QD.Proofs.M6Moment.Smooth

/-!
# Lemma 10.9: the pointwise bounds of the far drift

With `c = k/(C_mom f)`, `k = M^{-1/8}`, `R = c F(Z) = Y/(C_mom f)` and the bounds up to the stopping time (`Y ≤ C_mom f`, the
drift bound `‖D‖ ≤ (C_q/M²) h² p` and the scalar test bound `V ≤ W h² f` of (10.36) with (10.7), the far Schatten-8
bounds `M^{-1/8}‖bracket‖₈ ≤ C_B C_mom h² f`), these are the hypotheses of `drift_trans_ratio_le`:

* `decay_le`: `c' F ≤ -(q h²/4) R` from `(log f)' ≥ q h²/4` ((10.7));
* `second_le`: `c · C_S · 8 · max(‖∑B^*B‖₈, ‖∑BB^*‖₈) ≤ 8 C_S C_B h²` ("the second derivative contributes at most a constant times
  the larger normalized Schatten bound");
* `grad_drift_le`: `c · DF(D) ≤ (2A/√C_mom) h²` with `A = C_q/M²` ("a fixed multiple of `M^{-2}h²`");
* `noise_sum_le`: `∑ (c DF B_ι)² ≤ 4 W h²/C_mom` ("the bracket density of the ratio is bounded by a fixed multiple of `h²/M`").
-/

public section

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- `c' F ≤ -(q h²/4) R` on the far interval. -/
lemma decay_le {k Cpr q η s d hh : ℝ} (x y : Fin 3 → ℤ) (hCq : 0 < Cpr * q) (hs : 0 < 1 - s + η) (hk : 0 ≤ k)
    (hd : HasDerivAt (fun s => Real.log (profAt Cpr q η x y s)) d s) (hdq : q * hh ^ 2 / 4 ≤ d) {F : V → ℝ} {Z : V}
    (hF : 0 ≤ F Z) :
    deriv (coef k Cpr q η x y) s * F Z ≤ -(q * hh ^ 2 / 4) * ratio (coef k Cpr q η x y) F (s, Z) := by
  rw [(hasDerivAt_coef x y hCq hs hd).deriv]
  have hR : 0 ≤ coef k Cpr q η x y s * F Z := mul_nonneg (coef_nonneg x y hk hCq hs) hF
  have h := mul_le_mul_of_nonneg_right hdq hR
  simp only [ratio]
  linarith

/-- The second-order term: `c · C_S · 8 · max x y ≤ 8 C_S C_B h²`. -/
lemma second_le {k Cm f CS CB hh x y : ℝ} (hk : 0 ≤ k) (hCm : 0 < Cm) (hf : 0 < f) (hCS : 0 ≤ CS)
    (hx : k * x ≤ CB * Cm * hh ^ 2 * f) (hy : k * y ≤ CB * Cm * hh ^ 2 * f) :
    k / (Cm * f) * (CS * 8 * max x y) ≤ 8 * CS * CB * hh ^ 2 := by
  have hmax : k * max x y ≤ CB * Cm * hh ^ 2 * f := by
    rw [mul_max_of_nonneg _ _ hk]
    exact max_le hx hy
  have hCf : 0 < Cm * f := mul_pos hCm hf
  have e : k / (Cm * f) * (CS * 8 * max x y) = CS * 8 * (k * max x y) / (Cm * f) := by ring
  rw [e, div_le_iff₀ hCf]
  have := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ CS * 8)
  linarith

/-- The first derivative against the drift: `c · l ≤ 2 A h²/√C_mom` if `k|l| ≤ 2√Y‖D‖`, `‖D‖ ≤ A h² p`, `p² = f`,
`Y ≤ C_mom f`. -/
lemma grad_drift_le {k Cm f p A hh l Y nD : ℝ} (hk : 0 ≤ k) (hCm : 0 < Cm) (hf : 0 < f) (hp : 0 ≤ p) (hpf : p * p = f)
    (hYf : Y ≤ Cm * f) (hnD : 0 ≤ nD) (hl : k * |l| ≤ 2 * √Y * nD) (hD : nD ≤ A * (hh ^ 2 * p)) :
    k / (Cm * f) * l ≤ 2 * A * hh ^ 2 / √Cm := by
  have hCf : 0 < Cm * f := mul_pos hCm hf
  have hsC : 0 < √Cm := Real.sqrt_pos.2 hCm
  have hsY : √Y ≤ √Cm * p := by
    rw [← Real.sqrt_mul_self hp, ← Real.sqrt_mul hCm.le, hpf]
    exact Real.sqrt_le_sqrt hYf
  have h1 : 2 * √Y * nD ≤ 2 * (√Cm * p) * (A * (hh ^ 2 * p)) := by
    have := mul_le_mul hsY hD hnD (mul_nonneg hsC.le hp)
    linarith
  have hsq : √Cm * √Cm = Cm := Real.mul_self_sqrt hCm.le
  calc k / (Cm * f) * l ≤ k / (Cm * f) * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) (div_nonneg hk hCf.le)
    _ = k * |l| / (Cm * f) := by ring
    _ ≤ 2 * (√Cm * p) * (A * (hh ^ 2 * p)) / (Cm * f) := div_le_div_of_nonneg_right (hl.trans h1) hCf.le
    _ = 2 * A * hh ^ 2 / √Cm := by
      rw [div_eq_div_iff hCf.ne' hsC.ne', ← hpf]
      linear_combination (2 * A * hh ^ 2 * p * p) * hsq

/-- The bracket density of the ratio: `∑ (c l_ι)² ≤ 4 W h²/C_mom` if `k² ∑ l_ι² ≤ 4 Y V`, `Y ≤ C_mom f`, `V ≤ W h² f`. -/
lemma noise_sum_le {κ : Type*} [Fintype κ] {k Cm f W hh Y V' : ℝ} {l : κ → ℝ} (hCm : 0 < Cm) (hf : 0 < f)
    (hV : 0 ≤ V') (hYf : Y ≤ Cm * f) (hVW : V' ≤ W * hh ^ 2 * f) (hsum : k * k * ∑ i, l i ^ 2 ≤ 4 * Y * V') :
    ∑ i, (k / (Cm * f) * l i) ^ 2 ≤ 4 * W * hh ^ 2 / Cm := by
  have hCf : 0 < Cm * f := mul_pos hCm hf
  have e : ∑ i, (k / (Cm * f) * l i) ^ 2 = (k * k * ∑ i, l i ^ 2) / (Cm * f) ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have h1 : 4 * Y * V' ≤ 4 * (Cm * f) * (W * hh ^ 2 * f) := by
    have := mul_le_mul hYf hVW hV hCf.le
    linarith
  have e2 : 4 * W * hh ^ 2 / Cm * (Cm * f) ^ 2 = 4 * (Cm * f) * (W * hh ^ 2 * f) := by
    field_simp
  rw [e, div_le_iff₀ (pow_pos hCf 2), e2]
  linarith

end QD.M6Moment
