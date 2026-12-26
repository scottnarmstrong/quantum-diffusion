module

public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Lemma 10.9: the pointwise bound of the near drift

On the near interval `Y` itself is followed ((6.23) with exponent eight, normalized by `k = M^{-1/8}`): its drift
density is `k (DF(D) + C_S · 8 · max(‖∑B^*B‖₈, ‖∑BB^*‖₈))`. With `k|DF(D)| ≤ 2√Y‖D‖`, `‖D‖ ≤ A h^{3/2}` ((10.36),
`A = C_q/M²`), `Y ≤ C_mom f`, the near Schatten-8 bounds `k‖bracket‖₈ ≤ C_B C_mom^{3/4} h` ((10.35)) and
`f ≤ (1+ℓ)⁻¹ ≤ f_t/c_q` (`M6NearClaim`), it is at most
`(2√C_mom A + 8 C_S C_B C_mom^{3/4})/c_q · f_t · (h/f + h^{3/2}/√f)`,
whose integral `M6NearClaim` bounds ("the integrated upper bound on the drift is at most `C_q C_mom^{-1/4} + o_M(1)`" for
the
ratio). Here `g` stands for `h^{3/2}`.
-/

public section

namespace QD.M6Moment

/-- **The near drift density.** -/
lemma near_density_le {k Cm f A CS CB c34 h g l Y nD x y ft cq : ℝ} (hk : 0 ≤ k) (hCm : 0 < Cm) (hf : 0 < f)
    (hA : 0 ≤ A) (hCS : 0 ≤ CS) (hCB : 0 ≤ CB) (hc34 : 0 ≤ c34) (hh : 0 ≤ h) (hg : 0 ≤ g) (hYf : Y ≤ Cm * f)
    (hnD : 0 ≤ nD) (hl : k * |l| ≤ 2 * √Y * nD) (hD : nD ≤ A * g) (hx : k * x ≤ CB * c34 * h)
    (hy : k * y ≤ CB * c34 * h) (hcq : 0 < cq) (hft : cq * f ≤ ft) :
    k * (l + CS * 8 * max x y) ≤ (2 * √Cm * A + 8 * CS * CB * c34) / cq * ft * (h / f + g / √f) := by
  have hsf : 0 < √f := Real.sqrt_pos.2 hf
  have hsC : 0 ≤ √Cm := Real.sqrt_nonneg Cm
  have hu : f ≤ ft / cq := by
    rw [le_div_iff₀ hcq]
    linarith
  -- the first-derivative term
  have hsY : √Y ≤ √Cm * √f := by
    rw [← Real.sqrt_mul hCm.le]
    exact Real.sqrt_le_sqrt hYf
  have t1 : k * l ≤ 2 * √Cm * A * (g / √f) * f := by
    have h1 : k * l ≤ k * |l| := mul_le_mul_of_nonneg_left (le_abs_self l) hk
    have h2 : 2 * √Y * nD ≤ 2 * (√Cm * √f) * (A * g) := by
      have := mul_le_mul hsY hD hnD (mul_nonneg hsC hsf.le)
      linarith
    have e : 2 * (√Cm * √f) * (A * g) = 2 * √Cm * A * (g / √f) * f := by
      have hff : √f * √f = f := Real.mul_self_sqrt hf.le
      have e1 : g / √f * f = g * √f := by
        calc g / √f * f = g / √f * (√f * √f) := by rw [hff]
          _ = g * √f := by field_simp
      linear_combination (-(2 * √Cm * A)) * e1
    linarith
  -- the second-derivative term
  have t2 : k * (CS * 8 * max x y) ≤ 8 * CS * CB * c34 * (h / f) * f := by
    have hmax : k * max x y ≤ CB * c34 * h := by
      rw [mul_max_of_nonneg _ _ hk]
      exact max_le hx hy
    have e : 8 * CS * CB * c34 * (h / f) * f = 8 * CS * (CB * c34 * h) := by
      field_simp
    rw [e]
    have := mul_le_mul_of_nonneg_left hmax (by positivity : (0 : ℝ) ≤ 8 * CS)
    linarith
  -- replace `f` by `f_t / c_q`
  have hP1 : 0 ≤ 2 * √Cm * A * (g / √f) := by positivity
  have hP2 : 0 ≤ 8 * CS * CB * c34 * (h / f) := by positivity
  have t1' := mul_le_mul_of_nonneg_left hu hP1
  have t2' := mul_le_mul_of_nonneg_left hu hP2
  have hQ1 : 0 ≤ 2 * √Cm * A * (h / f) := by positivity
  have hQ2 : 0 ≤ 8 * CS * CB * c34 * (g / √f) := by positivity
  have hftq : 0 ≤ ft / cq := hf.le.trans hu
  have e : (2 * √Cm * A + 8 * CS * CB * c34) / cq * ft * (h / f + g / √f) =
      (2 * √Cm * A * (g / √f) + 8 * CS * CB * c34 * (h / f) +
        (2 * √Cm * A * (h / f) + 8 * CS * CB * c34 * (g / √f))) * (ft / cq) := by
    ring
  rw [e, mul_add k]
  have := mul_nonneg (add_nonneg hQ1 hQ2) hftq
  nlinarith

end QD.M6Moment
