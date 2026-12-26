module

public import QD.Proofs.PHomresp.WeakForm

/-!
# Proposition 16.3: the normalized norms of a test pair

"Test (16.16) with pairs normalized by `‖u'‖_{(r)} + r‖(∂v', w')‖_{(r)} ≤ 1`, `u' = v' + Jw'`. Thus `‖u' - v'‖_{(r)} ≤ J/r` and
`‖v'‖_{(r)} ≤ 2`."

With `t = tnorm r J (v', w')`: `cn(∂v', w') ≤ √r t` (`cn_le_tnorm`), `(∑|w'|²)^{1/2} ≤ cn(∂v', w')` (`sqrt_sum_w_le`),
`(∑|v'|²)^{1/2} ≤ r√r (1 + J) t` (`sqrt_sum_v_le`), and the pairing bound `|r^{-3}∑ conj(φ)ψ| ≤ ‖φ‖_{(r)}(r√r)⁻¹(∑|ψ|²)^{1/2}`.
`geom_le` is the bookkeeping `r^{-2}√r(1 + 2r)^{3/2} ≤ 6`.
-/

@[expose] public section

open scoped ComplexConjugate

namespace QD.PHomresp

variable {Λ : Finset Site}

lemma rpow_neg_three_halves {r : ℝ} (hr : 0 < r) : r ^ (-(3 / 2 : ℝ)) = (r * √r)⁻¹ := by
  rw [Real.rpow_neg hr.le, Real.sqrt_eq_rpow, ← Real.rpow_one_add' hr.le (by norm_num)]
  norm_num

lemma scaledNorm_eq {r : ℝ} (hr : 0 < r) (φ : Λ → ℂ) : scaledNorm r φ = (r * √r)⁻¹ * √(∑ x, ‖φ x‖ ^ 2) := by
  rw [scaledNorm, rpow_neg_three_halves hr]

lemma cn_le_tnorm {r : ℝ} (hr : 0 < r) (J : ℝ) (v w : Λ → ℂ) : cn Λ (pOf Λ v w) ≤ √r * tnorm r J (v, w) := by
  have h1 : r * (r ^ (-(3 / 2 : ℝ)) * cn Λ (pOf Λ v w)) ≤ tnorm r J (v, w) :=
    le_add_of_nonneg_left (scaledNorm_nonneg hr _)
  rw [rpow_neg_three_halves hr] at h1
  have hs : 0 < √r := Real.sqrt_pos.2 hr
  have e : r * ((r * √r)⁻¹ * cn Λ (pOf Λ v w)) = cn Λ (pOf Λ v w) / √r := by
    field_simp
  rw [e, div_le_iff₀ hs] at h1
  linarith

lemma sqrt_sum_w_le (v w : Λ → ℂ) : √(∑ x, ‖w x‖ ^ 2) ≤ cn Λ (pOf Λ v w) := by
  refine Real.sqrt_le_sqrt ?_
  rw [← Finset.sum_coe_sort Λ (fun x => ∑ c, ‖pOf Λ v w x c‖ ^ 2)]
  refine Finset.sum_le_sum fun x _ => ?_
  have h : ‖w x‖ ^ 2 = ‖pOf Λ v w x.1 none‖ ^ 2 := by
    simp only [pOf, siteValue, x.2, dite_true, Subtype.coe_eta]
  rw [h]
  exact Finset.single_le_sum (f := fun c => ‖pOf Λ v w x.1 c‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ none)

lemma sqrt_sum_le_of {r : ℝ} (hr : 0 < r) (φ : Λ → ℂ) : √(∑ x, ‖φ x‖ ^ 2) = r * √r * scaledNorm r φ := by
  rw [scaledNorm_eq hr]
  have : r * √r ≠ 0 := (mul_pos hr (Real.sqrt_pos.2 hr)).ne'
  field_simp

lemma sqrt_sum_add_le (φ ψ : Λ → ℂ) : √(∑ x, ‖φ x + ψ x‖ ^ 2) ≤ √(∑ x, ‖φ x‖ ^ 2) + √(∑ x, ‖ψ x‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 φ : EuclideanSpace ℂ Λ) (WithLp.toLp 2 ψ)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  exact h

/-- `(∑|v'|²)^{1/2} ≤ r√r (1 + J) t` for `J ≥ 0`, `r ≥ 1`. -/
lemma sqrt_sum_v_le {r J : ℝ} (hr : 1 ≤ r) (hJ : 0 ≤ J) (v w : Λ → ℂ) :
    √(∑ x, ‖v x‖ ^ 2) ≤ r * √r * ((1 + J) * tnorm r J (v, w)) := by
  have hr0 : 0 < r := by linarith
  have hsr : 0 < √r := Real.sqrt_pos.2 hr0
  have ht := tnorm_nonneg hr0 J (v, w)
  have hu := scaledNorm_le_tnorm hr0 J (v, w)
  have hv : ∀ x, (v + (J : ℂ) • w) x + -((J : ℂ) * w x) = v x := fun x => by
    simp
  have h1 := sqrt_sum_add_le (v + (J : ℂ) • w) (fun x => -((J : ℂ) * w x))
  simp only [hv] at h1
  have h2 : √(∑ x, ‖-((J : ℂ) * w x)‖ ^ 2) = J * √(∑ x, ‖w x‖ ^ 2) := by
    simp only [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hJ, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hJ]
  rw [h2, sqrt_sum_le_of hr0 (v + (J : ℂ) • w)] at h1
  have h3 := (sqrt_sum_w_le v w).trans (cn_le_tnorm hr0 J v w)
  have h4 : √r ≤ r * √r := le_mul_of_one_le_left hsr.le hr
  calc √(∑ x, ‖v x‖ ^ 2) ≤ r * √r * scaledNorm r (v + (J : ℂ) • w) + J * √(∑ x, ‖w x‖ ^ 2) := h1
    _ ≤ r * √r * tnorm r J (v, w) + J * (r * √r * tnorm r J (v, w)) := by
        gcongr
        · exact h3.trans (mul_le_mul_of_nonneg_right h4 ht)
    _ = _ := by ring

/-- The pairing bound. -/
lemma norm_scaled_pair_le {r : ℝ} (hr : 0 < r) (φ ψ : Λ → ℂ) :
    ‖((r ^ (-3 : ℤ) : ℝ) : ℂ) * ∑ x, conj (φ x) * ψ x‖ ≤ scaledNorm r φ * ((r * √r)⁻¹ * √(∑ x, ‖ψ x‖ ^ 2)) := by
  have hcs : ‖∑ x, conj (φ x) * ψ x‖ ≤ √(∑ x, ‖φ x‖ ^ 2) * √(∑ x, ‖ψ x‖ ^ 2) := by
    refine (norm_sum_le _ _).trans ?_
    have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun x => ‖φ x‖) (fun x => ‖ψ x‖)
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) h
    rw [norm_mul, Complex.norm_conj]
  have hr3 : (r ^ (-3 : ℤ) : ℝ) = (r * √r)⁻¹ * (r * √r)⁻¹ := by
    rw [zpow_neg, ← mul_inv]
    congr 1
    have : r * √r * (r * √r) = r ^ 2 * (√r * √r) := by ring
    rw [this, Real.mul_self_sqrt hr.le]
    norm_cast
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (zpow_pos hr _), hr3, scaledNorm_eq hr]
  have h0 : 0 ≤ (r * √r)⁻¹ := inv_nonneg.2 (mul_nonneg hr.le (Real.sqrt_nonneg _))
  calc (r * √r)⁻¹ * (r * √r)⁻¹ * ‖∑ x, conj (φ x) * ψ x‖ ≤
        (r * √r)⁻¹ * (r * √r)⁻¹ * (√(∑ x, ‖φ x‖ ^ 2) * √(∑ x, ‖ψ x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hcs (mul_nonneg h0 h0)
    _ = _ := by ring

lemma le_mul_sqrt_of_sq_le {X Z N : ℝ} (hZ : 0 ≤ Z) (h : X ^ 2 ≤ Z ^ 2 * N) : X ≤ Z * √N := by
  rw [← Real.sqrt_sq hZ, ← Real.sqrt_mul (sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le h

lemma one_add_two_mul_cube_le {r : ℝ} (hr : 1 ≤ r) : (1 + 2 * r) ^ 3 ≤ 27 * r ^ 3 := by
  have : 1 + 2 * r ≤ 3 * r := by linarith
  calc (1 + 2 * r) ^ 3 ≤ (3 * r) ^ 3 := pow_le_pow_left₀ (by linarith) this 3
    _ = 27 * r ^ 3 := by ring

/-- `r^{-2}√r(1 + 2r)^{3/2} ≤ 6`. -/
lemma geom_le {r : ℝ} (hr : 1 ≤ r) : (r ^ 2)⁻¹ * (√r * √((1 + 2 * r) ^ 3)) ≤ 6 := by
  have hr0 : 0 < r := by linarith
  rw [← Real.sqrt_mul hr0.le]
  have h1 : r * (1 + 2 * r) ^ 3 ≤ (6 * r ^ 2) ^ 2 := by
    have := one_add_two_mul_cube_le hr
    nlinarith [pow_pos hr0 3, pow_pos hr0 4]
  have h2 : √(r * (1 + 2 * r) ^ 3) ≤ 6 * r ^ 2 := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith

/-- `(r√r)⁻¹(1 + 2r)^{3/2} ≤ 6`. -/
lemma geom_le' {r : ℝ} (hr : 1 ≤ r) : (r * √r)⁻¹ * √((1 + 2 * r) ^ 3) ≤ 6 := by
  have hr0 : 0 < r := by linarith
  have hs : 0 < r * √r := mul_pos hr0 (Real.sqrt_pos.2 hr0)
  have h1 : (1 + 2 * r) ^ 3 ≤ (6 * (r * √r)) ^ 2 := by
    have := one_add_two_mul_cube_le hr
    have e : (6 * (r * √r)) ^ 2 = 36 * r ^ 3 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hr0.le]
      ring
    rw [e]
    nlinarith [pow_pos hr0 3]
  have h2 : √((1 + 2 * r) ^ 3) ≤ 6 * (r * √r) := Real.sqrt_le_iff.2 ⟨by positivity, h1⟩
  rw [inv_mul_le_iff₀ hs]
  linarith

end QD.PHomresp
