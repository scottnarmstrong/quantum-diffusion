module

public import QD.Defs.M1.Transforms
public import QD.Lib.CellAverage
public import QD.Lib.Semicircle
public import QD.Lib.Walk

/-!
# Library: bounds for the grid average, `msc` on a bulk window, `Δ` and `v_*` of an opposite pair
-/

public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.Lib.PairBounds

variable {Λ : Finset (Fin 3 → ℤ)}

lemma norm_cellAverage_le (𝒢 : Finpartition Λ) : ‖cellAverage 𝒢‖ ≤ 1 := by
  rw [QD.Lib.cellAverage_eq_cplx 𝒢]
  refine QD.Lib.Walk.norm_cplx_le_one_of_symm_stochastic _ (fun x y => ?_) (QD.Lib.realAverage_nonneg 𝒢)
    (QD.Lib.realAverage_row_sum 𝒢)
  unfold QD.Lib.realAverage
  by_cases h : 𝒢.part x.1 = 𝒢.part y.1
  · rw [ite_eq_left h, ite_eq_left h.symm, h]
  · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The lower bound for `Im msc` on the window and `|msc| ≤ 1`. -/
lemma msc_bounds {E η A₀ : ℝ} (hE : |E| ≤ A₀) (hA : A₀ < 2) (hη : 0 ≤ η) (hη1 : η ≤ 1) (m : ℂ)
    (hm : m = if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) :
    √((4 - A₀ ^ 2) / 64) ≤ m.im ∧ ‖m‖ ≤ 1 := by
  obtain ⟨hroot, hsign, hm0, hpos⟩ := QD.Lib.Semicircle.param_root (lt_of_le_of_lt hE hA) hη true ⟨E, η⟩ m rfl hm
  obtain ⟨hn, -, hlow⟩ := QD.Lib.Semicircle.root_bounds (A := A₀) hroot hE hA
    ((abs_of_nonneg hη).le.trans hη1) hsign hm0
  refine ⟨?_, hn⟩
  have h := Real.sqrt_le_sqrt hlow
  rwa [Real.sqrt_sq (le_of_lt hpos)] at h

/-- `Re Δ ≥ 0`, `Re v_* ≥ c` and `|v_*| ≤ 1` for opposite signs. -/
lemma spec_bounds {E₁ E₂ η c₀ : ℝ} {m₁ m₂ : ℂ} (h1 : c₀ ≤ m₁.im) (h2 : c₀ ≤ m₂.im) (n1 : ‖m₁‖ ≤ 1) (n2 : ‖m₂‖ ≤ 1)
    (hη : 0 ≤ η) :
    0 ≤ (specGap ⟨E₁, η⟩ (conj (⟨E₂, η⟩ : ℂ))).re ∧ c₀ ≤ (vStarPair m₁ (conj m₂)).re ∧
      ‖vStarPair m₁ (conj m₂)‖ ≤ 1 := by
  have hdiv : ∀ w : ℂ, (w / (2 * Complex.I)).re = w.im / 2 := by
    intro w
    rw [mul_comm, ← div_div, Complex.div_ofNat_re, Complex.div_I]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [specGap, hdiv, Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    change 0 ≤ (η + η) / 2
    linarith
  · rw [vStarPair, hdiv, Complex.sub_im, Complex.conj_im, sub_neg_eq_add]
    linarith
  · rw [vStarPair, norm_div, norm_mul, Complex.norm_two, Complex.norm_I, mul_one, div_le_one two_pos]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_conj]
    linarith

/-- The trace multipliers: `Re Δ ≥ 0` controls `τ'` through `Re v`, and the triangle inequality controls `Δ`. -/
lemma trace_bound {z₁ z₂ m₁ m₂ : ℂ} {η κ τ' : ℝ} (hκ : 0 < κ) (hη : 0 ≤ η) (hz1 : z₁.im = η) (hz2 : z₂.im = η)
    (n1 : ‖m₁‖ ≤ 1) (n2 : ‖m₂‖ ≤ 1) (k1 : κ ≤ m₁.im) (k2 : κ ≤ m₂.im) (hτ' : 0 ≤ τ') :
    κ / (κ + 2) * (‖specGap z₁ (conj z₂)‖ + τ') ≤
      ‖specGap z₁ (conj z₂) + τ' * vStarPair m₁ (conj m₂)‖ := by
  set Δ := specGap z₁ (conj z₂) with hΔ
  set v := vStarPair m₁ (conj m₂) with hv
  have hΔre : Δ.re = η := by
    simp [hΔ, specGap, Complex.div_re, Complex.normSq_apply, hz1, hz2]
    ring
  have hvre : v.re = (m₁.im + m₂.im) / 2 := by
    simp [hv, vStarPair, Complex.div_re, Complex.normSq_apply]
    ring
  have hvn : ‖v‖ ≤ 1 := by
    have h := norm_sub_le m₁ (conj m₂)
    rw [Complex.norm_conj] at h
    rw [hv, vStarPair, norm_div, norm_mul, Complex.norm_I, Complex.norm_two, mul_one, div_le_one two_pos]
    linarith
  set N := ‖Δ + (τ' : ℂ) * v‖ with hN
  have h1 : τ' * κ ≤ N := by
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.add_re, Complex.re_ofReal_mul, hΔre]
    have : κ ≤ v.re := by rw [hvre]; linarith
    have := mul_le_mul_of_nonneg_left this hτ'
    linarith
  have h2 : ‖Δ‖ ≤ N + τ' := by
    have h := norm_sub_le (Δ + (τ' : ℂ) * v) ((τ' : ℂ) * v)
    rw [add_sub_cancel_right, norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ'] at h
    have := mul_le_of_le_one_right hτ' hvn
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have := mul_le_mul_of_nonneg_left h2 hκ.le
  nlinarith

end QD.Lib.PairBounds
