module

public import QD.Proofs.Initial.Entry
public import QD.Proofs.Initial.NearInt
public import Mathlib.Analysis.Real.Sqrt

/-!
# Proposition 10.3, Step 1: the near interval

"Fix `s, x, y` and let `ℓ = |x-y|_∞ < C_pr q² h`. At an earlier time `u` of length `h' = h(u)`, Lemma 10.11 and the row
and column estimates from (10.5) give `|(Z_u S X⁺_u + K⁺_u S Z_u)_{xy}| ≤ o_M(1) h'`. We also have the upper bound
`C_q (h')² f_{h'}(x,y)` by (10.10) and (10.6). … Subtracting `∂_u K⁺_u = K⁺_u S K⁺_u` in (10.25),
with `Z₀ = 0`, yields `|Z_s(x,y)| = o_M(1) f_h(x,y)`."

The first bound is Cauchy–Schwarz through the walk (`sum_walk_cs`); the second is `norm_mul_walk_mul_le`. The integral of the
smaller of the two is split at the time `c` where `h(c) = (1+ℓ)/a` (`integral_split_le`), and `(1+ℓ)^{-1} ≤ (1+q)^q f_h(x,y)`
in the near interval.
-/

@[expose] public section

namespace QD.Initial

open QD.Lib.BlockRun MeasureTheory Set
open scoped Matrix

variable {Λ : Finset (Fin 3 → ℤ)}

/-- Cauchy–Schwarz through a doubly stochastic walk: `∑_{w,v} |a_w| S_{wv} |b_v| ≤ ‖a‖₂ ‖b‖₂`. -/
lemma sum_walk_cs (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v) (hS1 : ∀ w, ∑ v, S w v = 1)
    (hSsym : ∀ w v, S w v = S v w) (a b : Λ → ℂ) :
    ∑ w, ‖a w‖ * ∑ v, S w v * ‖b v‖ ≤ √(∑ w, ‖a w‖ ^ 2) * √(∑ v, ‖b v‖ ^ 2) := by
  have e1 : ∑ w, ‖a w‖ * ∑ v, S w v * ‖b v‖ =
      ∑ p : Λ × Λ, (√(S p.1 p.2) * ‖a p.1‖) * (√(S p.1 p.2) * ‖b p.2‖) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    have := Real.mul_self_sqrt (hS0 w v)
    linear_combination (‖a w‖ * ‖b v‖) * this.symm
  have e2 : ∑ p : Λ × Λ, (√(S p.1 p.2) * ‖a p.1‖) ^ 2 = ∑ w, ‖a w‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [mul_pow, Real.sq_sqrt (hS0 _ _)]
    rw [← Finset.sum_mul, hS1, one_mul]
  have e3 : ∑ p : Λ × Λ, (√(S p.1 p.2) * ‖b p.2‖) ^ 2 = ∑ v, ‖b v‖ ^ 2 := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [mul_pow, Real.sq_sqrt (hS0 _ _)]
    rw [← Finset.sum_mul]
    have : ∑ w, S w v = 1 := by
      rw [← hS1 v]
      exact Finset.sum_congr rfl fun w _ => hSsym w v
    rw [this, one_mul]
  rw [e1, ← e2, ← e3]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

/-- `|(A S B)_{xy}| ≤ ‖A_{x·}‖₂ ‖B_{·y}‖₂` through a doubly stochastic walk. -/
lemma norm_mul_walk_mul_le_rows (A B : Matrix Λ Λ ℂ) (S : Matrix Λ Λ ℝ) (hS0 : ∀ w v, 0 ≤ S w v)
    (hS1 : ∀ w, ∑ v, S w v = 1) (hSsym : ∀ w v, S w v = S v w) (x y : Λ) :
    ‖(A * cplx S * B) x y‖ ≤ √(∑ w, ‖A x w‖ ^ 2) * √(∑ v, ‖B v y‖ ^ 2) :=
  (norm_mul_cplx_mul_le A B S hS0 x y).trans (sum_walk_cs S hS0 hS1 hSsym (fun w => A x w) (fun v => B v y))

/-- The split integral: if `‖F u‖ ≤ A₁ h(u)` and `‖F u‖ ≤ A₂ h(u)^{q+2}` on `[0, s]`, then for every `H₀ > 0`,
`‖∫₀ˢ F‖ ≤ A₂ (2/q) H₀^q + 2A₁/H₀` (split where `h = H₀`). -/
lemma integral_split_le {η s q A₁ A₂ H₀ : ℝ} (hs0 : 0 ≤ s) (hs : 0 < 1 - s + η) (hq : 0 < q) (hA₁ : 0 ≤ A₁)
    (hA₂ : 0 ≤ A₂) (hH₀ : 0 < H₀) (F : ℝ → ℂ) (hF : IntervalIntegrable F volume 0 s)
    (hF1 : ∀ u ∈ Icc 0 s, ‖F u‖ ≤ A₁ * heightLength (1 - u) η)
    (hF2 : ∀ u ∈ Icc 0 s, ‖F u‖ ≤ A₂ * (1 - u + η) ^ (-((q + 2) / 2))) :
    ‖∫ u in (0 : ℝ)..s, F u‖ ≤ A₂ * (2 / q * H₀ ^ q) + 2 * A₁ / H₀ := by
  set u₀ := 1 + η - (H₀ ^ 2)⁻¹ with hu₀
  have hH2 : (0 : ℝ) < (H₀ ^ 2)⁻¹ := inv_pos.2 (pow_pos hH₀ 2)
  have hsq : √((H₀ ^ 2)⁻¹) = H₀⁻¹ := by rw [Real.sqrt_inv, Real.sqrt_sq hH₀.le]
  have hpw : ((H₀ ^ 2)⁻¹) ^ (-(q / 2)) = H₀ ^ q := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg_one, ← Real.rpow_mul hH₀.le, ← Real.rpow_mul hH₀.le]
    congr 1
    push_cast
    ring
  -- the two pieces on `[c, d]`
  have piece1 : ∀ c d, 0 ≤ c → c ≤ d → d ≤ s → ‖∫ u in c..d, F u‖ ≤ A₁ * (2 * √(1 - c + η)) := by
    intro c d hc hcd hds
    have hd : 0 < 1 - d + η := by linarith
    obtain ⟨hi, hle⟩ := integral_heightLength_le hcd hd
    have hFcd : IntervalIntegrable F volume c d := hF.mono_set (by
      rw [uIcc_of_le hs0, uIcc_of_le hcd]; exact Icc_subset_Icc hc hds)
    refine (intervalIntegral.norm_integral_le_of_norm_le hcd
      (Filter.Eventually.of_forall fun u hu => hF1 u ⟨hc.trans hu.1.le, hu.2.trans hds⟩) (hi.const_mul A₁)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle hA₁
  have piece2 : ∀ c, 0 ≤ c → c ≤ s → ‖∫ u in (0 : ℝ)..c, F u‖ ≤ A₂ * (2 / q * (1 - c + η) ^ (-(q / 2))) := by
    intro c hc hcs
    have hcb : 0 < 1 - c + η := by linarith
    obtain ⟨hi, hle⟩ := integral_pow_base_le hq hc hcb
    refine (intervalIntegral.norm_integral_le_of_norm_le hc
      (Filter.Eventually.of_forall fun u hu => hF2 u ⟨hu.1.le, hu.2.trans hcs⟩) (hi.const_mul A₂)).trans ?_
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left hle hA₂
  have hT1 : 0 ≤ A₂ * (2 / q * H₀ ^ q) := mul_nonneg hA₂ (mul_nonneg (by positivity) (by positivity))
  have hT2 : 0 ≤ 2 * A₁ / H₀ := by positivity
  rcases le_or_gt u₀ 0 with h0 | h0
  · -- `h(0) ≥ H₀`: only the first bound
    have h1 := piece1 0 s le_rfl hs0 le_rfl
    have h2 : √(1 - 0 + η) ≤ H₀⁻¹ := by
      rw [← hsq]
      exact Real.sqrt_le_sqrt (by linarith)
    have : A₁ * (2 * √(1 - 0 + η)) ≤ 2 * A₁ / H₀ := by
      rw [div_eq_mul_inv]
      nlinarith
    exact h1.trans (this.trans (le_add_of_nonneg_left hT1))
  rcases le_or_gt s u₀ with h1 | h1
  · -- `h(s) ≤ H₀`: only the second bound
    have h2 := piece2 s hs0 le_rfl
    have h3 : (1 - s + η) ^ (-(q / 2)) ≤ H₀ ^ q := by
      rw [← hpw]
      exact Real.rpow_le_rpow_of_nonpos hH2 (by linarith) (by linarith)
    have : A₂ * (2 / q * (1 - s + η) ^ (-(q / 2))) ≤ A₂ * (2 / q * H₀ ^ q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity)) hA₂
    linarith
  · -- split at `u₀`, where `1 - u₀ + η = H₀^{-2}`
    have hb : 1 - u₀ + η = (H₀ ^ 2)⁻¹ := by rw [hu₀]; ring
    have hFa : IntervalIntegrable F volume 0 u₀ := hF.mono_set (by
      rw [uIcc_of_le hs0, uIcc_of_le h0.le]; exact Icc_subset_Icc le_rfl h1.le)
    have hFb : IntervalIntegrable F volume u₀ s := hF.mono_set (by
      rw [uIcc_of_le hs0, uIcc_of_le h1.le]; exact Icc_subset_Icc h0.le le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals hFa hFb]
    have h2 := piece2 u₀ h0.le h1.le
    have h3 := piece1 u₀ s h0.le h1.le le_rfl
    rw [hb, hpw] at h2
    rw [hb, hsq] at h3
    refine (norm_add_le _ _).trans ?_
    have : A₁ * (2 * H₀⁻¹) = 2 * A₁ / H₀ := by ring
    linarith

/-- The profile is at most `(1+ℓ)^{-1} (C_pr q h/ℓ)^q` for `ℓ > 0`. -/
lemma sqProfile_le_pow {Cpr q h : ℝ} (hCpr : 0 < Cpr) (hq : 0 ≤ q) (hh : 0 < h) (x y : Fin 3 → ℤ)
    (hl : 0 < (supDist x y : ℝ)) :
    M6.sqProfile Cpr q h x y ≤ (1 + (supDist x y : ℝ))⁻¹ * ((Cpr * q * h / supDist x y) ^ q) := by
  unfold M6.sqProfile
  set l := (supDist x y : ℝ)
  have hden : 0 < Cpr * q * h ∨ q = 0 := by
    rcases hq.lt_or_eq with h1 | h1
    · exact Or.inl (by positivity)
    · exact Or.inr h1.symm
  rcases hden with hd | hd
  · refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (by positivity))
    have ht : 0 < l / (Cpr * q * h) := div_pos hl hd
    calc (1 + l / (Cpr * q * h)) ^ (-q) ≤ (l / (Cpr * q * h)) ^ (-q) :=
          Real.rpow_le_rpow_of_nonpos ht (by linarith) (by linarith)
      _ = (Cpr * q * h / l) ^ q := by rw [Real.rpow_neg ht.le, ← Real.inv_rpow ht.le, inv_div]
  · subst hd
    simp

/-- In the near interval `(1+ℓ)^{-1} ≤ (1+q)^q f_h(x,y)`. -/
lemma inv_le_of_near {Cpr q h : ℝ} (hCpr : 0 < Cpr) (hq : 0 < q) (hh : 0 < h) (x y : Fin 3 → ℤ)
    (hnear : (supDist x y : ℝ) < Cpr * q ^ 2 * h) :
    (1 + (supDist x y : ℝ))⁻¹ ≤ (1 + q) ^ q * M6.sqProfile Cpr q h x y := by
  unfold M6.sqProfile
  set l := (supDist x y : ℝ)
  have hl : 0 ≤ l := Nat.cast_nonneg _
  have hd : 0 < Cpr * q * h := by positivity
  have hr : l / (Cpr * q * h) ≤ q := by
    rw [div_le_iff₀ hd]
    nlinarith
  have hb : 0 < 1 + l / (Cpr * q * h) := by positivity
  have h1 : (1 + q) ^ (-q) ≤ (1 + l / (Cpr * q * h)) ^ (-q) :=
    Real.rpow_le_rpow_of_nonpos hb (by linarith) (by linarith)
  have h2 : (1 + q) ^ q * (1 + q) ^ (-q) = 1 := by
    rw [← Real.rpow_add (by linarith), add_neg_cancel, Real.rpow_zero]
  have h3 : 0 < (1 + q) ^ q := by positivity
  have h4 : 0 < (1 + l)⁻¹ := inv_pos.2 (by linarith)
  calc (1 + l)⁻¹ = (1 + l)⁻¹ * ((1 + q) ^ q * (1 + q) ^ (-q)) := by rw [h2, mul_one]
    _ ≤ (1 + l)⁻¹ * ((1 + q) ^ q * (1 + l / (Cpr * q * h)) ^ (-q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 h3.le) h4.le
    _ = (1 + q) ^ q * ((1 + l)⁻¹ * (1 + l / (Cpr * q * h)) ^ (-q)) := by ring

end QD.Initial
