module

public import QD.Lib.HeightLength
public import QD.Lib.MomentKernel
public import QD.Lib.PairBounds
public import QD.Lib.RpowEventually
public import QD.Lib.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 14.19: the reference kernels near a bulk energy and the conditions "`J` large"

proof of Lemma 14.19: "The reference changes by at most `CJ^{-6}` by the inverse identity and the bulk derivative of
`msc`". The derivative bound is used in its integrated form, from the equation `m² + zm + 1 = 0` on the closed upper half-plane.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

open Filter Topology QD.Lib.RpowEventually

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)}

/-- The semicircle value at a parameter of the closed upper half-plane. -/
noncomputable def mscAt (z : ℂ) : ℂ :=
  if z.im = 0 then mscBoundary z.re else scStieltjes z

lemma mscAt_def (z : ℂ) : mscAt z = if z.im = 0 then mscBoundary z.re else scStieltjes z := by
  unfold mscAt
  rfl

lemma mscAt_eq_mval {z : ℂ} (him : 0 ≤ z.im) : mscAt z = QD.Lib.Moment.mval z.re z.im := by
  rw [mscAt, QD.Lib.Moment.mval_eq, Complex.eta]
  split_ifs with h0 h1 h1
  · exact absurd h0 h1.ne'
  · rfl
  · rfl
  · exact absurd (him.eq_or_lt.resolve_right h1).symm h0

/-- The equation and the bulk bounds of `msc`. -/
lemma mscAt_facts {A : ℝ} (hA : A < 2) {z : ℂ} (hre : |z.re| ≤ A) (him : 0 ≤ z.im) (him1 : z.im ≤ 1) :
    mscAt z * mscAt z + z * mscAt z + 1 = 0 ∧ √((4 - A ^ 2) / 64) ≤ (mscAt z).im ∧ ‖mscAt z‖ ≤ 1 := by
  have h := QD.Lib.PairBounds.msc_bounds hre hA him him1 (mscAt z)
    (by rw [mscAt_eq_mval him, QD.Lib.Moment.mval_eq])
  refine ⟨?_, h⟩
  refine (QD.Lib.Semicircle.param_root (E := z.re) (η := z.im) (hre.trans_lt hA) him true z (mscAt z) ?_ ?_).1
  · simp
  · rw [mscAt_eq_mval him, QD.Lib.Moment.mval_eq, Complex.eta]
    simp

/-- The lower bound `c` of `Im msc` on the bulk `|Re z| ≤ A`. -/
noncomputable def mscFloor (A : ℝ) : ℝ :=
  √((4 - A ^ 2) / 64)

lemma mscFloor_pos {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) : 0 < mscFloor A := by
  refine Real.sqrt_pos.2 (div_pos ?_ (by norm_num))
  nlinarith

/-- `msc` is Lipschitz on the bulk of the closed upper half-plane. -/
lemma norm_mscAt_sub {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) {z w : ℂ} (hz : |z.re| ≤ A) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1)
    (hw : |w.re| ≤ A) (hw0 : 0 ≤ w.im) (hw1 : w.im ≤ 1) :
    ‖mscAt z - mscAt w‖ ≤ ‖z - w‖ / (2 * mscFloor A) := by
  obtain ⟨hm, hmim, hm1⟩ := mscAt_facts hA hz hz0 hz1
  obtain ⟨hn, hnim, hn1⟩ := mscAt_facts hA hw hw0 hw1
  have hc := mscFloor_pos hA0 hA
  change mscFloor A ≤ _ at hmim hnim
  set m := mscAt z
  set n := mscAt w
  have hm0 : m ≠ 0 := by
    intro h
    rw [h] at hm
    simp at hm
  have hsum : m + n + z = n - m⁻¹ := by
    field_simp
    linear_combination hm
  have hns : Complex.normSq m ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) hm1
  have him : 2 * mscFloor A ≤ (m + n + z).im := by
    rw [hsum, Complex.sub_im, Complex.inv_im, neg_div, sub_neg_eq_add]
    have : m.im ≤ m.im / Complex.normSq m :=
      le_div_self (hc.le.trans hmim) (Complex.normSq_pos.2 hm0) hns
    linarith
  have hprod : (m - n) * (m + n + z) = -((z - w) * n) := by linear_combination hm - hn
  rw [le_div_iff₀ (by positivity)]
  calc ‖m - n‖ * (2 * mscFloor A) ≤ ‖m - n‖ * ‖m + n + z‖ :=
        mul_le_mul_of_nonneg_left (him.trans (Complex.im_le_norm _)) (norm_nonneg _)
    _ = ‖z - w‖ * ‖n‖ := by rw [← norm_mul, hprod, norm_neg, norm_mul]
    _ ≤ ‖z - w‖ := mul_le_of_le_one_right (norm_nonneg _) hn1

/-- The conjugate reference `K_s(z, z̄)`. -/
noncomputable def refK (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) : Matrix Λ Λ ℂ :=
  walkKernel S s (mscAt z) (conj (mscAt z))

lemma refK_def (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) : refK S s z = walkKernel S s (mscAt z) (conj (mscAt z)) := by
  unfold refK
  rfl

lemma walkLambda_conj_self (m : ℂ) : walkLambda m (conj m) = (((‖m‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
  rw [walkLambda, Complex.mul_conj', Complex.ofReal_inv, Complex.ofReal_pow]

lemma abs_inv_sq_sub_le {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) {z w : ℂ} (hz : |z.re| ≤ A) (hz0 : 0 ≤ z.im)
    (hz1 : z.im ≤ 1) (hw : |w.re| ≤ A) (hw0 : 0 ≤ w.im) (hw1 : w.im ≤ 1) :
    |(‖mscAt w‖ ^ 2)⁻¹ - (‖mscAt z‖ ^ 2)⁻¹| ≤ ‖z - w‖ / mscFloor A ^ 5 := by
  obtain ⟨-, hmim, hm1⟩ := mscAt_facts hA hz hz0 hz1
  obtain ⟨-, hnim, hn1⟩ := mscAt_facts hA hw hw0 hw1
  have hc := mscFloor_pos hA0 hA
  have hlip := norm_mscAt_sub hA0 hA hz hz0 hz1 hw hw0 hw1
  have hm : mscFloor A ≤ ‖mscAt z‖ := hmim.trans (Complex.im_le_norm _)
  have hn : mscFloor A ≤ ‖mscAt w‖ := hnim.trans (Complex.im_le_norm _)
  set a := ‖mscAt z‖ with ha
  set b := ‖mscAt w‖ with hb
  have ha0 : 0 < a := hc.trans_le hm
  have hb0 : 0 < b := hc.trans_le hn
  have hab : |a - b| ≤ ‖z - w‖ / (2 * mscFloor A) := (abs_norm_sub_norm_le _ _).trans hlip
  have hnum : |a ^ 2 - b ^ 2| ≤ ‖z - w‖ / mscFloor A := by
    have e : a ^ 2 - b ^ 2 = (a - b) * (a + b) := by ring
    have h2 : |a + b| ≤ 2 := by
      rw [abs_of_nonneg (by positivity)]
      linarith
    rw [e, abs_mul]
    refine (mul_le_mul hab h2 (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have hden : mscFloor A ^ 4 ≤ b ^ 2 * a ^ 2 := by
    have e : mscFloor A ^ 4 = mscFloor A ^ 2 * mscFloor A ^ 2 := by ring
    rw [e]
    exact mul_le_mul (pow_le_pow_left₀ hc.le hn 2) (pow_le_pow_left₀ hc.le hm 2) (sq_nonneg _) (sq_nonneg _)
  rw [inv_sub_inv (pow_pos hb0 2).ne' (pow_pos ha0 2).ne', abs_div,
    abs_of_pos (mul_pos (pow_pos hb0 2) (pow_pos ha0 2))]
  refine (div_le_div₀ (by positivity) hnum (pow_pos hc 4) hden).trans_eq ?_
  field_simp

/-- **The change of the reference** (proof of Lemma 14.19):
`‖K_s(z, z̄) - K_s(w, w̄)‖ ≤ C τ^{-2}|z - w|`. -/
lemma norm_refK_sub {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) {z w : ℂ} (hz : |z.re| ≤ A) (hz0 : 0 ≤ z.im) (hz1 : z.im ≤ 1)
    (hw : |w.re| ≤ A) (hw0 : 0 ≤ w.im) (hw1 : w.im ≤ 1) {c : Cond} (hc : ∀ x j, 0 ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    ‖refK (walkMatrix c Λ) s z - refK (walkMatrix c Λ) s w‖ ≤
      (1 - s)⁻¹ ^ 2 * (‖z - w‖ / mscFloor A ^ 5) := by
  have hτ : 0 < 1 - s := by linarith
  have key : ∀ v : ℂ, |v.re| ≤ A → 0 ≤ v.im → v.im ≤ 1 →
      IsUnit (walkLambda (mscAt v) (conj (mscAt v)) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ)) ∧
        ‖refK (walkMatrix c Λ) s v‖ ≤ (1 - s)⁻¹ := by
    intro v hv hv0 hv1
    have h := QD.Lib.Moment.walkKernel_norm_le (Λ := Λ) hv hA hv0 hv1 hc hdeg hs0 (t := s) (by linarith)
    rw [← mscAt_eq_mval hv0, QD.Lib.HeightLength.heightLength_sq (by linarith)] at h
    exact ⟨h.1, h.2.trans (inv_anti₀ hτ (by linarith))⟩
  obtain ⟨hUz, hKz⟩ := key z hz hz0 hz1
  obtain ⟨hUw, hKw⟩ := key w hw hw0 hw1
  have hsub : (walkLambda (mscAt w) (conj (mscAt w)) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ)) -
      (walkLambda (mscAt z) (conj (mscAt z)) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx (walkMatrix c Λ)) =
        (walkLambda (mscAt w) (conj (mscAt w)) - walkLambda (mscAt z) (conj (mscAt z))) • 1 := by
    rw [sub_smul]
    abel
  have hid : refK (walkMatrix c Λ) s z - refK (walkMatrix c Λ) s w =
      (walkLambda (mscAt w) (conj (mscAt w)) - walkLambda (mscAt z) (conj (mscAt z))) •
        (refK (walkMatrix c Λ) s z * refK (walkMatrix c Λ) s w) := by
    unfold refK walkKernel
    rw [Matrix.inv_sub_inv (iff_of_true hUz hUw), hsub, Matrix.mul_smul, mul_one, Matrix.smul_mul]
  have hlam : ‖walkLambda (mscAt w) (conj (mscAt w)) - walkLambda (mscAt z) (conj (mscAt z))‖ ≤
      ‖z - w‖ / mscFloor A ^ 5 := by
    rw [walkLambda_conj_self, walkLambda_conj_self, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_inv_sq_sub_le hA0 hA hz hz0 hz1 hw hw0 hw1
  have hc5 := pow_pos (mscFloor_pos hA0 hA) 5
  rw [hid, norm_smul, mul_comm ((1 - s)⁻¹ ^ 2), pow_two (1 - s)⁻¹]
  exact mul_le_mul hlam ((norm_mul_le _ _).trans (mul_le_mul hKz hKw (norm_nonneg _) (inv_nonneg.2 hτ.le)))
    (norm_nonneg _) (by positivity)

/-! ### Conditions "`J` large" -/

lemma eventually_mul_rpow_mul_exp_le (C k : ℝ) {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ J : ℝ in atTop, C * J ^ k * Real.exp (-c * J ^ α) ≤ 1 := by
  have h := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k / α) c hc).comp (tendsto_rpow_atTop hα)).const_mul C
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop 0, h.eventually_le_const (u := 1) one_pos] with J hJ h1
  have e : (J ^ α) ^ (k / α) = J ^ k := by
    rw [← Real.rpow_mul hJ.le, mul_div_cancel₀ k hα.ne']
  simp only [Function.comp_apply] at h1
  rwa [e, ← mul_assoc] at h1

/-- The repeated inverse bound of Lemma 14.2 stays below `J^{0.001}` (proof of Lemma 14.19, "Lemma 14.2 applies at the old
parameter"). -/
lemma eventually_endnorm (C₁ : ℝ) {B γ : ℝ} (hB : 0 ≤ B) (hγ0 : 0 ≤ γ) (hγ : γ ≤ 1 / 10000) :
    ∀ᶠ J : ℝ in atTop, ∀ n : ℕ, (n : ℝ) ≤ J ^ (B ^ 3) →
      1 + (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) * (C₁ * J ^ γ) ^ 2 < J ^ (0.001 : ℝ) := by
  set K : ℝ := 4 + 3 * B ^ 3 / Real.log 2 * 10000 with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hD : 0 ≤ 3 * B ^ 3 / Real.log 2 := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hB 3)) hlog2.le
  have hK0 : 0 ≤ K := by
    rw [hK]
    positivity
  have hexp : 0.0001 + 2 * γ < (0.001 : ℝ) := by
    norm_num
    linarith
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_const_mul_rpow_lt_mul_rpow (1 + K * C₁ ^ 2) hexp one_pos] with J hJ hlt n hn
  have hJ0 : 0 < J := zero_lt_one.trans_le hJ
  have hpow : 1 ≤ J ^ (B ^ 3) := Real.one_le_rpow hJ (pow_nonneg hB 3)
  have hlog : Real.logb 2 ((n : ℝ) + 1) ≤ 1 + B ^ 3 * (Real.log J / Real.log 2) := by
    refine (Real.logb_le_logb_of_le one_lt_two (by positivity)
      (show (n : ℝ) + 1 ≤ 2 * J ^ (B ^ 3) by linarith)).trans_eq ?_
    rw [Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two,
      Real.logb_rpow_eq_mul_logb_of_pos hJ0, Real.log_div_log]
  have hJe : 1 ≤ J ^ (0.0001 : ℝ) := Real.one_le_rpow hJ (by norm_num)
  have hL : Real.log J ≤ 10000 * J ^ (0.0001 : ℝ) := by
    refine (Real.log_le_rpow_div hJ0.le (ε := 0.0001) (by norm_num)).trans_eq ?_
    ring
  have hceil : (⌈3 * Real.logb 2 ((n : ℝ) + 1)⌉ : ℝ) ≤ K * J ^ (0.0001 : ℝ) := by
    have h1 := Int.ceil_lt_add_one (3 * Real.logb 2 ((n : ℝ) + 1))
    have e : 3 * B ^ 3 / Real.log 2 * Real.log J = 3 * (B ^ 3 * (Real.log J / Real.log 2)) := by ring
    have h2 := mul_le_mul_of_nonneg_left hL hD
    rw [hK]
    nlinarith
  have hsq : (C₁ * J ^ γ) ^ 2 = C₁ ^ 2 * J ^ (2 * γ) := by
    rw [mul_pow, ← Real.rpow_natCast (J ^ γ), ← Real.rpow_mul hJ0.le, mul_comm γ]
    norm_num
  have h1 : 1 ≤ J ^ (0.0001 + 2 * γ) := Real.one_le_rpow hJ (by norm_num; linarith)
  refine lt_of_le_of_lt ?_ (hlt.trans_eq (one_mul _))
  have h2 := mul_le_mul_of_nonneg_right hceil (sq_nonneg (C₁ * J ^ γ))
  have e : K * J ^ (0.0001 : ℝ) * (C₁ * J ^ γ) ^ 2 = K * C₁ ^ 2 * J ^ (0.0001 + 2 * γ) := by
    rw [hsq, Real.rpow_add hJ0]
    ring
  nlinarith

end QD.M9Change
