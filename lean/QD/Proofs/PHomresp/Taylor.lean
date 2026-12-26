module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Proposition 16.3: mean value and Taylor bounds for derivatives with decay

"Taylor's formula replaces `r∂Ψ̃_r` by the sampled gradient with error at most `P/r` … The latter factor is bounded by
`(P/r)(1 + |x|/r)^{-10}`", and the same for the backward differences of `Ψ̃_{r,i}`.

For `F : E → G` whose derivatives of order `≤ N` are bounded by `P(1 + |y|)^{-10}`, and a directional derivative
`D^n F(y)(v₁, …, vₙ)` (`dd F n v`), between two points `a, b` within distance one of a point `c`:
* `norm_dd_sub_le`: `|D^nF(b)v - D^nF(a)v| ≤ 2^{10} P (1 + |c|)^{-10} |b - a| ∏|vᵢ|` (`n + 1 ≤ N`);
* `norm_dd_taylor_le`: `|D^nF(b)v - D^nF(a)v - D^{n+1}F(a)(b - a, v)| ≤ 2^{10} P (1 + |c|)^{-10} |b - a|² ∏|vᵢ|` (`n + 2 ≤ N`).
-/

@[expose] public section

open scoped ContDiff

namespace QD.PHomresp

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The directional derivative `D^nF(y)(v₁, …, vₙ)`. -/
noncomputable def dd (F : E → G) (n : ℕ) (v : Fin n → E) (y : E) : G :=
  iteratedFDeriv ℝ n F y v

/-- The decay bound of the derivatives of order at most `N`. -/
def DecayBound (N : ℕ) (P : ℝ) (F : E → G) : Prop :=
  ∀ m ≤ N, ∀ y, ‖iteratedFDeriv ℝ m F y‖ ≤ P * (1 + ‖y‖) ^ (-10 : ℤ)

lemma norm_dd_le (F : E → G) (n : ℕ) (v : Fin n → E) (y : E) :
    ‖dd F n v y‖ ≤ ‖iteratedFDeriv ℝ n F y‖ * (∏ i, ‖v i‖) :=
  ContinuousMultilinearMap.le_opNorm _ _

omit [NormedSpace ℝ E] in
lemma prod_norm_cons {n : ℕ} (w : E) (v : Fin n → E) :
    (∏ i, ‖(Fin.cons w v : Fin (n + 1) → E) i‖) = ‖w‖ * ∏ i, ‖v i‖ := by
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

lemma differentiable_dd {N : ℕ} {F : E → G} (hF : ContDiff ℝ N F) {n : ℕ} (hn : n < N) (v : Fin n → E) :
    Differentiable ℝ (dd F n v) := fun y =>
  ((hF.differentiable_iteratedFDeriv (by exact_mod_cast hn)) y).continuousMultilinear_apply_const v

lemma fderiv_dd_apply {N : ℕ} {F : E → G} (hF : ContDiff ℝ N F) {n : ℕ} (hn : n < N) (v : Fin n → E) (y w : E) :
    fderiv ℝ (dd F n v) y w = dd F (n + 1) (Fin.cons w v) y := by
  have hd := (hF.differentiable_iteratedFDeriv (m := n) (by exact_mod_cast hn)) y
  unfold dd
  rw [fderiv_continuousMultilinear_apply_const_apply hd, iteratedFDeriv_succ_apply_left]
  rfl

lemma norm_fderiv_dd_le {N : ℕ} {F : E → G} (hF : ContDiff ℝ N F) {n : ℕ} (hn : n < N) (v : Fin n → E) (y : E) :
    ‖fderiv ℝ (dd F n v) y‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F y‖ * (∏ i, ‖v i‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [fderiv_dd_apply hF hn]
  calc ‖dd F (n + 1) (Fin.cons w v) y‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F y‖ * (∏ i, ‖(Fin.cons w v : Fin (n + 1) → E) i‖) :=
        norm_dd_le _ _ _ _
    _ = ‖iteratedFDeriv ℝ (n + 1) F y‖ * (∏ i, ‖v i‖) * ‖w‖ := by
        rw [prod_norm_cons]
        ring

omit [NormedSpace ℝ E] in
/-- The decay factor at a point within distance one of `c` is at most `2^{10}` times the factor at `c`. -/
lemma decay_le_of_dist {z c : E} (hz : ‖z - c‖ ≤ 1) :
    (1 + ‖z‖) ^ (-10 : ℤ) ≤ 2 ^ 10 * (1 + ‖c‖) ^ (-10 : ℤ) := by
  have hc : 0 ≤ ‖c‖ := norm_nonneg _
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg _
  have hle : 1 + ‖c‖ ≤ 2 * (1 + ‖z‖) := by
    have := norm_sub_norm_le c z
    rw [norm_sub_rev] at this
    linarith
  rw [zpow_neg, zpow_neg, zpow_ofNat, zpow_ofNat]
  have key : (1 + ‖c‖) ^ 10 ≤ 2 ^ 10 * (1 + ‖z‖) ^ 10 := by
    calc (1 + ‖c‖) ^ 10 ≤ (2 * (1 + ‖z‖)) ^ 10 := pow_le_pow_left₀ (by positivity) hle 10
      _ = 2 ^ 10 * (1 + ‖z‖) ^ 10 := by ring
  calc ((1 + ‖z‖) ^ 10)⁻¹ = 2 ^ 10 * (2 ^ 10 * (1 + ‖z‖) ^ 10)⁻¹ := by
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
    _ ≤ 2 ^ 10 * ((1 + ‖c‖) ^ 10)⁻¹ := by gcongr

lemma segment_near {a b c : E} (ha : ‖a - c‖ ≤ 1) (hb : ‖b - c‖ ≤ 1) {z : E} (hz : z ∈ segment ℝ a b) :
    ‖z - c‖ ≤ 1 := by
  have hconv := convex_closedBall c 1
  have hza := hconv.segment_subset (Metric.mem_closedBall.2 (by rwa [dist_eq_norm]))
    (Metric.mem_closedBall.2 (by rwa [dist_eq_norm])) hz
  rwa [Metric.mem_closedBall, dist_eq_norm] at hza

lemma norm_sub_le_of_segment {a b z : E} (hz : z ∈ segment ℝ a b) : ‖z - a‖ ≤ ‖b - a‖ := by
  have h := (convex_closedBall a ‖b - a‖).segment_subset (Metric.mem_closedBall_self (norm_nonneg _))
    (Metric.mem_closedBall.2 (by rw [dist_eq_norm])) hz
  rwa [Metric.mem_closedBall, dist_eq_norm] at h

/-- **Mean value bound** with decay. -/
lemma norm_dd_sub_le {N : ℕ} {P : ℝ} {F : E → G} (hF : ContDiff ℝ N F) (hD : DecayBound N P F) {n : ℕ} (hn : n + 1 ≤ N)
    (v : Fin n → E) {a b c : E} (ha : ‖a - c‖ ≤ 1) (hb : ‖b - c‖ ≤ 1) :
    ‖dd F n v b - dd F n v a‖ ≤ 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * ‖b - a‖ * (∏ i, ‖v i‖) := by
  have hP : 0 ≤ P := by
    have h := hD 0 (Nat.zero_le _) 0
    have : 0 ≤ P * (1 + ‖(0 : E)‖) ^ (-10 : ℤ) := (norm_nonneg _).trans h
    simpa using this
  have hbd : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ (dd F n v) z‖ ≤ 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * (∏ i, ‖v i‖) := by
    intro z hz
    calc ‖fderiv ℝ (dd F n v) z‖ ≤ ‖iteratedFDeriv ℝ (n + 1) F z‖ * (∏ i, ‖v i‖) := norm_fderiv_dd_le hF (by omega) v z
      _ ≤ (P * (2 ^ 10 * (1 + ‖c‖) ^ (-10 : ℤ))) * (∏ i, ‖v i‖) := by
          gcongr
          exact (hD _ hn z).trans (mul_le_mul_of_nonneg_left (decay_le_of_dist (segment_near ha hb hz)) hP)
      _ = 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * (∏ i, ‖v i‖) := by ring
  have h := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (differentiable_dd hF (by omega) v) z) hbd (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  calc ‖dd F n v b - dd F n v a‖ ≤ 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * (∏ i, ‖v i‖) * ‖b - a‖ := h
    _ = _ := by ring

/-- **Taylor bound** with decay. -/
lemma norm_dd_taylor_le {N : ℕ} {P : ℝ} {F : E → G} (hF : ContDiff ℝ N F) (hD : DecayBound N P F) {n : ℕ}
    (hn : n + 2 ≤ N) (v : Fin n → E) {a b c : E} (ha : ‖a - c‖ ≤ 1) (hb : ‖b - c‖ ≤ 1) :
    ‖dd F n v b - dd F n v a - dd F (n + 1) (Fin.cons (b - a) v) a‖ ≤
      2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * ‖b - a‖ ^ 2 * (∏ i, ‖v i‖) := by
  set L := fderiv ℝ (dd F n v) a with hL
  set g : E → G := fun z => dd F n v z - L z with hg
  have hdiff : Differentiable ℝ (dd F n v) := differentiable_dd hF (by omega) v
  have hgd : ∀ z, HasFDerivAt g (fderiv ℝ (dd F n v) z - L) z := fun z =>
    (hdiff z).hasFDerivAt.sub L.hasFDerivAt
  have hbd : ∀ z ∈ segment ℝ a b, ‖fderiv ℝ g z‖ ≤
      (2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * ‖b - a‖ * (∏ i, ‖v i‖)) := by
    intro z hz
    rw [(hgd z).fderiv]
    have hz1 : ‖z - c‖ ≤ 1 := segment_near ha hb hz
    have hza : ‖z - a‖ ≤ ‖b - a‖ := norm_sub_le_of_segment hz
    have hP : 0 ≤ P := by
      have h := hD 0 (Nat.zero_le _) 0
      have : 0 ≤ P * (1 + ‖(0 : E)‖) ^ (-10 : ℤ) := (norm_nonneg _).trans h
      simpa using this
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
    rw [sub_apply, hL, fderiv_dd_apply hF (by omega), fderiv_dd_apply hF (by omega)]
    have h := norm_dd_sub_le hF hD (n := n + 1) (by omega) (Fin.cons w v) ha hz1
    rw [prod_norm_cons] at h
    calc ‖dd F (n + 1) (Fin.cons w v) z - dd F (n + 1) (Fin.cons w v) a‖
        ≤ 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * ‖z - a‖ * (‖w‖ * (∏ i, ‖v i‖)) := h
      _ ≤ 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * ‖b - a‖ * (‖w‖ * (∏ i, ‖v i‖)) := by gcongr
      _ = _ := by ring
  have h := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hgd z).differentiableAt) hbd (left_mem_segment ℝ a b) (right_mem_segment ℝ a b)
  have e : g b - g a = dd F n v b - dd F n v a - dd F (n + 1) (Fin.cons (b - a) v) a := by
    simp only [hg, hL]
    rw [← fderiv_dd_apply hF (by omega), map_sub]
    abel
  rw [← e]
  calc ‖g b - g a‖ ≤ 2 ^ 10 * P * (1 + ‖c‖) ^ (-10 : ℤ) * ‖b - a‖ * (∏ i, ‖v i‖) * ‖b - a‖ := h
    _ = _ := by ring

end QD.PHomresp
