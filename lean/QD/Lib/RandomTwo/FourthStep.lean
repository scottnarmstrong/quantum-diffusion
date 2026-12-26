module

public import QD.Lib.RandomTwo.Weight
public import QD.Lib.RandomTwo.Partition
public import QD.Lib.RandomTwo.PosMeasure
public import QD.Lib.RandomTwo.CharEstimate

/-!
# Step 1 of clause (iii): the fourth-moment bound for the fixed cutoff `F₀`

proof of Theorem 1: on the event where the estimates of Proposition 3.8 (with `χ = θ`, `l = 0`,
width `δ₀`) hold at every integer `n ≥ n_*`, "for `|y| ≤ n` and `|t| ≤ 1` the first estimate of the proposition gives
`∑_x |x|⁴ ‖P_x e^{-in²tH}θ((H-E_k)/δ₀)w‖² = n⁴ Z_H ∫|x|⁴ π_t(dx) ≤ C_M n⁴`. By the triangle inequality in the norm with the
weight `|x|²`, over the finitely many terms of `F₀`, the same bound holds for `F₀(H)` with `C_M` multiplied by `|K|²` …
Given `y` and `s`, we use these bounds for the least integer `n` that is at least `max{1, n_*, |y|, |s|^{1/2}}` and for
`t = s/n²`." (The proof below takes a slightly larger integer `n` and the weight `|x|²` in place of `1 + |x|²`; only
`|x|⁴` moments are used later.) This file is deterministic: one sample, the event as hypothesis `hgood`.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral

namespace QD.Lib.RandomTwo

open QD.Lib.PosMeasureSum

variable {M : ℕ}

theorem calc_finsetSum (hAlg : BorelCalculusAlgebra.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hm : ∀ i, Measurable (f i)) (hb : ∀ i, ∃ C : ℝ, ∀ x, ‖f i x‖ ≤ C) :
    Φ (∑ i ∈ s, f i) = ∑ i ∈ s, Φ (f i) := by
  classical
  have hA := hAlg (Hil M) T Φ hΦ
  choose C hC using hb
  induction s using Finset.induction_on with
  | empty =>
    have h0 := (hA.2 0 0 measurable_const ⟨0, fun _ => by simp⟩ measurable_const ⟨0, fun _ => by simp⟩).2.1 0
    rw [zero_smul, zero_smul] at h0
    rw [Finset.sum_empty, Finset.sum_empty, h0]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]
    refine (hA.2 (f i) (∑ j ∈ s, f j) (hm i) ⟨C i, hC i⟩ (by simpa only [← Finset.sum_apply] using Finset.measurable_sum s fun j _ => hm j)
      ⟨∑ j ∈ s, C j, fun x => ?_⟩ ).1
    rw [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hC j x)

theorem measurable_filterFn {χ : ℝ → ℝ} (hχ : Continuous χ) (E δ : ℝ) : Measurable (filterFn χ E δ) :=
  (Complex.continuous_ofReal.comp (hχ.comp (by fun_prop))).measurable

theorem norm_filterFn_le (E δ s : ℝ) : ‖filterFn theta E δ s‖ ≤ 1 := by
  rw [filterFn, Complex.norm_real, Real.norm_eq_abs]
  exact abs_theta_le _

/-- One filter: from `Z_H > 0` and `∫|x|⁴ dπ_t ≤ C`, the truncated weighted norms of `e^{-in²tH}θ((H-E)/δ)u` are `≤ n²√C`. -/
theorem norm_wOp_filter_le (hAlg : BorelCalculusAlgebra.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {E δ t C : ℝ} (hC : 0 ≤ C) {n : ℕ} (hn : 0 < n)
    {u : Hil M} (hu : ‖u‖ = 1) (hZ : 0 < filterMass Φ theta E δ u)
    (h4 : ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw Φ theta E δ n t u) ≤ ENNReal.ofReal C)
    {L : ℝ} (hL : 0 < L) :
    ‖wOp M L (evol Φ ((n : ℝ) ^ 2 * t) (Φ (filterFn theta E δ) u))‖ ≤ (n : ℝ) ^ 2 * Real.sqrt C := by
  set v := filteredState Φ theta E δ n t u
  have hv : v = evol Φ ((n : ℝ) ^ 2 * t) (Φ (filterFn theta E δ) u) := rfl
  rw [← hv]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  set Z := filterMass Φ theta E δ u
  have hZ1 : Z ≤ 1 := by
    have h := (Φ (filterFn theta E δ)).le_opNorm u
    rw [hu, mul_one] at h
    have h' := h.trans (norm_calc_le hAlg hΦ (measurable_filterFn contDiff_theta.continuous E δ) (norm_filterFn_le E δ))
    change ‖Φ (filterFn theta E δ) u‖ ^ 2 ≤ 1
    nlinarith [norm_nonneg (Φ (filterFn theta E δ) u)]
  set I := ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂posMeasure M v n
  have hI : I ≤ ENNReal.ofReal C := by
    have h0 : ENNReal.ofReal Z ≠ 0 := by rwa [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    have h4' : (ENNReal.ofReal Z)⁻¹ * I ≤ ENNReal.ofReal C := by
      rw [positionLaw, lintegral_smul_measure] at h4
      exact h4
    calc I = ENNReal.ofReal Z * ((ENNReal.ofReal Z)⁻¹ * I) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel h0 ENNReal.ofReal_ne_top, one_mul]
      _ ≤ 1 * ENNReal.ofReal C := by
          gcongr
          exact ENNReal.ofReal_le_one.2 hZ1
      _ = ENNReal.ofReal C := one_mul _
  refine norm_wOp_le_of_lintegral (by positivity) ?_ hL
  have e : ∀ x : Site, ENNReal.ofReal (Site.norm x ^ 4 * ‖siteProjection M x v‖ ^ 2) =
      ENNReal.ofReal ((n : ℝ) ^ 4) * (ENNReal.ofReal (‖siteProjection M x v‖ ^ 2) *
        ENNReal.ofReal (‖((n : ℝ))⁻¹ • Site.toE x‖ ^ 4)) := by
    intro x
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), norm_smul, Real.norm_eq_abs,
      abs_inv, Nat.abs_cast, ← Site.norm]
    congr 1
    field_simp
  simp_rw [e]
  rw [ENNReal.tsum_mul_left, ← lintegral_posMeasure v n (fun x => ENNReal.ofReal (‖x‖ ^ 4))]
  calc ENNReal.ofReal ((n : ℝ) ^ 4) * I ≤ ENNReal.ofReal ((n : ℝ) ^ 4) * ENNReal.ofReal C := by gcongr
    _ = ENNReal.ofReal (((n : ℝ) ^ 2 * Real.sqrt C) ^ 2) := by
        rw [← ENNReal.ofReal_mul (by positivity), mul_pow, Real.sq_sqrt hC]
        ring_nf

theorem isLocalPreparation_of_site {y : Site} {v : Hil M} (hw : siteProjection M y v ≠ 0) :
    IsLocalPreparation M 0 y (((‖siteProjection M y v‖⁻¹ : ℝ) : ℂ) • siteProjection M y v) := by
  have hc : 0 < ‖siteProjection M y v‖ := norm_pos_iff.2 hw
  refine ⟨?_, fun a ha => ?_⟩
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hc.ne']
  · rw [lp.coeFn_smul, Pi.smul_apply, siteProjection_apply] at ha
    split_ifs at ha with h
    · rw [h, sub_self]
      simp [Site.norm1]
    · simp at ha

theorem sq_le_of_ceil {n₀ : ℕ} {y : Site} {s : ℝ} :
    (((n₀ + (⌈Site.norm y⌉₊ + ⌈Real.sqrt |s|⌉₊ + 1) : ℕ) : ℝ)) ^ 2 ≤
      2 * ((n₀ : ℝ) + 3) ^ 2 * (1 + Site.norm y) ^ 2 * (1 + |s|) := by
  have hy := site_norm_nonneg y
  have hs := Real.sqrt_nonneg |s|
  have h1 := Nat.ceil_lt_add_one hy
  have h2 := Nat.ceil_lt_add_one hs
  have hss : Real.sqrt |s| ^ 2 = |s| := Real.sq_sqrt (abs_nonneg s)
  set n : ℝ := (((n₀ + (⌈Site.norm y⌉₊ + ⌈Real.sqrt |s|⌉₊ + 1) : ℕ) : ℝ))
  have hn : n ≤ ((n₀ : ℝ) + 3) * (1 + Site.norm y) * (1 + Real.sqrt |s|) := by
    have : n ≤ (n₀ : ℝ) + 3 + Site.norm y + Real.sqrt |s| := by
      simp only [n]
      push_cast
      linarith
    have hn0 : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    nlinarith [mul_nonneg hy hs, mul_nonneg (mul_nonneg hn0 hy) hs, mul_nonneg hn0 hy, mul_nonneg hn0 hs]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h3 : (1 + Real.sqrt |s|) ^ 2 ≤ 2 * (1 + |s|) := by nlinarith [sq_nonneg (Real.sqrt |s| - 1)]
  calc n ^ 2 ≤ (((n₀ : ℝ) + 3) * (1 + Site.norm y) * (1 + Real.sqrt |s|)) ^ 2 := pow_le_pow_left₀ hn0 hn 2
    _ = ((n₀ : ℝ) + 3) ^ 2 * (1 + Site.norm y) ^ 2 * (1 + Real.sqrt |s|) ^ 2 := by ring
    _ ≤ ((n₀ : ℝ) + 3) ^ 2 * (1 + Site.norm y) ^ 2 * (2 * (1 + |s|)) := by gcongr
    _ = 2 * ((n₀ : ℝ) + 3) ^ 2 * (1 + Site.norm y) ^ 2 * (1 + |s|) := by ring

/-- **Step 1** (proof of Theorem 1), deterministic form: if the first estimate of Proposition 3.8 holds at every integer
`n ≥ n₀`
for the filters `θ((H - E_k)/δ)`, then `‖wOp L e^{-isH}F₀(H)P_y v‖ ≤ K(1+|y|)²(1+|s|)‖P_y v‖`. -/
theorem fourth_step (hAlg : BorelCalculusAlgebra.Stmt) {T : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {a δ : ℝ} (N : ℕ) {C : ℝ} (hC : 0 ≤ C) (n₀ : ℕ)
    (hgood : ∀ n : ℕ, n₀ ≤ n → ∀ k ∈ Finset.range (N + 1), ∀ y : Site, Site.norm y ≤ n → ∀ t : ℝ, |t| ≤ 1 →
      ∀ u : Hil M, IsLocalPreparation M 0 y u → 0 < filterMass Φ theta (energy a δ k) δ u ∧
        ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw Φ theta (energy a δ k) δ n t u) ≤ ENNReal.ofReal C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 0 < L → ∀ (s : ℝ) (y : Site) (v : Hil M),
      ‖wOp M L (evol Φ s (Φ (fun x => (cutF0 a δ N x : ℂ)) (siteProjection M y v)))‖ ≤
        K * (1 + Site.norm y) ^ 2 * (1 + |s|) * ‖siteProjection M y v‖ := by
  refine ⟨(N + 1) * Real.sqrt C * (2 * ((n₀ : ℝ) + 3) ^ 2), by positivity, fun L hL s y v => ?_⟩
  set w := siteProjection M y v
  by_cases hw : w = 0
  · rw [hw]
    simp
  have hc : 0 < ‖w‖ := norm_pos_iff.2 hw
  set u : Hil M := ((‖w‖⁻¹ : ℝ) : ℂ) • w
  have hu := isLocalPreparation_of_site hw
  have hwu : w = ((‖w‖ : ℝ) : ℂ) • u := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hc.ne', Complex.ofReal_one, one_smul]
  set n : ℕ := n₀ + (⌈Site.norm y⌉₊ + ⌈Real.sqrt |s|⌉₊ + 1)
  have hn1 : n₀ ≤ n := Nat.le_add_right _ _
  have hnpos : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hnpos
  have hny : Site.norm y ≤ n := by
    have := Nat.le_ceil (Site.norm y)
    have h' : (⌈Site.norm y⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈Site.norm y⌉₊ ≤ n)
    linarith
  have hns : |s| ≤ (n : ℝ) ^ 2 := by
    have := Nat.le_ceil (Real.sqrt |s|)
    have h' : (⌈Real.sqrt |s|⌉₊ : ℝ) ≤ n := by exact_mod_cast (by omega : ⌈Real.sqrt |s|⌉₊ ≤ n)
    rw [← Real.sq_sqrt (abs_nonneg s)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  set t := s / (n : ℝ) ^ 2
  have ht : |t| ≤ 1 := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) ^ 2), div_le_one (by positivity)]
    exact hns
  have hst : (n : ℝ) ^ 2 * t = s := by
    simp only [t]
    field_simp
  have hk : ∀ k ∈ Finset.range (N + 1),
      ‖wOp M L (evol Φ s (Φ (filterFn theta (energy a δ k) δ) u))‖ ≤ (n : ℝ) ^ 2 * Real.sqrt C := by
    intro k hk
    obtain ⟨hZ, h4⟩ := hgood n hn1 k hk y hny t ht u hu
    rw [← hst]
    exact norm_wOp_filter_le hAlg hΦ hC hnpos hu.1 hZ h4 hL
  have hsumF : Φ (fun x => (cutF0 a δ N x : ℂ)) u =
      ∑ k ∈ Finset.range (N + 1), Φ (filterFn theta (energy a δ k) δ) u := by
    rw [cutF0_eq_sum_filterFn, calc_finsetSum hAlg hΦ _ _
      (fun k => measurable_filterFn contDiff_theta.continuous _ _) (fun k => ⟨1, norm_filterFn_le _ _⟩),
      sum_apply]
  have hF : ‖wOp M L (evol Φ s (Φ (fun x => (cutF0 a δ N x : ℂ)) u))‖ ≤ (N + 1) * ((n : ℝ) ^ 2 * Real.sqrt C) := by
    rw [hsumF, map_sum, map_sum]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hk).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  rw [hwu, map_smul, map_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [← hwu]
  have hsq := sq_le_of_ceil (n₀ := n₀) (y := y) (s := s)
  calc ‖w‖ * ‖wOp M L (evol Φ s (Φ (fun x => (cutF0 a δ N x : ℂ)) u))‖
      ≤ ‖w‖ * ((N + 1) * ((n : ℝ) ^ 2 * Real.sqrt C)) := mul_le_mul_of_nonneg_left hF hc.le
    _ ≤ ‖w‖ * ((N + 1) * ((2 * ((n₀ : ℝ) + 3) ^ 2 * (1 + Site.norm y) ^ 2 * (1 + |s|)) * Real.sqrt C)) := by
        gcongr
    _ = (N + 1) * Real.sqrt C * (2 * ((n₀ : ℝ) + 3) ^ 2) * (1 + Site.norm y) ^ 2 * (1 + |s|) * ‖w‖ := by ring

end QD.Lib.RandomTwo
