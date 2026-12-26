module

public import QD.Lib.TriangleWave
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The phase average of `φ'²` (§14.10)

`|φ'| = 1` outside a fraction `q^{-1/3}/5` of a period, so for every family of sites there is a phase `θ` for which the multiplier
`t = ψ φ'(u·x/|u| + θ)` keeps the mass of `ψ` up to the factor `1 - q^{-1/3}/5`.
-/

@[expose] public section

open MeasureTheory

namespace QD.M9Symmetric

open QD.Lib.AltSlopes Finset

lemma triangleWave_linear_up {P u : ℝ} (hP : 0 < P) (h1 : -(P / 4) < u) (h2 : u < P / 4) : triangleWave P u = u := by
  have h3 : 0 ≤ (u + P / 4) / P := div_nonneg (by linarith) hP.le
  have h4 : (u + P / 4) / P < 1 := by
    rw [div_lt_one hP]
    linarith
  rw [triangleWave, Int.fract_eq_self.2 ⟨h3, h4⟩, mul_div_cancel₀ _ hP.ne',
    abs_of_nonpos (by linarith : u + P / 4 - P / 2 ≤ 0)]
  ring

lemma triangleWave_linear_down {P u : ℝ} (hP : 0 < P) (h1 : P / 4 < u) (h2 : u < 3 * P / 4) :
    triangleWave P u = P / 2 - u := by
  have h3 : 0 ≤ (u + P / 4) / P := div_nonneg (by linarith) hP.le
  have h4 : (u + P / 4) / P < 1 := by
    rw [div_lt_one hP]
    linarith
  rw [triangleWave, Int.fract_eq_self.2 ⟨h3, h4⟩, mul_div_cancel₀ _ hP.ne',
    abs_of_nonneg (by linarith : 0 ≤ u + P / 4 - P / 2)]
  ring

lemma triangleWave_periodic {P : ℝ} (hP : 0 < P) : Function.Periodic (triangleWave P) P := by
  intro t
  have e : (t + P + P / 4) / P = (t + P / 4) / P + 1 := by
    field_simp
    ring
  rw [triangleWave, triangleWave, e, Int.fract_add_one]

section Wave

variable {κ : ℝ → ℝ} {a q : ℝ}

lemma smoothedTriangle_periodic (κ : ℝ → ℝ) (a : ℝ) {q : ℝ} (ha : 0 < a) (hq : 0 < q) :
    Function.Periodic (smoothedTriangle κ a q) (2 * a / q ^ (1 / 3 : ℝ)) := by
  intro t
  have hP : 0 < 2 * a / q ^ (1 / 3 : ℝ) := div_pos (by linarith) (Real.rpow_pos_of_pos hq _)
  unfold smoothedTriangle
  refine integral_congr_ae (.of_forall fun s => ?_)
  change _ * triangleWave _ (t + _ - s) = _ * triangleWave _ (t - s)
  rw [add_sub_right_comm, triangleWave_periodic hP]

/-- On a linear stretch of the triangle wave the smoothed wave has slope `±1`. -/
lemma sq_deriv_of_linear (hκ : IsMollifierKernel κ) (ha : 0 < a) (hq : 0 < q) {c d σ t : ℝ} (hσ : σ ^ 2 = 1)
    (hlin : ∀ u, c < u → u < d → ∃ β : ℝ, triangleWave (2 * a / q ^ (1 / 3 : ℝ)) u = σ * u + β ∧
      ∀ v, c < v → v < d → triangleWave (2 * a / q ^ (1 / 3 : ℝ)) v = σ * v + β)
    (h1 : c + a / (10 * q ^ (2 / 3 : ℝ)) < t) (h2 : t < d - a / (10 * q ^ (2 / 3 : ℝ))) :
    deriv (smoothedTriangle κ a q) t ^ 2 = 1 := by
  set ρ := a / (10 * q ^ (2 / 3 : ℝ)) with hρdef
  set P := 2 * a / q ^ (1 / 3 : ℝ) with hPdef
  have hρ : 0 < ρ := div_pos ha (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq _))
  obtain ⟨β, -, hβ⟩ := hlin t (by linarith) (by linarith)
  set k := kern κ ρ with hk
  have hkc : Continuous k := (contDiff_kern hκ ρ).continuous
  have hks : HasCompactSupport k := hasCompactSupport_kern hκ hρ
  have hk0 : ∀ s, 0 ≤ k s := fun s => mul_nonneg (inv_nonneg.2 hρ.le) (hκ.2.1 _)
  have hk1 : ∫ s, k s = 1 := by
    rw [← integral_abs_kern hκ hρ]
    exact integral_congr_ae (.of_forall fun s => (abs_of_nonneg (hk0 s)).symm)
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hks
  have hks' : Integrable fun s => k s * s := (hkc.mul continuous_id).integrable_of_hasCompactSupport hks.mul_right
  have hsupp : ∀ s, k s ≠ 0 → |s| ≤ ρ := fun s hs => by
    have h : κ (s / ρ) ≠ 0 := fun h0 => hs (by rw [hk, kern, h0, mul_zero])
    have := hκ.2.2.2 _ h
    rwa [abs_div, abs_of_pos hρ, div_le_one hρ] at this
  have heq : ∀ u, c + ρ < u → u < d - ρ →
      smoothedTriangle κ a q u = σ * u + (β - σ * ∫ s, k s * s) := by
    intro u hu1 hu2
    have h : ∀ s, k s * triangleWave P (u - s) = (σ * u + β) * k s - σ * (k s * s) := by
      intro s
      by_cases hs : k s = 0
      · rw [hs]
        ring
      have h3 := abs_le.1 (hsupp s hs)
      rw [hβ (u - s) (by linarith) (by linarith)]
      ring
    change ∫ s, k s * triangleWave P (u - s) = _
    rw [integral_congr_ae (.of_forall h), integral_sub (hki.const_mul _) (hks'.const_mul _), integral_const_mul,
      integral_const_mul, hk1]
    ring
  have hev : smoothedTriangle κ a q =ᶠ[nhds t] fun u => σ * u + (β - σ * ∫ s, k s * s) := by
    filter_upwards [Ioo_mem_nhds h1 h2] with u hu
    exact heq u hu.1 hu.2
  have hd : HasDerivAt (fun u => σ * u + (β - σ * ∫ s, k s * s)) σ t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul σ).add_const (β - σ * ∫ s, k s * s)
  rw [(hd.congr_of_eventuallyEq hev).deriv, hσ]

/-- The average of `φ'²` over a period. -/
lemma integral_sq_deriv_ge (hκ : IsMollifierKernel κ) (ha : 0 < a) (hq : 1 ≤ q) (s : ℝ) :
    (1 - q ^ (-(1 / 3 : ℝ)) / 5) * (2 * a / q ^ (1 / 3 : ℝ)) ≤
      ∫ θ in (0 : ℝ)..(2 * a / q ^ (1 / 3 : ℝ)), deriv (smoothedTriangle κ a q) (s + θ) ^ 2 := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set ρ := a / (10 * q ^ (2 / 3 : ℝ)) with hρdef
  set P := 2 * a / q ^ (1 / 3 : ℝ) with hPdef
  have hr1 : 1 ≤ q ^ (1 / 3 : ℝ) := Real.one_le_rpow hq (by norm_num)
  have hr0 : 0 < q ^ (1 / 3 : ℝ) := zero_lt_one.trans_le hr1
  have h23 : q ^ (2 / 3 : ℝ) = q ^ (1 / 3 : ℝ) * q ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hq0]
    norm_num
  have hρ : 0 < ρ := div_pos ha (mul_pos (by norm_num) (Real.rpow_pos_of_pos hq0 _))
  have hP : 0 < P := div_pos (by linarith) hr0
  have h4ρ : 4 * ρ = q ^ (-(1 / 3 : ℝ)) / 5 * P := by
    rw [Real.rpow_neg hq0.le, hρdef, hPdef, h23]
    field_simp
    ring
  have hρP : ρ ≤ P / 4 := by
    have h1 : q ^ (-(1 / 3 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 hP.le
    linarith
  set g : ℝ → ℝ := fun t => deriv (smoothedTriangle κ a q) t ^ 2 with hg
  obtain ⟨-, -, -, hL⟩ := wave_facts hκ ha hq0
  have hcont : Continuous (deriv (smoothedTriangle κ a q)) := by
    set L := 10 * q ^ (2 / 3 : ℝ) / a * ∫ u, |deriv κ u| with hLdef
    have hL0 : 0 ≤ L := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq0.le _)) ha.le)
      (integral_nonneg fun _ => abs_nonneg _)
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun x y => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
    exact hL x y
  have hgc : Continuous g := hcont.pow 2
  have hint : ∀ x y : ℝ, IntervalIntegrable g volume x y := fun x y => hgc.intervalIntegrable x y
  have hper : Function.Periodic g P := by
    intro t
    have h := smoothedTriangle_periodic κ a ha hq0
    have e : (fun x => smoothedTriangle κ a q (x + P)) = smoothedTriangle κ a q := funext h
    have h' := deriv_comp_add_const (smoothedTriangle κ a q) P t
    rw [e] at h'
    simp only [hg, ← h']
  have hshift : ∫ θ in (0 : ℝ)..P, g (s + θ) = ∫ θ in (-(P / 4))..(3 * P / 4), g θ := by
    rw [intervalIntegral.integral_comp_add_left g s, add_zero]
    have h := hper.intervalIntegral_add_eq s (-(P / 4))
    rw [h]
    congr 1
    ring
  have hone : ∀ x y : ℝ, x ≤ y → (∀ t, x < t → t < y → g t = 1) → ∫ θ in x..y, g θ = y - x := by
    intro x y hxy h
    have e : ∫ θ in x..y, g θ = ∫ _θ in x..y, (1 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [Measure.ae_ne volume y] with t ht htm
      rw [Set.uIoc_of_le hxy] at htm
      exact h t htm.1 (lt_of_le_of_ne htm.2 ht)
    rw [e, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have hup : ∫ θ in (-(P / 4) + ρ)..(P / 4 - ρ), g θ = P / 2 - 2 * ρ := by
    rw [hone _ _ (by linarith) fun t h1 h2 => ?_]
    · ring
    refine sq_deriv_of_linear hκ ha hq0 (c := -(P / 4)) (d := P / 4) (σ := 1) (one_pow 2) (fun u hu1 hu2 => ?_) h1 h2
    exact ⟨0, by rw [triangleWave_linear_up hP hu1 hu2, one_mul, add_zero], fun v hv1 hv2 => by
      rw [triangleWave_linear_up hP hv1 hv2, one_mul, add_zero]⟩
  have hdown : ∫ θ in (P / 4 + ρ)..(3 * P / 4 - ρ), g θ = P / 2 - 2 * ρ := by
    rw [hone _ _ (by linarith) fun t h1 h2 => ?_]
    · ring
    refine sq_deriv_of_linear hκ ha hq0 (c := P / 4) (d := 3 * P / 4) (σ := -1) (by norm_num) (fun u hu1 hu2 => ?_)
      h1 h2
    exact ⟨P / 2, by rw [triangleWave_linear_down hP hu1 hu2]; ring, fun v hv1 hv2 => by
      rw [triangleWave_linear_down hP hv1 hv2]; ring⟩
  have hnn : ∀ x y : ℝ, x ≤ y → 0 ≤ ∫ θ in x..y, g θ := fun x y hxy =>
    intervalIntegral.integral_nonneg hxy fun t _ => sq_nonneg _
  rw [hshift]
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hint (-(P / 4)) (-(P / 4) + ρ))
    (hint (-(P / 4) + ρ) (P / 4 - ρ))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hint (-(P / 4)) (P / 4 - ρ))
    (hint (P / 4 - ρ) (P / 4 + ρ))
  have h3 := intervalIntegral.integral_add_adjacent_intervals (hint (-(P / 4)) (P / 4 + ρ))
    (hint (P / 4 + ρ) (3 * P / 4 - ρ))
  have h4 := intervalIntegral.integral_add_adjacent_intervals (hint (-(P / 4)) (3 * P / 4 - ρ))
    (hint (3 * P / 4 - ρ) (3 * P / 4))
  have n1 := hnn (-(P / 4)) (-(P / 4) + ρ) (by linarith)
  have n2 := hnn (P / 4 - ρ) (P / 4 + ρ) (by linarith)
  have n3 := hnn (3 * P / 4 - ρ) (3 * P / 4) (by linarith)
  have e : (1 - q ^ (-(1 / 3 : ℝ)) / 5) * P = P - 4 * ρ := by
    rw [h4ρ]
    ring
  rw [e]
  linarith

/-- A phase that keeps the mass of the cutoff at the chosen sites. -/
lemma exists_phase (hκ : IsMollifierKernel κ) (ha : 0 < a) (hq : 1 ≤ q) (ψ : (Fin 3 → ℤ) → ℝ) (u : Fin 3 → ℝ)
    {β : Type*} (s : Finset β) (x : β → Fin 3 → ℤ) (S : β → ℝ) (hS : ∀ p ∈ s, 0 ≤ S p) :
    ∃ θ : ℝ, (1 - q ^ (-(1 / 3 : ℝ)) / 5) * ∑ p ∈ s, ψ (x p) ^ 2 * S p ≤
      ∑ p ∈ s, slopeMultiplier (smoothedTriangle κ a q) ψ u θ (x p) ^ 2 * S p := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  set c := 1 - q ^ (-(1 / 3 : ℝ)) / 5 with hc
  have hsum : 0 ≤ ∑ p ∈ s, ψ (x p) ^ 2 * S p := sum_nonneg fun p hp => mul_nonneg (sq_nonneg _) (hS p hp)
  by_cases hu : u = 0
  · refine ⟨0, ?_⟩
    have h1 : c ≤ 1 := by
      have := Real.rpow_nonneg hq0.le (-(1 / 3 : ℝ))
      linarith
    refine (mul_le_of_le_one_left hsum h1).trans_eq (sum_congr rfl fun p _ => ?_)
    rw [slopeMultiplier, ite_eq_left hu]
  set P := 2 * a / q ^ (1 / 3 : ℝ) with hPdef
  have hP : 0 < P := div_pos (by linarith) (Real.rpow_pos_of_pos hq0 _)
  set ph : β → ℝ := fun p => (∑ j, u j * (x p j : ℝ)) / eucNorm u with hph
  set φ' := deriv (smoothedTriangle κ a q) with hφ'
  have hcont : Continuous φ' := by
    obtain ⟨-, -, -, hL⟩ := wave_facts hκ ha hq0
    set L := 10 * q ^ (2 / 3 : ℝ) / a * ∫ v, |deriv κ v| with hLdef
    have hL0 : 0 ≤ L := mul_nonneg (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hq0.le _)) ha.le)
      (integral_nonneg fun _ => abs_nonneg _)
    refine (LipschitzWith.of_dist_le_mul (K := L.toNNReal) fun y z => ?_).continuous
    rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ hL0]
    exact hL y z
  set G : ℝ → ℝ := fun θ => ∑ p ∈ s, ψ (x p) ^ 2 * S p * φ' (ph p + θ) ^ 2 with hG
  have hterm : ∀ p, Continuous fun θ => ψ (x p) ^ 2 * S p * φ' (ph p + θ) ^ 2 := fun p =>
    continuous_const.mul ((hcont.comp (continuous_const.add continuous_id)).pow 2)
  have hGc : Continuous G := continuous_finsetSum _ fun p _ => hterm p
  have hint : c * P * ∑ p ∈ s, ψ (x p) ^ 2 * S p ≤ ∫ θ in (0 : ℝ)..P, G θ := by
    rw [hG, intervalIntegral.integral_finsetSum fun p _ => (hterm p).intervalIntegrable _ _, mul_sum]
    refine sum_le_sum fun p hp => ?_
    rw [intervalIntegral.integral_const_mul, mul_comm (c * P)]
    exact mul_le_mul_of_nonneg_left (integral_sq_deriv_ge hκ ha hq (ph p)) (mul_nonneg (sq_nonneg _) (hS p hp))
  obtain ⟨θ, -, hθ⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := P)).exists_isMaxOn
    (Set.nonempty_Icc.2 hP.le) hGc.continuousOn
  have hle : ∫ t in (0 : ℝ)..P, G t ≤ P * G θ := by
    have h := intervalIntegral.integral_mono_on hP.le (hGc.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := G θ)) fun t ht => hθ ht
    rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  refine ⟨θ, ?_⟩
  have h1 : c * ∑ p ∈ s, ψ (x p) ^ 2 * S p ≤ G θ := by
    refine le_of_mul_le_mul_left ?_ hP
    refine le_trans (le_of_eq ?_) (hint.trans hle)
    ring
  refine h1.trans_eq (sum_congr rfl fun p _ => ?_)
  rw [slopeMultiplier, ite_eq_right hu]
  ring

end Wave

end QD.M9Symmetric
