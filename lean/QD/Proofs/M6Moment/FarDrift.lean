module

public import QD.Proofs.M6Moment.Smooth

/-!
# Lemma 10.9: the Itô drift of the transition of the ratio on the far interval (proof of Lemma 10.9)

For `φ = ψ ∘ R`, `R(t, Z) = c(t) F(Z)`, the drift of Itô's formula is `Dφ(1, DZ) + ½ ∑_ι D²φ[(0, B_ι), (0, B_ι)]`. Outside
`R ∈ [1/32, 1/16]` both derivatives vanish (`ψ` is locally constant). Inside, `Z ≠ 0`, and the drift is
`ψ'(R) (c' F + c DF(DZ) + ½ c ∑ D²F[B_ι, B_ι]) + ½ ψ''(R) ∑ (c DF B_ι)²`. The first factor is at most
`h²(a + b - q/128) ≤ 0` when `c' F ≤ -(q h²/4) R` ((10.7)), `c DF(DZ) ≤ a h²` and `½ c ∑ D²F ≤ b h²` (`a + b ≤ q/128`:
"take `q` large enough that the drift is nonpositive when the ratio is at least `1/32`"), so the drift is at most
`½ K ∑ (c DF B_ι)²`. The martingale integrand `Dφ(0, B_ι)` is at most `K₁ |c DF B_ι|`.
-/

public section

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first derivative of the transition is bounded. -/
lemma exists_bound_deriv_trans : ∃ K : ℝ, 0 ≤ K ∧ ∀ r, |deriv trans r| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (1 / 32 : ℝ)) (b := 1 / 16)).exists_bound_of_continuousOn
    contDiff_deriv_trans.continuous.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun r => ?_⟩
  by_cases h : r ∈ Set.Icc (1 / 32 : ℝ) (1 / 16)
  · exact (hK r h).trans (le_max_left _ _)
  · have h' : r < 1 / 32 ∨ 1 / 16 < r := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
      exact h
    rw [deriv_trans_eq_zero h', abs_zero]
    exact le_max_right _ _

omit [NormedSpace ℝ V] in
lemma continuousAt_ratio {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V} (hc : ContinuousAt c p.1) (hF : Continuous F) :
    ContinuousAt (ratio c F) p :=
  (hc.comp continuousAt_fst).mul (hF.continuousAt.comp continuousAt_snd)

/-- Outside `[1/32, 1/16]` both derivatives of `ψ ∘ R` vanish. -/
lemma fderiv_trans_ratio_eq_zero {c : ℝ → ℝ} {F : V → ℝ} {p : ℝ × V} (hR : ContinuousAt (ratio c F) p)
    (hr : ratio c F p < 1 / 32 ∨ 1 / 16 < ratio c F p) :
    fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) p = 0 ∧ fderiv ℝ (fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F)) p = 0 := by
  obtain ⟨a, ha⟩ := eventuallyEq_trans hr
  have h1 : (Lib.BlockRun.trans ∘ ratio c F) =ᶠ[nhds p] fun _ => a := hR.eventually ha
  have h2 : fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) =ᶠ[nhds p] fun _ => 0 := by
    filter_upwards [h1.eventuallyEq_nhds] with q hq
    rw [hq.fderiv_eq, fderiv_const_apply]
  refine ⟨?_, ?_⟩
  · rw [h1.fderiv_eq, fderiv_const_apply]
  · rw [h2.fderiv_eq, fderiv_const_apply]

omit [NormedSpace ℝ V] in
/-- Inside `[1/32, 1/16]` the point `Z` is not zero. -/
lemma ne_zero_of_ratio {c : ℝ → ℝ} {F : V → ℝ} {s : ℝ} {Z : V} (hF0 : F 0 = 0)
    (hr : ¬ (ratio c F (s, Z) < 1 / 32 ∨ 1 / 16 < ratio c F (s, Z))) : Z ≠ 0 := by
  rintro rfl
  apply hr
  left
  simp only [ratio, hF0, mul_zero]
  norm_num

/-- **The drift on the far interval** is at most `½ K ∑ (c DF B_ι)²`. -/
theorem drift_trans_ratio_le {κ : Type*} [Fintype κ] {c : ℝ → ℝ} {F : V → ℝ} {s : ℝ} {Z DZ : V} {B : κ → V}
    {q h K a b : ℝ} (hc : ContDiffAt ℝ 2 c s) (hFc : Continuous F) (hF0 : F 0 = 0)
    (hF2 : Z ≠ 0 → ContDiffAt ℝ 2 F Z) (hK : ∀ r, |deriv (deriv trans) r| ≤ K) (hq0 : 0 ≤ q)
    (hdecay : 1 / 32 ≤ ratio c F (s, Z) → deriv c s * F Z ≤ -(q * h ^ 2 / 4) * ratio c F (s, Z))
    (hdrift : Z ≠ 0 → c s * fderiv ℝ F Z DZ ≤ a * h ^ 2)
    (hsecond : Z ≠ 0 → c s * ((1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) Z (B i) (B i)) ≤ b * h ^ 2)
    (hq : a + b ≤ q / 128) :
    fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) (s, Z) ((1 : ℝ), DZ) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F)) (s, Z) ((0 : ℝ), B i) ((0 : ℝ), B i) ≤
      (1 / 2) * K * ∑ i, (c s * fderiv ℝ F Z (B i)) ^ 2 := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  have hsum0 : 0 ≤ ∑ i, (c s * fderiv ℝ F Z (B i)) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hR : ContinuousAt (ratio c F) (s, Z) := continuousAt_ratio hc.continuousAt hFc
  by_cases hr : ratio c F (s, Z) < 1 / 32 ∨ 1 / 16 < ratio c F (s, Z)
  · obtain ⟨h1, h2⟩ := fderiv_trans_ratio_eq_zero hR hr
    rw [h1, h2]
    simp only [zero_apply, Finset.sum_const_zero, smul_zero, add_zero]
    positivity
  · have hZ := ne_zero_of_ratio hF0 hr
    have hR1 : 1 / 32 ≤ ratio c F (s, Z) := by
      by_contra h'
      exact hr (Or.inl (lt_of_not_ge h'))
    have hcd : DifferentiableAt ℝ c s := hc.differentiableAt (by norm_num)
    have hFd : DifferentiableAt ℝ F Z := (hF2 hZ).differentiableAt (by norm_num)
    rw [fderiv_comp_ratio differentiable_trans hcd hFd]
    simp only [smul_eq_mul]
    rw [Finset.sum_congr rfl fun i _ => by
      rw [fderiv_fderiv_comp_ratio (V := V) (p := (s, Z)) contDiff_trans differentiable_trans
        differentiable_deriv_trans hc (hF2 hZ) (B i)]]
    set R := ratio c F (s, Z)
    set ψ1 := deriv trans R
    set ψ2 := deriv (deriv trans) R
    have hψ1 : 0 ≤ ψ1 := deriv_trans_nonneg R
    have hψ2 : ψ2 ≤ K := (le_abs_self _).trans (hK R)
    dsimp only
    have e : ∑ i, (ψ2 * (c s * fderiv ℝ F Z (B i)) ^ 2 + ψ1 * (c s * fderiv ℝ (fderiv ℝ F) Z (B i) (B i))) =
        ψ2 * ∑ i, (c s * fderiv ℝ F Z (B i)) ^ 2 + ψ1 * (c s * ∑ i, fderiv ℝ (fderiv ℝ F) Z (B i) (B i)) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [e]
    have hh : 0 ≤ h ^ 2 := sq_nonneg h
    have hneg : deriv c s * 1 * F Z + c s * fderiv ℝ F Z DZ +
        c s * ((1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) Z (B i) (B i)) ≤ 0 := by
      have h1 := hdecay hR1
      have h2 := hdrift hZ
      have h3 := hsecond hZ
      have h4 : (q * h ^ 2 / 4) * (1 / 32) ≤ (q * h ^ 2 / 4) * R :=
        mul_le_mul_of_nonneg_left hR1 (by positivity)
      have h5 : (a + b) * h ^ 2 ≤ q / 128 * h ^ 2 := mul_le_mul_of_nonneg_right hq hh
      linarith
    have h6 : ψ1 * (deriv c s * 1 * F Z + c s * fderiv ℝ F Z DZ +
        c s * ((1 / 2) * ∑ i, fderiv ℝ (fderiv ℝ F) Z (B i) (B i))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hψ1 hneg
    have h7 : 1 / 2 * ψ2 * ∑ i, (c s * fderiv ℝ F Z (B i)) ^ 2 ≤ 1 / 2 * K * ∑ i, (c s * fderiv ℝ F Z (B i)) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hsum0
    linear_combination h6 + h7

/-- **The martingale integrand**: `(Dφ(0, v))² ≤ K₁² (c DF v)²`. -/
theorem sq_fderiv_trans_ratio_le {c : ℝ → ℝ} {F : V → ℝ} {s : ℝ} {Z : V} (v : V) {K₁ : ℝ}
    (hc : ContDiffAt ℝ 2 c s) (hFc : Continuous F) (hF0 : F 0 = 0) (hF1 : Z ≠ 0 → DifferentiableAt ℝ F Z)
    (hK₁ : ∀ r, |deriv trans r| ≤ K₁) :
    fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) (s, Z) ((0 : ℝ), v) ^ 2 ≤ K₁ ^ 2 * (c s * fderiv ℝ F Z v) ^ 2 := by
  have hK0 : 0 ≤ K₁ := (abs_nonneg _).trans (hK₁ 0)
  have hR : ContinuousAt (ratio c F) (s, Z) := continuousAt_ratio hc.continuousAt hFc
  by_cases hr : ratio c F (s, Z) < 1 / 32 ∨ 1 / 16 < ratio c F (s, Z)
  · rw [(fderiv_trans_ratio_eq_zero hR hr).1, zero_apply, zero_pow two_ne_zero]
    positivity
  · have hZ := ne_zero_of_ratio hF0 hr
    rw [fderiv_comp_ratio differentiable_trans (hc.differentiableAt (by norm_num)) (hF1 hZ)]
    have h1 : deriv trans (ratio c F (s, Z)) ^ 2 ≤ K₁ ^ 2 := sq_le_sq' (abs_le.1 (hK₁ _)).1 (abs_le.1 (hK₁ _)).2
    have e : (deriv trans (ratio c F (s, Z)) * (deriv c (s, Z).1 * ((0 : ℝ), v).1 * F (s, Z).2 +
        c (s, Z).1 * fderiv ℝ F (s, Z).2 ((0 : ℝ), v).2)) ^ 2 =
        deriv trans (ratio c F (s, Z)) ^ 2 * (c s * fderiv ℝ F Z v) ^ 2 := by
      simp only
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)

end QD.M6Moment
