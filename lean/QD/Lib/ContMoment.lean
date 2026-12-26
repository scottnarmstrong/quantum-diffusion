module

public import QD.Defs.M1.Shifted
public import QD.Lib.ContinuationDeriv
public import QD.Lib.MomentDuhamel
public import Mathlib.Topology.Order.DenselyOrdered
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Monotone

/-!
# Library: the moment of order two hundred along the deterministic continuation, and a first crossing

* §7.6: `∂ₜ𝒴 = 𝒴S𝒴` for `𝒴(t) = (1 - (t - s_in)XS)⁻¹X` ("by differentiation of (7.3) in the
  horizon"), entry by entry.
* : for the deterministic continuation `𝒴` of `X⁺`, `∂ₛ𝒴 = 𝒴S𝒴`, so the damped equation for
  `h^{-202} (𝒴 - K⁺)^{[200eᵢ]}` has the forcing (7.50) and no noise or residual drift (`Δᵢ = 0`). While all three moments
  are at most `𝗆_* ≤ 2`, the bound `‖(𝒴 - K⁺)^{[200eⱼ]}‖ ≤ 2h^{202} ≤ (2h)^{202}` lets interpolation run with `2h` in place of `h`
  ("interpolation above gains at most a factor two in the lower moments, which may be included in `C₂₀₀`"), and Duhamel's formula
  gives (7.48) with `ε₃` replaced by `4²⁰⁰ 2²⁰⁴ C_I (2C₂ + C_I + 1) ε₂^{1/200}`.
* : "up to a first crossing of `1 + ε` for `0 < ε < 1`, interpolation above gains at most a factor two
  in the lower moments, which may be included in `C₂₀₀`. The right side of (7.48) with `𝗆_* ≤ 1 + ε` and `Δᵢ = 0` is then at
  most one. Letting `ε` decrease to zero proves the bound, also for an entering moment equal to one." Here for three continuous
  moments `f j` that satisfy (7.48) against every bound `𝗆_* ≤ 2` of all three on an initial interval.
-/

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate

namespace QD.Lib.Moment

variable {Λ : Finset (Fin 3 → ℤ)}

section Deriv

open scoped Matrix.Norms.Operator
open QD.Lib.ContinuationDeriv

/-- **`∂ₜ𝒴 = 𝒴S𝒴`**, entry by entry. -/
lemma hasDerivAt_continuation_entry (S : Matrix Λ Λ ℝ) (sIn : ℝ) (X : Matrix Λ Λ ℂ) {t : ℝ}
    (hu : IsUnit (1 - ((t - sIn : ℝ) : ℂ) • (X * cplx S))) (p q : Λ) :
    HasDerivAt (fun v => continuation S (v - sIn) X p q)
      ((continuation S (t - sIn) X * cplx S * continuation S (t - sIn) X) p q) t := by
  have e : ∀ v : ℝ, 1 - X * ((v - sIn) • cplx S) = 1 - ((v - sIn : ℝ) : ℂ) • (X * cplx S) := by
    intro v
    rw [Matrix.mul_smul, ← Complex.coe_smul]
  have hΦ : HasDerivAt (fun v : ℝ => (v - sIn) • cplx S) (cplx S) t := by
    have h0 := ((hasDerivAt_id t).sub_const sIn).smul_const (cplx S)
    rw [one_smul] at h0
    exact h0
  have h := (hasDerivAt_cont (hasDerivAt_const t X) hΦ (by rw [e]; exact hu)).2
  have hE := (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ p q)).hasFDerivAt.comp_hasDerivAt t h
  refine (hE.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun v => ?_)
  · simp only [e, continuation, Matrix.mul_zero, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
    rfl
  · simp only [Function.comp_apply, e, continuation]
    rfl

end Deriv

section Shortened

open scoped Matrix.Norms.L2Operator

/-- The forcing of the continuation at one time, with the top moments at most `2h^{202}`. -/
lemma cont_forcing_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {CI C₂ ε₂ h mstar : ℝ}
    (hCI : 0 < CI) (hε : 0 < ε₂) (hε1 : ε₂ ≤ 1)
    (hinterp : ∀ (Y : Matrix Λ Λ ℂ) (h : ℝ), 1 ≤ h → ‖Y‖ ≤ ε₂ * h ^ 2 → (∀ j, ‖dsp j 200 Y‖ ≤ h ^ 202) →
      ∀ (i : Fin 3) (k : ℕ), k < 200 → ‖dsp i k Y‖ ≤ CI * ε₂ ^ (1 / 200 : ℝ) * h ^ (k + 2))
    (i : Fin 3) {Y K : Matrix Λ Λ ℂ} (hh : 1 ≤ h) (hYK : ‖Y - K‖ ≤ ε₂ * h ^ 2) (hKn : ‖K‖ ≤ h ^ 2)
    (hKm : ∀ k ≤ 200, ‖dsp i k K‖ ≤ C₂ * h ^ (k + 2)) (hm2 : mstar ≤ 2)
    (hm : ∀ j, (h ^ 202)⁻¹ * ‖dsp j 200 (Y - K)‖ ≤ mstar) :
    ‖(h ^ 202)⁻¹ • dsp i 200 (Y * cplx (walkMatrix c Λ) * Y - K * cplx (walkMatrix c Λ) * K)‖ ≤
      (10 * mstar + 4 ^ 200 * 2 ^ 204 * CI * (2 * C₂ + CI + 1) * ε₂ ^ (1 / 200 : ℝ)) / 101 * (101 * h ^ 2) := by
  set Sc := cplx (walkMatrix c Λ)
  set Z := Y - K with hZ
  have hh0 : 0 < h := by linarith
  have hp : 0 < h ^ 202 := by positivity
  set ε := ε₂ ^ (1 / 200 : ℝ) with hεdef
  have hε0 : 0 ≤ ε := Real.rpow_nonneg hε.le _
  have hεle : ε ≤ 1 := Real.rpow_le_one hε.le hε1 (by norm_num)
  have hZm : ∀ j, ‖dsp j 200 Z‖ ≤ mstar * h ^ 202 := fun j => by
    have := hm j
    rwa [inv_mul_le_iff₀ hp, mul_comm] at this
  have hm0 : 0 ≤ mstar := le_trans (by positivity) (hm 0)
  have h2h : h ^ 202 ≤ (2 * h) ^ 202 / 2 := by
    rw [mul_pow, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : (2 : ℝ) ≤ 2 ^ 202 := le_self_pow₀ (by norm_num) (by norm_num)
    nlinarith
  have hZ2 : ∀ j, ‖dsp j 200 Z‖ ≤ (2 * h) ^ 202 := fun j => by
    have := hZm j
    nlinarith
  have hZn : ‖Z‖ ≤ ε₂ * (2 * h) ^ 2 := hYK.trans (by nlinarith [sq_nonneg h])
  have hint := fun k hk => hinterp Z (2 * h) (by linarith) hZn hZ2 i k hk
  have hKm2 : ∀ k ≤ 200, ‖dsp i k K‖ ≤ C₂ * (2 * h) ^ (k + 2) := by
    intro k hk
    have hC₂ : 0 ≤ C₂ := by
      have := (norm_nonneg _).trans (hKm 0 (by norm_num))
      exact nonneg_of_mul_nonneg_left this (by positivity)
    refine (hKm k hk).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0.le (by linarith) _) hC₂)
  have hF := norm_forcing_le (i := i) (Sc := Sc) (by linarith : 1 ≤ 2 * h) hε0 hεle hCI.le (norm_dsp_walk_le hc hdeg i) hint
    (hZ2 i) hKm2
  have he : Y * Sc * Y - K * Sc * K = Z * Sc * (Z + K) + K * Sc * Z := by
    rw [hZ]
    noncomm_ring
  have hYK' : ‖Z + K‖ + ‖K‖ ≤ 10 * h ^ 2 := by
    have := norm_add_le Z K
    nlinarith [sq_nonneg h]
  have h1 : (‖Z + K‖ + ‖K‖) * ‖dsp i 200 Z‖ ≤ 10 * h ^ 2 * (mstar * h ^ 202) :=
    mul_le_mul hYK' (hZm i) (norm_nonneg _) (by positivity)
  rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hp)]
  calc (h ^ 202)⁻¹ * ‖dsp i 200 (Z * Sc * (Z + K) + K * Sc * Z)‖
      ≤ (h ^ 202)⁻¹ * (10 * h ^ 2 * (mstar * h ^ 202) + 4 ^ 200 * CI * (2 * C₂ + CI + 1) * ε * (2 * h) ^ 204) :=
        mul_le_mul_of_nonneg_left (hF.trans (by linarith)) (inv_pos.2 hp).le
    _ = (10 * mstar + 4 ^ 200 * 2 ^ 204 * CI * (2 * C₂ + CI + 1) * ε) / 101 * (101 * h ^ 2) := by
        field_simp

/-- **(7.48) for the deterministic continuation** `𝒴(v) = (1 - (v - s_in)XS)⁻¹X` on `[s_in, u]`, while all three moments
are at most `𝗆_* ≤ 2`. -/
lemma cont_shortened {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {m : ℂ} {η : ℝ} {CI C₂ ε₂ : ℝ} (hCI : 0 < CI) (hε : 0 < ε₂) (hε1 : ε₂ ≤ 1)
    (hinterp : ∀ (Y : Matrix Λ Λ ℂ) (h : ℝ), 1 ≤ h → ‖Y‖ ≤ ε₂ * h ^ 2 → (∀ j, ‖dsp j 200 Y‖ ≤ h ^ 202) →
      ∀ (i : Fin 3) (k : ℕ), k < 200 → ‖dsp i k Y‖ ≤ CI * ε₂ ^ (1 / 200 : ℝ) * h ^ (k + 2))
    {X : Matrix Λ Λ ℂ} {sIn u : ℝ} (hsu : sIn ≤ u)
    (hKb : ∀ v ∈ Icc sIn u, IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (v : ℂ) • cplx (walkMatrix c Λ)) ∧
      ‖walkKernel (walkMatrix c Λ) v m (conj m)‖ ≤ heightLength (1 - v) η ^ 2)
    (hv : ∀ v ∈ Icc sIn u, 0 < 1 - v + η ∧ 1 ≤ heightLength (1 - v) η ∧
      IsUnit (1 - ((v - sIn : ℝ) : ℂ) • (X * cplx (walkMatrix c Λ))) ∧
      ‖continuation (walkMatrix c Λ) (v - sIn) X - walkKernel (walkMatrix c Λ) v (m) (conj (m))‖ ≤
        ε₂ * heightLength (1 - v) η ^ 2 ∧
      ∀ (i : Fin 3) (k : ℕ), k ≤ 200 →
        ‖dsp i k (walkKernel (walkMatrix c Λ) v (m) (conj (m)))‖ ≤ C₂ * heightLength (1 - v) η ^ (k + 2))
    {mstar : ℝ} (hm2 : mstar ≤ 2)
    (hm : ∀ v ∈ Icc sIn u, ∀ j, displacementError (1 - v) η j (continuation (walkMatrix c Λ) (v - sIn) X)
      (walkKernel (walkMatrix c Λ) v (m) (conj (m))) ≤ mstar) (i : Fin 3) :
    displacementError (1 - u) η i (continuation (walkMatrix c Λ) (u - sIn) X)
        (walkKernel (walkMatrix c Λ) u (m) (conj (m))) ≤
      Real.exp (-101 * M3.dampingTime (fun t => heightLength (1 - t) η) sIn u) *
          displacementError (1 - sIn) η i (continuation (walkMatrix c Λ) (sIn - sIn) X)
            (walkKernel (walkMatrix c Λ) sIn (m) (conj (m))) +
        (1 - Real.exp (-101 * M3.dampingTime (fun t => heightLength (1 - t) η) sIn u)) / 101 *
          (10 * mstar + 4 ^ 200 * 2 ^ 204 * CI * (2 * C₂ + CI + 1) * ε₂ ^ (1 / 200 : ℝ)) := by
  set S := walkMatrix c Λ with hSdef
  set κ := (10 * mstar + 4 ^ 200 * 2 ^ 204 * CI * (2 * C₂ + CI + 1) * ε₂ ^ (1 / 200 : ℝ)) / 101 with hκ
  have hpos : ∀ v ∈ Icc sIn u, 0 < 1 - v + η := fun v hv' => (hv v hv').1
  -- the damping rate `b = 101 h²`
  set b : ℝ → ℝ := fun v => 101 * heightLength (1 - v) η ^ 2 with hbdef
  have hb : ContinuousOn b (Icc sIn u) := by
    have : ContinuousOn (fun v : ℝ => 101 * (1 - v + η)⁻¹) (Icc sIn u) :=
      continuousOn_const.mul ((by fun_prop : Continuous fun v : ℝ => 1 - v + η).continuousOn.inv₀
        fun v hv' => (hpos v hv').ne')
    refine this.congr fun v hv' => ?_
    simp only [hbdef]
    rw [heightLength_sq (hpos v hv')]
  have hfb : ∀ v ∈ Icc sIn u, deriv (damp η) v = -b v * damp η v := fun v hv' => deriv_damp (hpos v hv')
  -- `∂ₛ𝒴 = 𝒴S𝒴`, entry by entry
  have hYd : ∀ v ∈ Icc sIn u, ∀ p q, HasDerivAt (fun w => continuation S (w - sIn) X p q)
      ((continuation S (v - sIn) X * cplx S * continuation S (v - sIn) X) p q) v := fun v hv' p q =>
    hasDerivAt_continuation_entry S sIn X (hv v hv').2.2.1 p q
  have hYc : ∀ p q, ContinuousOn (fun w => continuation S (w - sIn) X p q) (Icc sIn u) := fun p q v hv' =>
    (hYd v hv' p q).continuousAt.continuousWithinAt
  have hSc : ∀ p q, ContinuousOn (fun _ : ℝ => cplx S p q) (Icc sIn u) := fun _ _ => continuousOn_const
  have hYSY := continuousOn_mul_entry (continuousOn_mul_entry hYc hSc) hYc
  have hx : ∀ w ∈ Icc sIn u, ∀ p q, continuation S (w - sIn) X p q = continuation S (sIn - sIn) X p q +
      (0 : ℝ → Matrix Λ Λ ℂ) w p q +
        ∫ v in sIn..w, (continuation S (v - sIn) X * cplx S * continuation S (v - sIn) X) p q := by
    intro w hw p q
    have hsub : uIcc sIn w ⊆ Icc sIn u := by
      rw [uIcc_of_le hw.1]
      exact Icc_subset_Icc le_rfl hw.2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v hv' => hYd v (hsub hv') p q)
      (((hYSY p q).mono hsub).intervalIntegrable)]
    simp
  have hdu := matrix_duhamel hsu ((damp_contDiff η).of_le (by norm_num)) hb hfb i (Sc := cplx S)
    (x := fun v => continuation S (v - sIn) X) (Mx := 0)
    (D := fun v => continuation S (v - sIn) X * cplx S * continuation S (v - sIn) X) (Rr := 0)
    (Kf := fun v => walkKernel S v m (conj m)) (Cm := 0) (y := 0) hx continuousOn_const rfl
    (fun p q => (hYSY p q).intervalIntegrable_of_Icc hsu) (fun v _ => (add_zero _).symm)
    (fun v hv' p q => hasDerivAt_walkKernel_entry (hKb v hv').1 p q) continuousOn_const rfl
    (fun w _ p q => by simp) (fun w _ p q => by simp)
  obtain ⟨-, -, hdu1⟩ := hdu
  have hE1 := hdu1 u (right_mem_Icc.2 hsu)
  simp only [Pi.zero_apply, sub_zero] at hE1
  -- the forcing is at most `κ b`
  have hΦb : ∀ v ∈ Icc sIn u, ‖damp η v • dsp i 200 (continuation S (v - sIn) X * cplx S * continuation S (v - sIn) X -
      walkKernel S v m (conj m) * cplx S * walkKernel S v m (conj m))‖ ≤ κ * b v := by
    intro v hv'
    obtain ⟨hp, hh1, -, hYn, hKm⟩ := hv v hv'
    rw [damp_eq hp]
    exact cont_forcing_le hc hdeg hCI hε hε1 hinterp i hh1 hYn (hKb v hv').2 (hKm i) hm2 fun j => by
      have := hm v hv' j
      rwa [displacementError_eq hp] at this
  have hbound := duhamel_norm_bound hsu hb hΦb hE1
  -- `𝗆ᵢ = ‖h^{-202} (𝒴 - K⁺)^{[200eᵢ]}‖`
  have hmiZ : ∀ v ∈ Icc sIn u, displacementError (1 - v) η i (continuation S (v - sIn) X) (walkKernel S v m (conj m)) =
      ‖damp η v • dsp i 200 (continuation S (v - sIn) X - walkKernel S v m (conj m))‖ := by
    intro v hv'
    have hp := hpos v hv'
    rw [norm_smul, damp_eq hp, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos (heightLength_pos hp) _))]
    exact displacementError_eq hp i _ _
  have hB : ∫ v in sIn..u, b v = 101 * M3.dampingTime (fun t => heightLength (1 - t) η) sIn u := by
    simp only [hbdef]
    rw [intervalIntegral.integral_const_mul]
    rfl
  rw [hmiZ u (right_mem_Icc.2 hsu), hmiZ sIn (left_mem_Icc.2 hsu)]
  rw [hB, ← neg_mul, hκ] at hbound
  linarith

/-- The moments of the continuation are continuous. -/
lemma cont_moment_continuousOn {S : Matrix Λ Λ ℝ} {m : ℂ} {η sIn s₁ : ℝ} {X : Matrix Λ Λ ℂ}
    (hv : ∀ v ∈ Icc sIn s₁, 0 < 1 - v + η ∧ IsUnit (1 - ((v - sIn : ℝ) : ℂ) • (X * cplx S)) ∧
      IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (v : ℂ) • cplx S)) (j : Fin 3) :
    ContinuousOn (fun v => displacementError (1 - v) η j (continuation S (v - sIn) X) (walkKernel S v m (conj m)))
      (Icc sIn s₁) := by
  have hYc : ∀ p q, ContinuousOn (fun w => continuation S (w - sIn) X p q) (Icc sIn s₁) := fun p q v hv' =>
    (hasDerivAt_continuation_entry S sIn X (hv v hv').2.1 p q).continuousAt.continuousWithinAt
  have hKc : ∀ p q, ContinuousOn (fun w => walkKernel S w m (conj m) p q) (Icc sIn s₁) := fun p q v hv' =>
    (hasDerivAt_walkKernel_entry (hv v hv').2.2 p q).continuousAt.continuousWithinAt
  have hc : ContinuousOn (fun v => damp η v • dsp j 200 (continuation S (v - sIn) X - walkKernel S v m (conj m)))
      (Icc sIn s₁) := by
    refine continuousOn_of_entry fun p q => ?_
    simp only [Matrix.smul_apply, dsp_apply, Matrix.sub_apply]
    exact ((damp_contDiff η).continuous.continuousOn).smul (continuousOn_const.mul ((hYc p q).sub (hKc p q)))
  refine (continuous_norm.comp_continuousOn hc).congr fun v hv' => ?_
  have hp := (hv v hv').1
  simp only [Function.comp_apply]
  rw [norm_smul, damp_eq hp, Real.norm_eq_abs, abs_of_pos (inv_pos.2 (pow_pos (heightLength_pos hp) _))]
  exact displacementError_eq hp j _ _

end Shortened

section Crossing

/-- Moments that stay at most `1 + ε` on `[s_in, τ)` do so on `[s_in, τ]`. -/
lemma le_on_Icc_of_Ico {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {sIn s₁ τ c : ℝ} (hf : ∀ j, ContinuousOn (f j) (Icc sIn s₁))
    (hτ : τ ≤ s₁) (hlt : sIn < τ) (h : ∀ v ∈ Ico sIn τ, ∀ j, f j v ≤ c) : ∀ v ∈ Icc sIn τ, ∀ j, f j v ≤ c := by
  intro v hv j
  have hC : IsClosed (Icc sIn s₁ ∩ f j ⁻¹' Iic c) := (hf j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hsub : Ico sIn τ ⊆ Icc sIn s₁ ∩ f j ⁻¹' Iic c := fun w hw =>
    ⟨⟨hw.1, hw.2.le.trans hτ⟩, h w hw j⟩
  have hcl := closure_minimal hsub hC
  rw [closure_Ico hlt.ne] at hcl
  exact (hcl hv).2

/-- **The first crossing.** If the moments start at most one, are continuous, and satisfy the shortened inequality
`f j u ≤ e u f j s_in + (1 - e u)/101 (10 𝗆_* + κ)` whenever `𝗆_* ≤ 2` bounds all of them on `[s_in, u]`, with `κ ≤ 1`, then
`f j t ≤ e t + 11/101 (1 - e t)`. -/
lemma crossing {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {e : ℝ → ℝ} {sIn s₁ κ : ℝ} (hf : ∀ j, ContinuousOn (f j) (Icc sIn s₁))
    (hin : ∀ j, f j sIn ≤ 1) (he0 : ∀ u ∈ Icc sIn s₁, 0 ≤ e u) (he1 : ∀ u ∈ Icc sIn s₁, e u ≤ 1) (hκ : κ ≤ 1)
    (hshort : ∀ u ∈ Icc sIn s₁, ∀ mstar : ℝ, mstar ≤ 2 → (∀ v ∈ Icc sIn u, ∀ j, f j v ≤ mstar) →
      ∀ j, f j u ≤ e u * f j sIn + (1 - e u) / 101 * (10 * mstar + κ)) :
    ∀ t ∈ Icc sIn s₁, ∀ j, f j t ≤ e t + 11 / 101 * (1 - e t) := by
  -- the shortened inequality with `𝗆_* = 1 + ε`
  have hval : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ u ∈ Icc sIn s₁, (∀ v ∈ Icc sIn u, ∀ j, f j v ≤ 1 + ε) →
      ∀ j, f j u ≤ e u + (1 - e u) / 101 * (11 + 10 * ε) := by
    intro ε hε hε1 u hu hm j
    have h := hshort u hu (1 + ε) (by linarith) hm j
    have h1 : e u * f j sIn ≤ e u := mul_le_of_le_one_right (he0 u hu) (hin j)
    have h2 : (1 - e u) / 101 * (10 * (1 + ε) + κ) ≤ (1 - e u) / 101 * (11 + 10 * ε) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg (sub_nonneg.2 (he1 u hu)) (by norm_num))
    linarith
  -- no crossing of `1 + ε`
  have hall : ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ v ∈ Icc sIn s₁, ∀ j, f j v ≤ 1 + ε := by
    intro ε hε hε1
    by_contra hcon
    push Not at hcon
    set T := Icc sIn s₁ ∩ ⋃ j, f j ⁻¹' Ici (1 + ε) with hT
    have hTc : IsClosed T := by
      rw [hT, inter_iUnion]
      exact isClosed_iUnion_of_finite fun j => (hf j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    obtain ⟨v₀, hv₀, j₀, hj₀⟩ := hcon
    have hTne : T.Nonempty := ⟨v₀, hv₀, mem_iUnion.2 ⟨j₀, hj₀.le⟩⟩
    have hTb : BddBelow T := ⟨sIn, fun w hw => hw.1.1⟩
    have hτ := hTc.csInf_mem hTne hTb
    set τ := sInf T
    obtain ⟨hτI, hτU⟩ := hτ
    obtain ⟨j₁, hj₁⟩ := mem_iUnion.1 hτU
    have hj₁' : 1 + ε ≤ f j₁ τ := hj₁
    have hlt : sIn < τ := by
      refine lt_of_le_of_ne hτI.1 fun h => ?_
      rw [← h] at hj₁'
      linarith [hin j₁]
    have hbelow : ∀ v ∈ Ico sIn τ, ∀ j, f j v ≤ 1 + ε := by
      intro v hv j
      by_contra hv'
      push Not at hv'
      have : τ ≤ v := csInf_le hTb ⟨⟨hv.1, hv.2.le.trans hτI.2⟩, mem_iUnion.2 ⟨j, hv'.le⟩⟩
      exact absurd hv.2 (not_lt.2 this)
    have hτle := le_on_Icc_of_Ico hf hτI.2 hlt hbelow
    have h := hval ε hε hε1 τ hτI hτle j₁
    have he1' := he1 τ hτI
    have he0' := he0 τ hτI
    nlinarith
  intro t ht j
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  set ε := min (δ / 10) (1 / 2) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hεδ : 10 * ε ≤ δ := by
    have := min_le_left (δ / 10) (1 / 2)
    linarith
  have h := hval ε hε hε1 t ht (fun v hv => hall ε hε hε1 v ⟨hv.1, hv.2.trans ht.2⟩) j
  have he1' := he1 t ht
  have he0' := he0 t ht
  have : (1 - e t) / 101 * (10 * ε) ≤ δ := by
    have h1 : (1 - e t) / 101 ≤ 1 := by linarith
    nlinarith
  linarith

end Crossing

end QD.Lib.Moment
