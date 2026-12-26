module

public import QD.Statements.M8.M8DetdampingClaim
public import QD.Statements.M2.M2Interp
public import QD.Statements.M3.M3Moment
public import QD.Statements.M3.M3Separated
public import QD.Statements.M1.Continuation
public import QD.Lib.ContMoment
public import QD.Lib.MomentKernel
public import QD.Lib.MomentForcing
public import QD.Lib.Semicircle
public import QD.Lib.DistOppSelf
public import QD.Proofs.M8DetdampingClaim.Reference

/-!
# Proof of claim `M8DetdampingClaim`: damping of the displacement errors along the deterministic continuation

Paper: §13.4, with (13.21) (proof of Lemma 13.8) and its deterministic form proof of Lemma 7.12, §7.6.

* "Proposition 5.9 keeps the normalized operator error at most `Cμ`": the Lipschitz bound (A) of Proposition 5.9
  between the data `(v, X)` and the reference `(v_*𝟙, K⁺_{s₁})` (a Ward pair whose continuation is `K⁺_t`), and
  `distOpp ≥ (τ + η)‖X̄_t - K⁺_t‖ = h(t)^{-2}‖X̄_t - K⁺_t‖`. For an empty cube everything is trivial.
* "There is no stochastic or other error term in (13.21) for this continuation": (7.48) along the deterministic
  continuation with `Δᵢ = 0` (`QD.Lib.Moment.cont_shortened`: `∂ₜX̄ = X̄SX̄`, the forcing (7.50), interpolation (6.14)
  from Lemma 6.4, the walk moments (7.45) from Lemma 7.11 for `h ≤ n` and from `‖Z^{[keᵢ]}‖ ≤ (2n)ᵏ‖Z‖` for
  `h > n`), with `ε₂ = Cμ₀` so small that the lower moments contribute at most one.
* "It follows by iteration that the three errors remain at most one": the first crossing of `1 + ε`
  (`QD.Lib.Moment.crossing`) gives `𝗆ᵢ ≤ e^{-101b} + (11/101)(1 - e^{-101b}) ≤ 1` on the whole interval `[s₁, 1]`.

`μ₀ = min(R₀, ε₂/C)` with `R₀, C` of Proposition 5.9, `h₀ = 1`, and the constant of the operator error is `C`. The stochastic
lemma Lemma 7.12 is not used: its deterministic content is proved here.
-/

public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.M8DetdampingClaim

open QD.Lib.Moment
open QD.Lib.WardRef

theorem proof : QD.M2Interp.Stmt → QD.M3Moment.Stmt → QD.M3Separated.Stmt → QD.Continuation.Stmt →
    QD.M8DetdampingClaim.Stmt := by
  intro hInt _ hSep hCont cstar hc0 hc12 a b ha hab hb
  obtain ⟨R₀, Cc, hR₀, hCc, hcont⟩ := hCont.1 cstar hc0 hc12 a b ha hab hb
  obtain ⟨CI, hCI, hinterp⟩ := interp_moments hInt
  obtain ⟨C₂, hC₂, hwalk⟩ := walk_moments hSep hc0 hc12 ha hab hb le_rfl
  set C₂' : ℝ := max C₂ (2 ^ 200) with hC₂'
  set Cf : ℝ := 4 ^ 200 * 2 ^ 204 * CI * (2 * C₂' + CI + 1) with hCf
  have hCf0 : 0 ≤ Cf := by positivity
  set ε₂ : ℝ := min 1 ((Cf + 1)⁻¹ ^ 200) with hε₂
  have hε₂0 : 0 < ε₂ := lt_min one_pos (by positivity)
  have hε₂1 : ε₂ ≤ 1 := min_le_left _ _
  have hκ : Cf * ε₂ ^ (1 / 200 : ℝ) ≤ 1 := by
    have h1 : ε₂ ^ (1 / 200 : ℝ) ≤ ((Cf + 1)⁻¹ ^ 200) ^ (1 / 200 : ℝ) :=
      Real.rpow_le_rpow hε₂0.le (min_le_right _ _) (by norm_num)
    have h2 : ((Cf + 1)⁻¹ ^ 200) ^ (1 / 200 : ℝ) = (Cf + 1)⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [h2] at h1
    calc Cf * ε₂ ^ (1 / 200 : ℝ) ≤ Cf * (Cf + 1)⁻¹ := mul_le_mul_of_nonneg_left h1 hCf0
      _ ≤ 1 := by
        rw [← div_eq_mul_inv, div_le_one (by linarith)]
        linarith
  refine ⟨min R₀ (ε₂ / Cc), 1, Cc, lt_min hR₀ (div_pos hε₂0 hCc), hCc, ?_⟩
  intro n Λ hΛ c hc hdeg z hz hzre μ hμ hμ₀ s₁ hs0 hs1 hh₀ 𝒢 v X S η m K hgt err Xbar Δ vs hW hd hop herr
  -- the parameters
  have hcnn : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hη : 0 < η := hz
  have hpos : ∀ t : ℝ, t ≤ 1 → 0 < 1 - t + η := fun t ht => by linarith
  have hη1 : η ≤ 1 := by
    have hp := hpos s₁ hs1.le
    have h1 : 1 ≤ heightLength (1 - s₁) η ^ 2 := one_le_pow₀ hh₀
    rw [heightLength_sq hp] at h1
    have h2 : 1 - s₁ + η ≤ 1 := by
      by_contra hcon
      push Not at hcon
      have := inv_lt_one_of_one_lt₀ hcon
      linarith
    linarith
  set A := max |a| |b| with hAdef
  have hA2 : A < 2 := max_lt (abs_lt.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨by linarith, by linarith⟩)
  have hEA : |z.re| ≤ A := abs_le.2 ⟨by have := neg_abs_le a; have := le_max_left |a| |b|; linarith [hzre.1],
      by have := le_abs_self b; have := le_max_right |a| |b|; linarith [hzre.2]⟩
  have hmv : mval z.re η = m := by
    rw [mval_eq]
    exact ite_eq_left_of_eq_true _ _ (eq_true hη)
  have hKb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 →
      IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (t : ℂ) • cplx S) ∧ ‖K t‖ ≤ hgt t ^ 2 := by
    intro t ht0 ht1
    have h := walkKernel_norm_le (Λ := Λ) hEA hA2 hη.le hη1 hcnn hdeg ht0 (hpos t ht1)
    rw [hmv] at h
    exact h
  -- Proposition 5.9 keeps the normalized operator error at most `Cμ`
  have hopt : ∀ t : ℝ, s₁ ≤ t → t ≤ 1 →
      IsUnit (1 - ((t - s₁ : ℝ) : ℂ) • (X * cplx S)) ∧ (hgt t ^ 2)⁻¹ * matOpNorm (Xbar t - K t) ≤ Cc * μ := by
    intro t hst ht1
    rcases isEmpty_or_nonempty Λ with hE | hE
    · refine ⟨isUnit_of_subsingleton _, ?_⟩
      rw [Subsingleton.elim (Xbar t - K t) 0]
      simp only [matOpNorm, map_zero, norm_zero, mul_zero]
      positivity
    · obtain ⟨p⟩ := hE
      obtain ⟨a', ha'⟩ := hΛ
      have hbox : IsBox Λ := by
        have hp : p.1 ∈ cube a' n := ha' ▸ p.2
        rw [cube, box, Finset.mem_Icc] at hp
        exact ⟨_, _, hp.1.trans hp.2, ha'⟩
      obtain ⟨hopp, -⟩ := hcont Λ hbox c hc hdeg 𝒢
      have hA := (hopp z.re z.re η hzre hzre hη.le hη1).1 s₁ t hs0 hst ht1
      have hz₁ : (⟨z.re, η⟩ : ℂ) = z := Complex.eta z
      have hz₂ : (⟨z.re, -η⟩ : ℂ) = conj z := Complex.ext (by simp) (by simp [η])
      simp only [hz₁, hz₂, hη, ↓reduceIte, QD.Lib.Semicircle.scStieltjes_conj] at hA
      have hΔ : ‖Δ‖ = η := by
        change ‖specGap z (conj z)‖ = η
        rw [QD.Lib.OrbSiteFacts.specGap_conj_self, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη]
      obtain ⟨hU, hL⟩ := hA (by rw [hΔ]; linarith)
      have hdR : distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs v X (fun _ => vs) (K s₁) ≤ ENNReal.ofReal R₀ :=
        hd.trans (ENNReal.ofReal_le_ofReal (hμ₀.trans (min_le_left _ _)))
      have hKs := hKb s₁ hs0 hs1.le
      have hKt := hKb t (hs0.trans hst) ht1
      have hWK : WardPair S (1 - s₁) Δ (fun _ => vs) (K s₁) := by
        have hf := (mval_facts hEA hA2 hη.le hη1).2
        rw [hmv] at hf
        have := wardPair_ref (S := S) (QD.Lib.Walk.walkMatrix_row_sum) (QD.Lib.Walk.walkMatrix_symm) hf.2.2.1 hf.1
          hKs.1
        change WardPair S (1 - s₁) (specGap z (conj z)) _ _
        rwa [QD.Lib.OrbSiteFacts.specGap_conj_self]
      have hself : distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs (fun _ => vs) (K s₁) (fun _ => vs) (K s₁) ≤
          ENNReal.ofReal R₀ := by
        rw [QD.Lib.distOpp_self]
        exact zero_le
      have hLip := hL v (fun _ => vs) X (K s₁) hW hWK hdR hself
      rw [continuation_ref S hKs.1 hKt.1] at hLip
      have h1 := (le_distOpp S (cellAverage 𝒢) (1 - t) Δ vs v (fun _ => vs) (Xbar t) (K t)).trans
        (hLip.trans (mul_le_mul_of_nonneg_left hd zero_le))
      rw [← ENNReal.ofReal_mul hCc.le, ENNReal.ofReal_le_ofReal_iff (by positivity), hΔ] at h1
      refine ⟨hU v X hW hdR, ?_⟩
      rw [heightLength_sq (hpos t ht1), inv_inv]
      exact h1
  -- the operator error along the continuation is at most `ε₂ h²`
  have hYn : ∀ t : ℝ, s₁ ≤ t → t ≤ 1 → ‖Xbar t - K t‖ ≤ ε₂ * hgt t ^ 2 := by
    intro t hst ht1
    have h1 := (hopt t hst ht1).2
    have hh : 0 < hgt t ^ 2 := pow_pos (heightLength_pos (hpos t ht1)) 2
    rw [inv_mul_le_iff₀ hh] at h1
    have h2 : Cc * μ ≤ ε₂ := by
      have := mul_le_mul_of_nonneg_left (hμ₀.trans (min_le_right _ _)) hCc.le
      rwa [mul_div_cancel₀ _ hCc.ne'] at this
    calc ‖Xbar t - K t‖ = matOpNorm (Xbar t - K t) := rfl
      _ ≤ hgt t ^ 2 * (Cc * μ) := h1
      _ ≤ hgt t ^ 2 * ε₂ := mul_le_mul_of_nonneg_left h2 hh.le
      _ = ε₂ * hgt t ^ 2 := mul_comm _ _
  -- the walk moments (7.45), for `h ≤ n` from Lemma 7.11 and for `h > n` in the cube
  have hwalk' : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ (i : Fin 3) (k : ℕ), k ≤ 200 →
      ‖dsp i k (K t)‖ ≤ C₂' * hgt t ^ (k + 2) := by
    intro t ht0 ht1 i k hk
    have hh0 : 0 < hgt t := heightLength_pos (hpos t ht1)
    by_cases hn : hgt t ≤ 1 * n
    · have h := hwalk n Λ hΛ c hc hdeg z.re η hzre hη.le hη1 t ht0 (hpos t ht1) hn i k hk
      rw [hmv] at h
      exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_pos hh0 _).le)
    · push Not at hn
      have hle : (2 * n : ℝ) ≤ 2 * hgt t := by linarith
      calc ‖dsp i k (K t)‖ ≤ (2 * n) ^ k * ‖K t‖ := norm_dsp_le_cube hΛ i k (K t)
        _ ≤ (2 * hgt t) ^ k * hgt t ^ 2 :=
            mul_le_mul (pow_le_pow_left₀ (by positivity) hle k) (hKb t ht0 ht1).2 (norm_nonneg _)
              (pow_nonneg (by linarith) _)
        _ = 2 ^ k * hgt t ^ (k + 2) := by ring
        _ ≤ C₂' * hgt t ^ (k + 2) :=
            mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ (by norm_num) hk).trans (le_max_right _ _))
              (pow_pos hh0 _).le
  -- (7.48) along the continuation, with no error term
  have hXb : Xbar s₁ = X := by
    change continuation S (s₁ - s₁) X = X
    simp [continuation]
  have hshort : ∀ u : ℝ, s₁ ≤ u → u ≤ 1 → ∀ mstar : ℝ, mstar ≤ 2 →
      (∀ w ∈ Icc s₁ u, ∀ j, err w j (Xbar w) ≤ mstar) → ∀ i,
      err u i (Xbar u) ≤ Real.exp (-101 * M3.dampingTime hgt s₁ u) * err s₁ i (Xbar s₁) +
        (1 - Real.exp (-101 * M3.dampingTime hgt s₁ u)) / 101 * (10 * mstar + Cf * ε₂ ^ (1 / 200 : ℝ)) := by
    intro u hsu hu1 mstar hm2 hm i
    exact cont_shortened (c := c) (m := m) (η := η) (C₂ := C₂') hcnn hdeg hCI hε₂0 hε₂1
      (fun Y h hh hY hY2 i k hk => hinterp Λ Y h ε₂ hh hε₂0 hε₂1 hY hY2 i k hk) hsu
      (fun w hw => hKb w (hs0.trans hw.1) (hw.2.trans hu1))
      (fun w hw => ⟨hpos w (hw.2.trans hu1), hh₀.trans (heightLength_mono hw.1 (hpos w (hw.2.trans hu1))),
        (hopt w hw.1 (hw.2.trans hu1)).1, hYn w hw.1 (hw.2.trans hu1), hwalk' w (hs0.trans hw.1) (hw.2.trans hu1)⟩)
      hm2 hm i
  -- the first crossing: the three errors remain at most one
  have htd0 : ∀ w ∈ Icc s₁ 1, 0 ≤ M3.dampingTime hgt s₁ w := fun w hw =>
    intervalIntegral.integral_nonneg hw.1 fun _ _ => sq_nonneg _
  have hcross := crossing (f := fun j w => err w j (Xbar w)) (e := fun w => Real.exp (-101 * M3.dampingTime hgt s₁ w))
    (sIn := s₁) (s₁ := 1) (κ := Cf * ε₂ ^ (1 / 200 : ℝ))
    (fun j => cont_moment_continuousOn (fun w hw => ⟨hpos w hw.2, (hopt w hw.1 hw.2).1,
      (hKb w (hs0.trans hw.1) hw.2).1⟩) j)
    (fun j => by
      rw [hXb]
      exact herr j)
    (fun w _ => (Real.exp_pos _).le) (fun w hw => Real.exp_le_one_iff.2 (by linarith [htd0 w hw])) hκ
    (fun u hu mstar hm2 hm j => hshort u hu.1 hu.2 mstar hm2 hm j)
  have hle1 : ∀ t : ℝ, s₁ ≤ t → t ≤ 1 → ∀ i, err t i (Xbar t) ≤ 1 := by
    intro t hst ht1 i
    have h : err t i (Xbar t) ≤ Real.exp (-101 * M3.dampingTime hgt s₁ t) +
        11 / 101 * (1 - Real.exp (-101 * M3.dampingTime hgt s₁ t)) := hcross t ⟨hst, ht1⟩ i
    have he := Real.exp_le_one_iff.2 (by linarith [htd0 t ⟨hst, ht1⟩] : -101 * M3.dampingTime hgt s₁ t ≤ 0)
    linarith
  intro t hst ht1
  refine ⟨(hopt t hst ht1).1, (hopt t hst ht1).2, hle1 t hst ht1, ?_⟩
  intro ustar hu bb i
  have hneg : -(101 * bb) = -101 * M3.dampingTime hgt s₁ t := by
    change -(101 * M3.dampingTime hgt s₁ t) = _
    ring
  rw [hneg]
  have he := Real.exp_le_one_iff.2 (by linarith [htd0 t ⟨hst, ht1⟩] : -101 * M3.dampingTime hgt s₁ t ≤ 0)
  have hc0' : 0 ≤ (1 - Real.exp (-101 * M3.dampingTime hgt s₁ t)) / 101 := div_nonneg (by linarith) (by norm_num)
  rcases le_or_gt ustar 2 with hu2 | hu2
  · have h := hshort t hst ht1 ustar hu2 (fun w hw j => hu w hw.1 hw.2 j) i
    rw [hXb] at h
    have : (1 - Real.exp (-101 * M3.dampingTime hgt s₁ t)) / 101 * (10 * ustar + Cf * ε₂ ^ (1 / 200 : ℝ)) ≤
        (1 - Real.exp (-101 * M3.dampingTime hgt s₁ t)) / 101 * (10 * ustar + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0'
    linarith
  · have h := hshort t hst ht1 1 (by norm_num) (fun w hw j => hle1 w hw.1 (hw.2.trans ht1) j) i
    rw [hXb] at h
    have : (1 - Real.exp (-101 * M3.dampingTime hgt s₁ t)) / 101 * (10 * 1 + Cf * ε₂ ^ (1 / 200 : ℝ)) ≤
        (1 - Real.exp (-101 * M3.dampingTime hgt s₁ t)) / 101 * (10 * ustar + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) hc0'
    linarith

end QD.M8DetdampingClaim
