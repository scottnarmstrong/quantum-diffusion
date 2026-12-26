module

public import QD.Proofs.RandomLocal.ThreeScale

/-!
# Theorem 3 for one sample

If the event `PrepGood` of Proposition 3.8 holds for all large integers `n`,
then for all `C_supp, T ≥ 0` and widths `δ_r → 0` with `r² δ_r → ∞`: with `R = max(1, √T, C_supp)` and `n = ⌈R r⌉`,
eventually `δ_r ∈ [n⁻², δ₀]`, `n/r ≤ R + 1`, and the integer-scale bounds (`three_at_scale`) tend to zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo

variable {M : ℕ}

/-- The conclusion of Theorem 3 for one calculus `Φ`. -/
def ThreeClause (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (l : ℕ) (a b : ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) :
    Prop :=
  ∀ Csupp T : ℝ, 0 ≤ Csupp → 0 ≤ T →
  ∀ δ : ℝ → ℝ, (∀ r : ℝ, 0 < r → 0 < δ r) → Tendsto δ atTop (𝓝 0) →
    Tendsto (fun r : ℝ => r ^ 2 * δ r) atTop atTop →
    (∀ᶠ r in atTop, ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
        0 < filterMass Φ χ E (δ r) ψ ∧
        ∀ t : ℝ, |t| ≤ T → HasFiniteSqDisplacement M (filteredState Φ χ E (δ r) r t ψ) x₀) ∧
    (∀ ε > 0, ∀ᶠ r in atTop, ∀ E ∈ Set.Icc a b, ∀ x₀ : Site, Site.norm x₀ ≤ Csupp * r →
      ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ → ∀ t : ℝ, |t| ≤ T →
        dBL (positionLaw Φ χ E (δ r) r t ψ) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤ ε ∧
        matOpNorm ((r ^ 2 * filterMass Φ χ E (δ r) ψ)⁻¹ •
            secondMomentMatrix M (filteredState Φ χ E (δ r) r t ψ) x₀ - (2 * |t|) • D E) ≤ ε)

theorem ceil_le_succ_mul {R r : ℝ} (hR : 0 ≤ R) (hr : 1 ≤ r) : (⌈R * r⌉₊ : ℝ) ≤ (R + 1) * r := by
  have := Nat.ceil_lt_add_one (by positivity : 0 ≤ R * r)
  linarith

theorem exists_bound_on_Icc {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDc : Continuous D) (a b : ℝ) :
    ∃ Dmax : ℝ, 0 ≤ Dmax ∧ ∀ E ∈ Set.Icc a b, ‖D E‖ ≤ Dmax := by
  have hc : Continuous fun E => ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (D E)‖ :=
    (continuous_toEuclideanCLM.comp hDc).norm
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc a b) hc.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun E hE => ?_⟩
  have h := hK E hE
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at h
  exact h.trans (le_max_left _ _)

/-- **Theorem 3 for one sample.** -/
theorem three_sample (hMeas : BorelCalculusMeasures.Stmt) (hUni : UnitaryGroup.Stmt) {T₀ : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T₀ Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hDm : Measurable D) (hDc : Continuous D) (hpsd : ∀ s, (D s).PosSemidef) {a b δ₀ : ℝ} (hδ₀ : 0 < δ₀) {l : ℕ}
    {c C K : ℝ} (hc0 : 0 < c) (hK : 0 ≤ K) (hgood : ∀ᶠ n : ℕ in atTop, PrepGood Φ χ a b δ₀ l D c C K n) :
    ThreeClause Φ χ l a b D := by
  intro Csupp T hCs hT δ hδpos hδ0 hδinf
  set R : ℝ := max 1 (max (Real.sqrt T) Csupp)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hRC : Csupp ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hRT : T ≤ R ^ 2 := by
    have : Real.sqrt T ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    calc T = Real.sqrt T ^ 2 := (Real.sq_sqrt hT).symm
      _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg T) this 2
  set nr : ℝ → ℕ := fun r => ⌈R * r⌉₊
  have hn1 : ∀ r, R * r ≤ nr r := fun r => Nat.le_ceil _
  have htend : Tendsto nr atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
  have hgood' : ∀ᶠ r in atTop, PrepGood Φ χ a b δ₀ l D c C K (nr r) := htend.eventually hgood
  have hnδ : Tendsto (fun r => ((nr r : ℕ) : ℝ) ^ 2 * δ r) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ hδinf
    filter_upwards [eventually_gt_atTop 0] with r hr
    have h1 : r ≤ nr r := le_trans (le_mul_of_one_le_left hr.le hR1) (hn1 r)
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le h1 2) (hδpos r hr).le
  have hB : Tendsto (fun r => C / Real.sqrt (((nr r : ℕ) : ℝ) ^ 2 * δ r) + K * ((nr r : ℕ) : ℝ) ^ (-c)) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun r => C / Real.sqrt (((nr r : ℕ) : ℝ) ^ 2 * δ r)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp hnδ)
    have h2 : Tendsto (fun r => K * ((nr r : ℕ) : ℝ) ^ (-c)) atTop (𝓝 0) := by
      simpa using ((tendsto_rpow_neg_atTop hc0).comp (tendsto_natCast_atTop_atTop.comp htend)).const_mul K
    simpa using h1.add h2
  have hδin : ∀ᶠ r in atTop, δ r ∈ Set.Icc (((nr r : ℕ) : ℝ) ^ 2)⁻¹ δ₀ ∧ 1 ≤ r := by
    filter_upwards [hnδ.eventually_ge_atTop 1, (tendsto_order.1 hδ0).2 δ₀ hδ₀, eventually_ge_atTop 1]
      with r h1 h2 h3
    have hn0 : (0 : ℝ) < nr r := lt_of_lt_of_le (mul_pos (by linarith) (by linarith)) (hn1 r)
    refine ⟨⟨?_, h2.le⟩, h3⟩
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact h1
  obtain ⟨Dmax, hDmax0, hDmax⟩ := exists_bound_on_Icc hDc a b
  refine ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [hgood', hδin] with r hg hδr
    intro E hE x₀ hx₀ ψ hψ
    have hr : 0 < r := by linarith [hδr.2]
    have hx₀n : Site.norm x₀ ≤ nr r := hx₀.trans ((mul_le_mul_of_nonneg_right hRC hr.le).trans (hn1 r))
    refine ⟨(hg E hE (δ r) hδr.1 x₀ hx₀n 0 (by simp) ψ hψ).1, fun t ht => ?_⟩
    obtain ⟨ht', heq⟩ := abs_rescaled_time_le hr (by linarith) hRT (hn1 r) ht
    rw [filteredState_rescale Φ χ E (δ r) heq ψ]
    exact hasFiniteSqDisplacement_of_lintegral (lt_of_lt_of_le (mul_pos (by linarith) hr) (hn1 r))
      (hg E hE (δ r) hδr.1 x₀ hx₀n _ ht' ψ hψ).2.1 x₀
  · set K' : ℝ := 8 * (K + 1) + (2 * Dmax) ^ 2 * ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3
    have hK' : 0 ≤ K' := by
      have : 0 ≤ ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3 := integral_nonneg fun x => by positivity
      positivity
    set L : ℝ := max 2 (Real.sqrt (36 * (R + 1) ^ 2 * K' / ε))
    have hL : 2 ≤ L := le_max_left _ _
    have hL2 : 36 * (R + 1) ^ 2 * K' / ε ≤ L ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ 36 * (R + 1) ^ 2 * K' / ε)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
    set εd : ℝ := ε / (18 * (R + 1) ^ 2 * L ^ 2 + 1)
    have hεd : 0 < εd := by positivity
    have hεd1 : (18 * (R + 1) ^ 2 * L ^ 2 + 1) * εd = ε := by
      simp only [εd]; field_simp
    obtain ⟨η, hη, hmod⟩ := exists_sqrt_modulus hDc hpsd (a - δ₀) (b + δ₀) (ε := εd / 2) (by positivity)
    filter_upwards [hgood', hδin, (tendsto_order.1 hB).2 (εd / 2) (by positivity),
      (tendsto_order.1 hδ0).2 η hη] with r hg hδr hBr hηr
    intro E hE x₀ hx₀ ψ hψ t ht
    have hr : 0 < r := by linarith [hδr.2]
    have hδ0' : 0 < δ r := hδpos r hr
    have hmod' : ∀ s ∈ Set.Icc (E - δ r) (E + δ r), ∀ c' : ℝ, 0 ≤ c' → c' ≤ 2 →
        2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c' • D s)) -
          Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c' • D E))‖ ≤ εd / 2 := by
      intro s hs c' hc1 hc2
      have hd := hδr.1.2
      refine hmod E ⟨by linarith [hE.1], by linarith [hE.2]⟩ s ⟨by linarith [hs.1, hE.1], by linarith [hs.2, hE.2]⟩
        ?_ c' hc1 hc2
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    obtain ⟨-, -, hd, hsm⟩ := three_at_scale hMeas hUni hΦ hχ hc hsupp hDm hpsd hK hg hr hR1 hRT hRC (hn1 r)
      hδr.1 hE hx₀ hψ ht hmod' (hDmax E hE) hL
    have hnr : ((nr r : ℕ) : ℝ) / r ≤ R + 1 := by
      rw [div_le_iff₀ hr]; exact ceil_le_succ_mul (by linarith) hδr.2
    have hnr0 : 0 ≤ ((nr r : ℕ) : ℝ) / r := by positivity
    set B := C / Real.sqrt (((nr r : ℕ) : ℝ) ^ 2 * δ r) + K * ((nr r : ℕ) : ℝ) ^ (-c)
    have hBε : B + εd / 2 ≤ εd := by linarith
    have hL0 : 0 < L ^ 2 := by positivity
    have hX : 9 * (L ^ 2 * (B + εd / 2) + 2 / L ^ 2 * K') ≤ 9 * (L ^ 2 * εd + 2 / L ^ 2 * K') := by
      have := mul_le_mul_of_nonneg_left hBε (sq_nonneg L)
      linarith
    have hK'L : (R + 1) ^ 2 * (9 * (2 / L ^ 2 * K')) ≤ ε / 2 := by
      rw [div_le_iff₀ hε] at hL2
      have e : (R + 1) ^ 2 * (9 * (2 / L ^ 2 * K')) = 18 * (R + 1) ^ 2 * K' / L ^ 2 := by
        field_simp
        ring
      rw [e, div_le_iff₀ hL0]
      linarith
    have hR1' : (R + 1) ^ 2 * (9 * (L ^ 2 * εd)) ≤ ε / 2 := by
      have e : (18 * (R + 1) ^ 2 * L ^ 2 + 1) * εd / 2 - (R + 1) ^ 2 * (9 * (L ^ 2 * εd)) = εd / 2 := by ring
      rw [← hεd1]
      linarith
    have hRε : (R + 1) * εd ≤ ε := by
      have h4 : 4 ≤ L ^ 2 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 2)
      have hA : R + 1 ≤ (R + 1) ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      have hB : (R + 1) ^ 2 * 1 ≤ (R + 1) ^ 2 * (18 * L ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
      have e : 18 * (R + 1) ^ 2 * L ^ 2 = (R + 1) ^ 2 * (18 * L ^ 2) := by ring
      have h1 : R + 1 ≤ 18 * (R + 1) ^ 2 * L ^ 2 + 1 := by rw [e]; linarith
      calc (R + 1) * εd ≤ (18 * (R + 1) ^ 2 * L ^ 2 + 1) * εd := mul_le_mul_of_nonneg_right h1 hεd.le
        _ = ε := hεd1
    refine ⟨?_, ?_⟩
    · calc _ ≤ _ := hd
        _ ≤ ((nr r : ℕ) : ℝ) / r * εd := mul_le_mul_of_nonneg_left hBε hnr0
        _ ≤ (R + 1) * εd := mul_le_mul_of_nonneg_right hnr hεd.le
        _ ≤ ε := hRε
    · have hsq : (((nr r : ℕ) : ℝ) / r) ^ 2 ≤ (R + 1) ^ 2 := pow_le_pow_left₀ hnr0 hnr 2
      have hpos : 0 ≤ 9 * (L ^ 2 * εd + 2 / L ^ 2 * K') := by positivity
      calc _ ≤ _ := hsm
        _ ≤ (((nr r : ℕ) : ℝ) / r) ^ 2 * (9 * (L ^ 2 * εd + 2 / L ^ 2 * K')) :=
          mul_le_mul_of_nonneg_left hX (sq_nonneg _)
        _ ≤ (R + 1) ^ 2 * (9 * (L ^ 2 * εd + 2 / L ^ 2 * K')) := mul_le_mul_of_nonneg_right hsq hpos
        _ = (R + 1) ^ 2 * (9 * (L ^ 2 * εd)) + (R + 1) ^ 2 * (9 * (2 / L ^ 2 * K')) := by ring
        _ ≤ ε := by linarith

end QD.RandomLocal
