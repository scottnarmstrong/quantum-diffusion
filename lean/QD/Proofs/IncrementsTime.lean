module

public import QD.Proofs.IncrementsTime.Split
public import QD.Statements.M15.IncrementsTime

/-!
# Lemma 20.4: spatial tails at a prescribed time

The multiplier bound of Lemma 20.3, annealed, gives by Plancherel in time the
average (20.7) over `[-T', T']`; for `|u| ≥ δ⁻¹` the column at the time `u` is split at an intermediate time and
the two factors are cut off at distance `R` (`AvNormClaim`); for `|u| ≤ δ⁻¹` the multiplier bound is applied to the modulated
profiles. Borel calculi are replaced by one calculus per matrix (uniqueness), which is measurable in the matrix.
-/

@[expose] public section

open MeasureTheory UnboundedSpectral
open scoped InnerProductSpace ContDiff ENNReal Real

namespace QD.IncrementsTime

open QD.Lib.ResolventLimit QD.Lib.ColumnParseval QD.Lib.MatrixCalculus QD.Lib.AnnealedLaw QD.Lib.ESym

variable {M : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Mat M}

/-- **The average over the time window** (20.7). -/
lemma averaged (hA : BorelCalculusAlgebra.Stmt) (hF : BorelCalculusFourier.Stmt) (hHm : Measurable H) (k : ℕ)
    (x₀ : Site) {C : ℝ} (hC : 0 ≤ C) {a b L : ℝ} (hL : 1 ≤ L)
    (hcol : ∀ (χ : ℝ → ℝ) (E δ K : ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Icc (-L) L → 0 < δ → δ ≤ 1 →
      (∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) → (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
      ∫⁻ w, mass (wk k x₀) x₀ (psi (H w) (filterFn χ E δ)) ∂P ≤
        ENNReal.ofReal (C * K ^ 2 * δ ^ (1 / 2 - (k : ℝ))))
    {Af : ℝ} (hAf0 : 0 ≤ Af) (hAf : ∀ j ≤ k + 4, ∀ θ, |iteratedDeriv j tf θ| ≤ Af)
    {χ : ℝ → ℝ} {E δ Kp : ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hbulk : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b)
    (hK : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ Kp) {T' : ℝ} (hT : δ⁻¹ ≤ T') :
    ∫⁻ v in Set.Icc (-T') T', ∫⁻ w, mass (wk k x₀) x₀ (psi (H w) (esym v * filterFn χ E δ)) ∂P ≤
      ENNReal.ofReal (16 * π * (L + 1) * C * (2 ^ (k + 4) * Af * Kp) ^ 2 * δ * (T' ^ k * T' * √T')) := by
  set F : ℝ → ℂ := filterFn χ E δ with hFd
  have hFc : Continuous F := continuous_filterFn hχ E δ
  have hFs : HasCompactSupport F := compact_filterFn hs hδ
  have h1T : 1 ≤ T' := (one_le_inv_iff₀.2 ⟨hδ, hδ1⟩).trans hT
  have hT0 : 0 < T' := zero_lt_one.trans_le h1T
  have hTδ : 1 ≤ T' * δ := by
    have m := mul_le_mul_of_nonneg_right hT hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at m
  set K : ℝ := 2 ^ (k + 4) * Af * Kp with hKd
  have hwt : ∀ x, 0 ≤ wk k x₀ x := fun x => zero_le_one.trans (one_le_wk k x₀ x)
  have m1 : EntryMeasurable fun z : Ω × ℝ => psi (H z.1) (esym z.2 * F) := fun i j =>
    (wmeas_esym hA hFc hFs i j).comp (hHm.prodMap measurable_id)
  have m2 : EntryMeasurable fun z : Ω × ℝ => psi (H z.1) ((fun s => (tf (T' * (s - z.2)) : ℂ)) * F) := fun i j =>
    (wmeas_tfsym hA (T' := T') hFc hFs i j).comp (hHm.prodMap measurable_id)
  have mm1 := measurable_mass m1 (wk k x₀) x₀
  have mm2 := measurable_mass m2 (wk k x₀) x₀
  rw [lintegral_lintegral_swap (f := fun v w => mass (wk k x₀) x₀ (psi (H w) (esym v * F)))
    (mm1.comp measurable_swap).aemeasurable]
  have hpl : ∀ w, ∫⁻ v in Set.Icc (-T') T', mass (wk k x₀) x₀ (psi (H w) (esym v * F)) ≤
      ENNReal.ofReal (8 * π * T' ^ 2) *
        ∫⁻ l : ℝ, mass (wk k x₀) x₀ (psi (H w) ((fun s => (tf (T' * (s - l)) : ℂ)) * F)) := by
    intro w
    refine lintegral_mass_le (S := fun v => psi (H w) (esym v * F))
      (T := fun l => psi (H w) ((fun s => (tf (T' * (s - l)) : ℂ)) * F))
      (fun i j => (wmeas_esym hA hFc hFs i j).comp measurable_prodMk_left)
      (fun i j => (wmeas_tfsym hA (T' := T') hFc hFs i j).comp measurable_prodMk_left)
      hwt x₀ fun i j => entry_window hA hF hT0 hFc hFs (H w) i j
  refine (lintegral_mono hpl).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_lintegral_swap (f := fun w l => mass (wk k x₀) x₀
      (psi (H w) ((fun s => (tf (T' * (s - l)) : ℂ)) * F))) mm2.aemeasurable]
  set W : Set ℝ := Set.Icc (E - (L + 1) * δ) (E + (L + 1) * δ) with hW
  set Bd : ℝ := C * K ^ 2 * (T' ^ k * √T'⁻¹) with hBd
  have hin : ∀ l : ℝ, ∫⁻ w, mass (wk k x₀) x₀ (psi (H w) ((fun s => (tf (T' * (s - l)) : ℂ)) * F)) ∂P ≤
      W.indicator (fun _ => ENNReal.ofReal Bd) l := by
    intro l
    by_cases hl : l ∈ W
    swap
    · have e0 : (fun s => (tf (T' * (s - l)) : ℂ)) * F = (0 : ℂ) • F := by
        funext s
        rw [Pi.mul_apply, zero_smul, Pi.zero_apply]
        by_contra hne
        have h1 : tf (T' * (s - l)) ≠ 0 := fun h0 => hne (by rw [h0, Complex.ofReal_zero, zero_mul])
        have h2 := abs_le_of_filterFn_ne_zero hs hδ (right_ne_zero_of_mul hne)
        have h3 := abs_le_of_tf_ne_zero h1
        rw [abs_mul, abs_of_pos hT0] at h3
        have h4 : |s - l| ≤ δ := by
          have m := mul_le_mul_of_nonneg_left h3 hδ.le
          have m' := mul_le_mul_of_nonneg_right hTδ (abs_nonneg (s - l))
          nlinarith only [m, m', hδ]
        have h5 : |l - E| ≤ (L + 1) * δ := by
          have t := abs_sub_le l s E
          rw [abs_sub_comm l s] at t
          linarith only [t, h2, h4]
        have h6 := abs_le.1 h5
        exact hl ⟨by linarith only [h6.1], by linarith only [h6.2]⟩
      have e1 : ∀ w, mass (wk k x₀) x₀ (psi (H w) ((fun s => (tf (T' * (s - l)) : ℂ)) * F)) = 0 := by
        intro w
        have z : (0 : ℂ) • psi (H w) F = 0 := zero_smul ℂ (psi (H w) F)
        rw [e0, psi_smul hA (bdd_of_compact hFc hFs), z]
        unfold mass
        simp only [hsNorm_siteBlock_sq, zero_apply, inner_zero_right, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, ENNReal.ofReal_zero,
          tsum_zero]
      simp only [e1, lintegral_zero]
      exact zero_le
    rw [Set.indicator_of_mem hl]
    set aff : ℝ → ℝ := fun θ => (l - E) / δ + (T' * δ)⁻¹ * θ with haff
    set g : ℝ → ℝ := fun θ => tf θ * χ (aff θ) with hg
    have haffc : ContDiff ℝ ∞ aff := contDiff_const.add (contDiff_const.mul contDiff_id)
    have hχa : ContDiff ℝ ∞ fun θ => χ (aff θ) := hχ.comp haffc
    have hgs : ContDiff ℝ ∞ g := contDiff_tf.mul hχa
    have ef : (fun s => (tf (T' * (s - l)) : ℂ)) * F = filterFn g l T'⁻¹ := by
      funext s
      have e1 : (s - l) / T'⁻¹ = T' * (s - l) := by rw [div_inv_eq_mul, mul_comm]
      have e2 : aff (T' * (s - l)) = (s - E) / δ := by
        rw [haff]
        dsimp only
        field_simp
        ring
      rw [Pi.mul_apply, hFd, filterFn, filterFn, e1, hg]
      dsimp only
      rw [e2, Complex.ofReal_mul]
    have hsg : tsupport g ⊆ Set.Icc (-L) L := by
      refine (tsupport_mul_subset_left (f := tf) (g := fun θ => χ (aff θ))).trans ?_
      rw [tsupport_tf]
      intro θ hθ
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hθ
      have m := abs_le.1 hθ
      exact ⟨by linarith only [m.1, hL], by linarith only [m.2, hL]⟩
    have hbg : ∀ θ ∈ tsupport g, l + T'⁻¹ * θ ∈ Set.Icc a b := by
      intro θ hθ
      have h1 : θ ∈ tsupport fun θ => χ (aff θ) := tsupport_mul_subset_right (f := tf) hθ
      have h2 : aff θ ∈ tsupport χ := tsupport_comp_subset_preimage χ haffc.continuous h1
      have e : E + δ * aff θ = l + T'⁻¹ * θ := by
        rw [haff]
        dsimp only
        field_simp
        ring
      rw [← e]
      exact hbulk _ h2
    have ha1 : |(T' * δ)⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.2 (mul_pos hT0 hδ))]
      exact inv_le_one_of_one_le₀ hTδ
    have hKg : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i g θ| ≤ K := by
      refine abs_iteratedDeriv_mul_le contDiff_tf hχa hAf0 (fun j hj θ _ => hAf j hj θ) fun j hj θ => ?_
      exact abs_iteratedDeriv_affine_le hχ ((l - E) / δ) ha1 (hK j hj) θ
    have k1 := hcol g l T'⁻¹ K hgs hsg (inv_pos.2 hT0) (inv_le_one_of_one_le₀ h1T) hbg hKg
    rw [ef]
    refine k1.trans (le_of_eq ?_)
    have e : T'⁻¹ ^ (1 / 2 - (k : ℝ)) = T' ^ k * √T'⁻¹ := by
      rw [Real.rpow_sub (inv_pos.2 hT0), Real.rpow_natCast, ← Real.sqrt_eq_rpow, inv_pow, div_inv_eq_mul, mul_comm]
    rw [e]
  refine (mul_le_mul_right (lintegral_mono hin) _).trans ?_
  have hWm : MeasurableSet W := measurableSet_Icc
  rw [lintegral_indicator_const hWm, hW, Real.volume_Icc]
  have hBd0 : 0 ≤ Bd := mul_nonneg (mul_nonneg hC (sq_nonneg _))
    (mul_nonneg (pow_nonneg hT0.le _) (Real.sqrt_nonneg _))
  rw [← ENNReal.ofReal_mul hBd0, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have e : T' ^ 2 * √T'⁻¹ = T' * √T' := by
    have hs0 : √T' ≠ 0 := (Real.sqrt_pos.2 hT0).ne'
    have h2 : √T' * √T' = T' := Real.mul_self_sqrt hT0.le
    rw [Real.sqrt_inv]
    field_simp
    linear_combination (-1 : ℝ) * h2
  have e2 : 8 * π * T' ^ 2 * (Bd * (E + (L + 1) * δ - (E - (L + 1) * δ))) =
      16 * π * (L + 1) * C * K ^ 2 * δ * T' ^ k * (T' ^ 2 * √T'⁻¹) := by
    rw [hBd]
    ring
  rw [e2, e]
  ring

omit [IsProbabilityMeasure P] in
/-- The bounds for a modulated profile `c₀ (φ₁χ(H) - i φ₂χ(H))`. -/
lemma mod_le (hA : BorelCalculusAlgebra.Stmt) (hHm : Measurable H) (k : ℕ) (x₀ : Site) {C : ℝ} (hC : 0 ≤ C)
    {a b L : ℝ}
    (hcol : ∀ (χ : ℝ → ℝ) (E δ K : ℝ), ContDiff ℝ ∞ χ → tsupport χ ⊆ Set.Icc (-L) L → 0 < δ → δ ≤ 1 →
      (∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b) → (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ K) →
      ∫⁻ w, mass (wk k x₀) x₀ (psi (H w) (filterFn χ E δ)) ∂P ≤
          ENNReal.ofReal (C * K ^ 2 * δ ^ (1 / 2 - (k : ℝ))) ∧
        ∫⁻ w, mass (fun _ => 1) x₀ (psi (H w) (filterFn χ E δ)) ∂P ≤ ENNReal.ofReal (C * K ^ 2 * δ))
    {χ φ₁ φ₂ : ℝ → ℝ} {E δ Kp A : ℝ} (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hbulk : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b)
    (hK : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ Kp) (hφ₁ : ContDiff ℝ ∞ φ₁) (hφ₂ : ContDiff ℝ ∞ φ₂)
    (hA0 : 0 ≤ A) (hb₁ : ∀ j ≤ k + 4, ∀ θ ∈ tsupport χ, |iteratedDeriv j φ₁ θ| ≤ A)
    (hb₂ : ∀ j ≤ k + 4, ∀ θ ∈ tsupport χ, |iteratedDeriv j φ₂ θ| ≤ A) {c₀ : ℂ} (hc₀ : ‖c₀‖ ≤ 1) {G : ℝ → ℂ}
    (hG : G = c₀ • (filterFn (fun θ => φ₁ θ * χ θ) E δ +
      (-Complex.I) • filterFn (fun θ => φ₂ θ * χ θ) E δ)) {R : ℝ} (hR : 1 ≤ R) :
    ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G) ∂P ≤
        ENNReal.ofReal (4 * C * (2 ^ (k + 4) * A * Kp) ^ 2 * δ) ∧
      ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G) ∂P ≤
        ENNReal.ofReal (4 * C * (2 ^ (k + 4) * A * Kp) ^ 2 * δ ^ (1 / 2 - (k : ℝ)) * (R ^ (2 * k))⁻¹) := by
  set K : ℝ := 2 ^ (k + 4) * A * Kp with hKd
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have prof : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ j ≤ k + 4, ∀ θ ∈ tsupport χ, |iteratedDeriv j φ θ| ≤ A) →
      (ContDiff ℝ ∞ fun θ => φ θ * χ θ) ∧ (tsupport (fun θ => φ θ * χ θ) ⊆ tsupport χ) ∧
        ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i (fun θ => φ θ * χ θ) θ| ≤ K := fun φ hφ hb =>
    ⟨hφ.mul hχ, tsupport_mul_subset_right (f := φ), abs_iteratedDeriv_mul_le hφ hχ hA0 hb hK⟩
  obtain ⟨c1, s1, K1⟩ := prof φ₁ hφ₁ hb₁
  obtain ⟨c2, s2, K2⟩ := prof φ₂ hφ₂ hb₂
  set F₁ := filterFn (fun θ => φ₁ θ * χ θ) E δ with hF₁
  set F₂ := filterFn (fun θ => φ₂ θ * χ θ) E δ with hF₂
  have h1 := hcol _ E δ K c1 (s1.trans hs) hδ hδ1 (fun θ hθ => hbulk θ (s1 hθ)) K1
  have h2 := hcol _ E δ K c2 (s2.trans hs) hδ hδ1 (fun θ hθ => hbulk θ (s2 hθ)) K2
  rw [← hF₁] at h1
  rw [← hF₂] at h2
  have b1 : Bdd F₁ := bdd_of_compact (continuous_filterFn c1 E δ) (compact_filterFn (s1.trans hs) hδ)
  have b2 : Bdd F₂ := bdd_of_compact (continuous_filterFn c2 E δ) (compact_filterFn (s2.trans hs) hδ)
  have m1 : EntryMeasurable fun w => psi (H w) F₁ := fun i j =>
    (wmeas_psi (continuous_filterFn c1 E δ) (compact_filterFn (s1.trans hs) hδ) i j).comp hHm
  have m2 : EntryMeasurable fun w => psi (H w) F₂ := fun i j =>
    (wmeas_psi (continuous_filterFn c2 E δ) (compact_filterFn (s2.trans hs) hδ) i j).comp hHm
  have b2' : Bdd ((-Complex.I) • F₂) := by
    obtain ⟨hm, B, hB⟩ := b2
    refine ⟨hm.const_smul _, B, fun s => ?_⟩
    rw [Pi.smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact hB s
  have b3 : Bdd (F₁ + (-Complex.I) • F₂) := by
    obtain ⟨hm, B, hB⟩ := b1
    obtain ⟨hm', B', hB'⟩ := b2'
    exact ⟨hm.add hm', B + B', fun s => (norm_add_le _ _).trans (add_le_add (hB s) (hB' s))⟩
  have hsq : ∀ (w : Ω) (x : Site), hsNorm (siteBlock M (psi (H w) G) x x₀) ^ 2 ≤
      2 * (hsNorm (siteBlock M (psi (H w) F₁) x x₀) ^ 2 + hsNorm (siteBlock M (psi (H w) F₂) x x₀) ^ 2) := by
    intro w x
    refine hsNorm_sq_le_two fun o o' => ?_
    have e : ent (psi (H w) G) (x, o) (x₀, o') =
        c₀ * (ent (psi (H w) F₁) (x, o) (x₀, o') + (-Complex.I) * ent (psi (H w) F₂) (x, o) (x₀, o')) := by
      rw [hG, psi_smul hA b3, psi_add hA b1 b2', psi_smul hA b2]
      simp only [ent, smul_apply, add_apply, inner_smul_right, inner_add_right]
    rw [e, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) hc₀).trans ((norm_add_le _ _).trans_eq ?_)
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
  have key : ∀ (wt wt' : Site → ℝ) (α B : ℝ), 0 ≤ α → 0 ≤ B → (∀ x, 0 ≤ wt' x) →
      (∀ (w : Ω) (x : Site), tailW R x₀ x * hsNorm (siteBlock M (psi (H w) G) x x₀) ^ 2 ≤
        α * (wt' x * hsNorm (siteBlock M (psi (H w) F₁) x x₀) ^ 2 +
          wt' x * hsNorm (siteBlock M (psi (H w) F₂) x x₀) ^ 2)) →
      ∫⁻ w, mass wt' x₀ (psi (H w) F₁) ∂P ≤ ENNReal.ofReal B →
      ∫⁻ w, mass wt' x₀ (psi (H w) F₂) ∂P ≤ ENNReal.ofReal B →
      ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G) ∂P ≤ ENNReal.ofReal (α * (B + B)) := by
    intro wt wt' α B hα hB hwt' h e1 e2
    refine (lintegral_mono fun w => mass_le_two hα hwt' hwt' (h w)).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left (measurable_mass m1 _ _),
      ENNReal.ofReal_mul hα, ENNReal.ofReal_add hB hB]
    exact mul_le_mul_right (add_le_add e1 e2) _
  have hCK : 0 ≤ C * K ^ 2 := mul_nonneg hC (sq_nonneg _)
  constructor
  · refine (key (fun _ => 1) (fun _ => 1) 2 (C * K ^ 2 * δ) zero_le_two (mul_nonneg hCK hδ.le)
      (fun _ => zero_le_one) (fun w x => ?_) h1.2 h2.2).trans (le_of_eq ?_)
    · rw [one_mul, one_mul]
      exact (mul_le_of_le_one_left (sq_nonneg _) (tailW_le_one R x₀ x)).trans (hsq w x)
    · congr 1
      ring
  · have hr : 0 ≤ (R ^ (2 * k))⁻¹ := inv_nonneg.2 (pow_nonneg hR0.le _)
    refine (key (wk k x₀) (wk k x₀) (2 * (R ^ (2 * k))⁻¹) (C * K ^ 2 * δ ^ (1 / 2 - (k : ℝ)))
      (mul_nonneg zero_le_two hr) (mul_nonneg hCK (Real.rpow_nonneg hδ.le _))
      (fun x => zero_le_one.trans (one_le_wk k x₀ x)) (fun w x => ?_) h1.1 h2.1).trans (le_of_eq ?_)
    · have hwk : 0 ≤ wk k x₀ x := zero_le_one.trans (one_le_wk k x₀ x)
      unfold tailW
      split_ifs with hx
      swap
      · rw [zero_mul]
        exact mul_nonneg (mul_nonneg zero_le_two hr)
          (add_nonneg (mul_nonneg hwk (sq_nonneg _)) (mul_nonneg hwk (sq_nonneg _)))
      rw [one_mul]
      have h3 : 1 ≤ (R ^ (2 * k))⁻¹ * wk k x₀ x := one_le_far k hR0 (by linarith only [hx, hR])
      refine (le_mul_of_one_le_left (sq_nonneg _) h3).trans ?_
      refine (mul_le_mul_of_nonneg_left (hsq w x) (mul_nonneg hr hwk)).trans_eq ?_
      ring
    · congr 1
      ring

/-- From the column mass to the three conclusions about the tail. -/
lemma finish (hHm : Measurable H) {T : Mat M → Hil M →L[ℂ] Hil M} (hT : EntryMeasurable T) {B : ℝ} (hB : ∀ A, ‖T A‖ ≤ B)
    {T' : Ω → Hil M →L[ℂ] Hil M} (hae : ∀ᵐ w ∂P, T' w = T (H w)) (R : ℝ) (x₀ : Site) {bd : ℝ} (hbd : 0 ≤ bd)
    (h : ∫⁻ w, mass (tailW R x₀) x₀ (T (H w)) ∂P ≤ ENNReal.ofReal bd) :
    let tail : (Hil M →L[ℂ] Hil M) → Site → ℝ := fun S x =>
      if 4 * R < Site.norm (x - x₀) then hsNorm (siteBlock M S x x₀) ^ 2 else 0
    (∀ᵐ w ∂P, Summable (tail (T' w))) ∧ Integrable (fun w => (M : ℝ)⁻¹ * ∑' x, tail (T' w) x) P ∧
      ∫ w, (M : ℝ)⁻¹ * ∑' x, tail (T' w) x ∂P ≤ bd := by
  intro tail
  have htail : ∀ S x, tail S x = tailW R x₀ x * hsNorm (siteBlock M S x x₀) ^ 2 := by
    intro S x
    change (if _ then _ else _) = _
    unfold tailW
    split_ifs
    · rw [one_mul]
    · rw [zero_mul]
  have h0 : ∀ S x, 0 ≤ tail S x := fun S x => by
    rw [htail]
    exact mul_nonneg (tailW_nonneg _ _ _) (sq_nonneg _)
  have hle : ∀ S x, tail S x ≤ hsNorm (siteBlock M S x x₀) ^ 2 := fun S x => by
    rw [htail]
    exact mul_le_of_le_one_left (sq_nonneg _) (tailW_le_one _ _ _)
  have hsum : ∀ S, Summable (tail S) := fun S =>
    Summable.of_nonneg_of_le (h0 S) (hle S) (summable_column S x₀)
  set g : Ω → ℝ := fun w => (M : ℝ)⁻¹ * ∑' x, tail (T (H w)) x with hg
  have hg0 : ∀ w, 0 ≤ g w := fun w => mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (tsum_nonneg (h0 _))
  have hgm : Measurable g := by
    refine (Measurable.tsum fun x => ?_).const_mul _
    simp only [htail]
    exact ((measurable_hsNorm_sq hT x x₀).comp hHm).const_mul _
  have hgi : Integrable g P := by
    refine Integrable.of_bound hgm.aestronglyMeasurable (B ^ 2) (ae_of_all _ fun w => ?_)
    rw [Real.norm_of_nonneg (hg0 w)]
    refine (mul_le_mul_of_nonneg_left ((hsum _).tsum_le_tsum (hle _) (summable_column _ x₀))
      (inv_nonneg.2 (Nat.cast_nonneg _))).trans ((column_le _ x₀).trans ?_)
    exact pow_le_pow_left₀ (norm_nonneg _) (hB _) 2
  have heq : (fun w => (M : ℝ)⁻¹ * ∑' x, tail (T' w) x) =ᵐ[P] g := hae.mono fun w hw => by
    simp only [hg, hw]
  refine ⟨ae_of_all _ fun w => hsum _, hgi.congr heq.symm, ?_⟩
  rw [integral_congr_ae heq]
  refine (ENNReal.ofReal_le_ofReal_iff hbd).1 ?_
  rw [ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hg0)]
  refine le_trans (le_of_eq (lintegral_congr fun w => ?_)) h
  have e : ∀ x, tailW R x₀ x * hsNorm (siteBlock M (T (H w)) x x₀) ^ 2 = tail (T (H w)) x := fun x =>
    (htail _ _).symm
  simp only [hg, mass, e]
  rw [ENNReal.ofReal_mul (inv_nonneg.2 (Nat.cast_nonneg _)), ENNReal.ofReal_tsum_of_nonneg (h0 _) (hsum _)]

/-- The constant of (20.7). -/
noncomputable def avC (k : ℕ) (L C Af K : ℝ) : ℝ :=
  16 * π * (L + 1) * C * (2 ^ (k + 4) * Af * K) ^ 2

lemma avC_nonneg (k : ℕ) {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (Af K : ℝ) : 0 ≤ avC k L C Af K :=
  mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by linarith only [hL])) hC) (sq_nonneg _)

/-- A smooth plateau equal to `1` on the support of `χ`, keeping the support and the bulk condition. -/
lemma plateau_data {k : ℕ} {r K₀ : ℝ}
    (hplat : ∀ S : Set ℝ, ∃ χ₀ : ℝ → ℝ, ContDiff ℝ ∞ χ₀ ∧ (∀ θ ∈ S, χ₀ θ = 1) ∧
      tsupport χ₀ ⊆ Metric.cthickening (3 * r) S ∧ ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ₀ θ| ≤ K₀)
    {mg a b L Lb E δ : ℝ} {χ : ℝ → ℝ} (hmg0 : 0 < mg) (hmg1 : mg ≤ 1) (hr : r = mg / 6) (ha : a = -2 + mg / 2)
    (hb : b = 2 - mg / 2) (hL : L = |Lb| + 2) (hsupp : tsupport χ ⊆ Set.Icc (-Lb) Lb)
    (hsL : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hbulk0 : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc (-2 + mg) (2 - mg)) :
    ∃ χ₀ : ℝ → ℝ, ContDiff ℝ ∞ χ₀ ∧ (∀ θ ∈ tsupport χ, χ₀ θ = 1) ∧ tsupport χ₀ ⊆ Set.Icc (-L) L ∧
      (∀ θ ∈ tsupport χ₀, E + δ * θ ∈ Set.Icc a b) ∧ ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ₀ θ| ≤ K₀ := by
  obtain ⟨χ₀, hχ₀, h1S, hs₀, hK0⟩ := hplat (tsupport χ)
  have hcpt : IsCompact (tsupport χ) := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hsL
  have hr0 : 0 ≤ 3 * r := by linarith only [hr, hmg0]
  have hnear : ∀ θ ∈ tsupport χ₀, ∃ θ' ∈ tsupport χ, |θ - θ'| ≤ mg / 2 := by
    intro θ hθ
    have h := hs₀ hθ
    rw [hcpt.cthickening_eq_biUnion_closedBall hr0] at h
    obtain ⟨θ', hθ', h'⟩ := Set.mem_iUnion₂.1 h
    rw [Metric.mem_closedBall, Real.dist_eq] at h'
    exact ⟨θ', hθ', h'.trans_eq (by rw [hr]; ring)⟩
  refine ⟨χ₀, hχ₀, h1S, fun θ hθ => ?_, fun θ hθ => ?_, hK0⟩
  · obtain ⟨θ', hθ', h'⟩ := hnear θ hθ
    have h1 := abs_le.1 h'
    have h2 := hsupp hθ'
    exact ⟨by linarith only [h1.1, h2.1, hL, le_abs_self Lb, hmg1],
      by linarith only [h1.2, h2.2, hL, le_abs_self Lb, hmg1]⟩
  · obtain ⟨θ', hθ', h'⟩ := hnear θ hθ
    have h1 := hbulk0 θ' hθ'
    have h2 : |δ * (θ - θ')| ≤ mg / 2 := by
      rw [abs_mul, abs_of_pos hδ]
      exact (mul_le_of_le_one_left (abs_nonneg _) hδ1).trans h'
    have h3 := abs_le.1 h2
    have e : E + δ * θ = E + δ * θ' + δ * (θ - θ') := by ring
    rw [e]
    exact ⟨by linarith only [h1.1, h3.1, ha], by linarith only [h1.2, h3.2, hb]⟩

/-- **Long times** (proof of Lemma 20.4). -/
lemma long_le {c : Ω → Cond} (hA : BorelCalculusAlgebra.Stmt) (hF : BorelCalculusFourier.Stmt)
    (hAv : QD.AvNormClaim.Stmt) {μc : Measure Cond} {cstar : ℝ} {Rdep : ℕ}
    (hlaw : IsAdmissibleLaw μc cstar Rdep) (hmap : P.map c = μc) (hH : IsConditionalHamiltonian M P c H)
    (hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w)) {Kc : ℝ} (hKc : 0 ≤ Kc)
    (hcut : ∀ (M : ℕ) (R : ℝ) (T : Hil M →L[ℂ] Hil M), ∃ C : Hil M →L[ℂ] Hil M,
      ‖C‖ ≤ Kc * ‖T‖ ∧ ∀ a b : Site × Fin M, ent C a b = (cutW R a.1 b.1 : ℂ) * ent T a b)
    (k : ℕ) (x₀ : Site) {C : ℝ} (hC : 0 ≤ C) {a b L : ℝ} (hL : 1 ≤ L)
    (colP : ∀ (y : Site) (χ' : ℝ → ℝ) (E' δ' K : ℝ), ContDiff ℝ ∞ χ' → tsupport χ' ⊆ Set.Icc (-L) L → 0 < δ' →
      δ' ≤ 1 → (∀ θ ∈ tsupport χ', E' + δ' * θ ∈ Set.Icc a b) → (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ' θ| ≤ K) →
      ∫⁻ w, mass (wk k y) y (psi (H w) (filterFn χ' E' δ')) ∂P ≤
          ENNReal.ofReal (C * K ^ 2 * δ' ^ (1 / 2 - (k : ℝ))) ∧
        ∫⁻ w, mass (fun _ => 1) y (psi (H w) (filterFn χ' E' δ')) ∂P ≤ ENNReal.ofReal (C * K ^ 2 * δ'))
    {Af : ℝ} (hAf0 : 0 ≤ Af) (hAf : ∀ j ≤ k + 4, ∀ θ, |iteratedDeriv j tf θ| ≤ Af)
    {χ : ℝ → ℝ} {E δ Kp' : ℝ} (hχ : ContDiff ℝ ∞ χ) (hsL : tsupport χ ⊆ Set.Icc (-L) L) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hbulk : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b)
    (hder' : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ Kp') (hKp0 : 0 ≤ Kp') {χ₀ : ℝ → ℝ} {K₀ : ℝ}
    (hχ₀ : ContDiff ℝ ∞ χ₀) (h1S : ∀ θ ∈ tsupport χ, χ₀ θ = 1) (hs₀L : tsupport χ₀ ⊆ Set.Icc (-L) L)
    (hbulk₀ : ∀ θ ∈ tsupport χ₀, E + δ * θ ∈ Set.Icc a b) (hK0 : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ₀ θ| ≤ K₀)
    (hK₀0 : 0 ≤ K₀) {u R : ℝ} (hu' : δ⁻¹ < |u|) (hR0 : 0 < R) :
    ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) (esym u * filterFn χ E δ)) ∂P ≤ ENNReal.ofReal (C * Kp' ^ 2 * δ) ∧
      ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) (esym u * filterFn χ E δ)) ∂P ≤
        ENNReal.ofReal (2 * (Kp' ^ 2 * avC k L C Af K₀ + (Kc * K₀) ^ 2 * avC k L C Af Kp') * δ *
          (√|u| * |u| ^ k * (R ^ (2 * k))⁻¹)) := by
  have hHm : Measurable H := hH.2.1
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  obtain ⟨F, hFd⟩ : ∃ F : ℝ → ℂ, F = filterFn χ E δ := ⟨_, rfl⟩
  rw [← hFd]
  have hFc : Continuous F := hFd ▸ continuous_filterFn hχ E δ
  have hFs : HasCompactSupport F := hFd ▸ compact_filterFn hsL hδ
  have hFn : ∀ s, ‖F s‖ ≤ Kp' := fun s => by
    have k0 := hder' 0 (Nat.zero_le _) ((s - E) / δ)
    rw [iteratedDeriv_zero] at k0
    rw [hFd, filterFn, Complex.norm_real, Real.norm_eq_abs]
    exact k0
  have hFb := bdd_of_compact hFc hFs
  obtain ⟨Cs, hCs⟩ : ∃ Cs : ℝ, Cs = 2 * (Kp' ^ 2 * avC k L C Af K₀ + (Kc * K₀) ^ 2 * avC k L C Af Kp') := ⟨_, rfl⟩
  have hCs0 : 0 ≤ Cs := hCs ▸ mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg (sq_nonneg _) (avC_nonneg k hL0 hC Af _))
      (mul_nonneg (sq_nonneg _) (avC_nonneg k hL0 hC Af _)))
  rw [← hCs]
  have hwhole : ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) (esym u * F)) ∂P ≤ ENNReal.ofReal (C * Kp' ^ 2 * δ) := by
    have h1 : ∀ w, mass (tailW R x₀) x₀ (psi (H w) (esym u * F)) ≤ mass (fun _ => 1) x₀ (psi (H w) F) := by
      intro w
      refine (mass_tail_le_one _ _ _).trans (mass_one_le fun o => ?_)
      rw [← psi_mul hA (bdd_esym u) hFb]
      have n1 : ‖psi (H w) (esym u)‖ ≤ 1 :=
        psi_norm hA (continuous_esym u).measurable zero_le_one (fun s => (QD.Lib.PhaseNorm.norm_phase u s).le) (H w)
      change ‖psi (H w) (esym u) (psi (H w) F (basisVec x₀ o))‖ ≤ ‖psi (H w) F (basisVec x₀ o)‖
      exact ((psi (H w) (esym u)).le_opNorm (psi (H w) F (basisVec x₀ o))).trans
        (mul_le_of_le_one_left (norm_nonneg _) n1)
    have h2 := (colP x₀ χ E δ Kp' hχ hsL hδ hδ1 hbulk hder').2
    rw [← hFd] at h2
    exact (lintegral_mono h1).trans h2
  refine ⟨hwhole, ?_⟩
  set F₀ : ℝ → ℂ := filterFn χ₀ E δ with hF₀d
  have hF₀c : Continuous F₀ := continuous_filterFn hχ₀ E δ
  have hF₀s : HasCompactSupport F₀ := compact_filterFn hs₀L hδ
  have hF₀n : ∀ s, ‖F₀ s‖ ≤ K₀ := fun s => by
    have k0 := hK0 0 (Nat.zero_le _) ((s - E) / δ)
    rw [iteratedDeriv_zero] at k0
    rw [hF₀d, filterFn, Complex.norm_real, Real.norm_eq_abs]
    exact k0
  have hFF : ∀ s, F₀ s * F s = F s := by
    intro s
    by_cases h0 : χ ((s - E) / δ) = 0
    · rw [hFd, filterFn, h0, Complex.ofReal_zero, mul_zero]
    · rw [hF₀d, filterFn, h1S _ (subset_tsupport _ h0), Complex.ofReal_one, one_mul]
  set Y : (ℝ → ℂ) → ℝ → ℝ≥0∞ := fun g t => ∫⁻ w, mass (wk k 0) 0 (psi (H w) (esym t * g)) ∂P with hY
  have hYm : ∀ g : ℝ → ℂ, Continuous g → HasCompactSupport g → Measurable (Y g) := by
    intro g hgc hgs
    have m1 : EntryMeasurable fun z : ℝ × Ω => psi (H z.2) (esym z.1 * g) := fun i j =>
      (wmeas_esym hA hgc hgs i j).comp ((hHm.comp measurable_snd).prodMk measurable_fst)
    exact (measurable_mass m1 (wk k 0) 0).lintegral_prod_right'
  set T : ℝ := |u| with hTd
  have hT0 : 0 < T := (inv_pos.2 hδ).trans hu'
  set X : ℝ := δ * (T ^ k * T * √T) with hX
  have hX0 : 0 ≤ X := mul_nonneg hδ.le (mul_nonneg (mul_nonneg (pow_nonneg hT0.le _) hT0.le)
    (Real.sqrt_nonneg _))
  have hav : ∀ (χ' : ℝ → ℝ) (K : ℝ), ContDiff ℝ ∞ χ' → tsupport χ' ⊆ Set.Icc (-L) L →
      (∀ θ ∈ tsupport χ', E + δ * θ ∈ Set.Icc a b) → (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ' θ| ≤ K) →
      ∫⁻ t in Set.Icc (-T) T, Y (filterFn χ' E δ) t ≤ ENNReal.ofReal (avC k L C Af K * X) := by
    intro χ' K h1 h2 h3 h4
    have m := averaged hA hF hHm k 0 hC hL (fun χ'' E' δ' K' e1 e2 e3 e4 e5 e6 =>
      (colP 0 χ'' E' δ' K' e1 e2 e3 e4 e5 e6).1) hAf0 hAf h1 h2 hδ hδ1 h3 h4 hu'.le
    refine m.trans (le_of_eq ?_)
    rw [avC, hX]
    congr 1
    ring
  have av0 := hav χ₀ K₀ hχ₀ hs₀L hbulk₀ hK0
  have av1 := hav χ Kp' hχ hsL hbulk hder'
  rw [← hF₀d] at av0
  rw [← hFd] at av1
  set α : ℝ := 2 * (R ^ (2 * k))⁻¹ with hα
  have hα0 : 0 ≤ α := mul_nonneg zero_le_two (inv_nonneg.2 (pow_nonneg hR0.le _))
  set Q : ℝ≥0∞ := ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) (esym u * F)) ∂P with hQ
  have hpt : ∀ v, Q ≤ ENNReal.ofReal α * (ENNReal.ofReal (Kp' ^ 2) * Y F₀ (u - v) +
      ENNReal.ofReal ((Kc * K₀) ^ 2) * Y F v) := by
    intro v
    have e : (esym (u - v) * F₀) * (esym v * F) = esym u * F := by
      funext s
      have h1 := esym_add (u - v) v s
      rw [sub_add_cancel] at h1
      rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, mul_mul_mul_comm, h1, hFF]
    have m := split_le (P := P) (c := c) (H := H) hA hAv hlaw hmap hH hgood hKc hcut
      (g₁ := esym (u - v) * F₀) (g₂ := esym v * F) ((continuous_esym _).mul hF₀c) hF₀s.mul_left
      ((continuous_esym _).mul hFc) hFs.mul_left (b₁ := K₀) (b₂ := Kp') hK₀0 hKp0
      (fun s => by
        have n1 : ‖esym (u - v) s‖ = 1 := QD.Lib.PhaseNorm.norm_phase (u - v) s
        rw [Pi.mul_apply, norm_mul, n1, one_mul]
        exact hF₀n s)
      (fun s => by
        have n1 : ‖esym v s‖ = 1 := QD.Lib.PhaseNorm.norm_phase v s
        rw [Pi.mul_apply, norm_mul, n1, one_mul]
        exact hFn s) k hR0 x₀
    rw [e] at m
    exact m
  set I : Set ℝ := Set.uIcc 0 u with hI
  have hIsub : ∀ v ∈ I, v ∈ Set.Icc (-T) T ∧ u - v ∈ Set.Icc (-T) T := by
    intro v hv
    rw [hI, Set.mem_uIcc] at hv
    have h1 := le_abs_self u
    have h2 := neg_abs_le u
    rw [← hTd] at h1 h2
    rcases hv with hv | hv
    · exact ⟨⟨by linarith only [hv.1, hT0], by linarith only [hv.2, h1]⟩,
        ⟨by linarith only [hv.2, hT0], by linarith only [hv.1, h1]⟩⟩
    · exact ⟨⟨by linarith only [hv.1, h2], by linarith only [hv.2, hT0]⟩,
        ⟨by linarith only [hv.2, h2], by linarith only [hv.1, hT0]⟩⟩
  have hvol : volume I = ENNReal.ofReal T := by
    rw [hI, Real.volume_interval, sub_zero]
  have hmF₀ := hYm F₀ hF₀c hF₀s
  have hmF := hYm F hFc hFs
  have i0 : ∫⁻ v in I, Y F₀ (u - v) ≤ ENNReal.ofReal (avC k L C Af K₀ * X) := by
    refine le_trans ?_ av0
    rw [← lintegral_indicator measurableSet_uIcc, ← lintegral_indicator measurableSet_Icc,
      ← lintegral_sub_left_eq_self ((Set.Icc (-T) T).indicator (Y F₀)) u]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ I
    · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (hIsub v hv).2]
    · rw [Set.indicator_of_notMem hv]
      exact zero_le
  have i1 : ∫⁻ v in I, Y F v ≤ ENNReal.ofReal (avC k L C Af Kp' * X) :=
    (lintegral_mono_set fun v hv => (hIsub v hv).1).trans av1
  have hint : Q * ENNReal.ofReal T ≤ ENNReal.ofReal (Cs * X * (R ^ (2 * k))⁻¹) := by
    have h1 : Q * ENNReal.ofReal T = ∫⁻ _ in I, Q := by rw [setLIntegral_const, hvol]
    have hm0 : Measurable fun v => ENNReal.ofReal (Kp' ^ 2) * Y F₀ (u - v) :=
      (hmF₀.comp (measurable_const.sub measurable_id)).const_mul _
    rw [h1]
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left hm0,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right i0 _) (mul_le_mul_right i1 _)) _).trans_eq ?_
    have n0 : 0 ≤ Kp' ^ 2 * (avC k L C Af K₀ * X) := mul_nonneg (sq_nonneg _) (mul_nonneg (avC_nonneg k hL0 hC Af _) hX0)
    have n1 : 0 ≤ (Kc * K₀) ^ 2 * (avC k L C Af Kp' * X) := mul_nonneg (sq_nonneg _) (mul_nonneg (avC_nonneg k hL0 hC Af _) hX0)
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add n0 n1,
      ← ENNReal.ofReal_mul hα0]
    congr 1
    rw [hCs, hα]
    ring
  have n0 : 0 ≤ Cs * δ * (√T * T ^ k * (R ^ (2 * k))⁻¹) := mul_nonneg (mul_nonneg hCs0 hδ.le)
    (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg hT0.le _)) (inv_nonneg.2 (pow_nonneg hR0.le _)))
  have hTne : ENNReal.ofReal T ≠ 0 := (ENNReal.ofReal_pos.2 hT0).ne'
  refine (ENNReal.mul_le_mul_iff_left hTne ENNReal.ofReal_ne_top).1 (hint.trans (le_of_eq ?_))
  rw [← ENNReal.ofReal_mul n0, hX]
  congr 1
  ring

theorem proof : QD.IncrementsColumns.Stmt → QD.PCut.Stmt → QD.AvNormClaim.Stmt →
    UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.BorelCalculusFourier.Stmt →
    UnboundedSpectral.BorelCalculusUnique.Stmt → QD.IncrementsTime.Stmt := by
  intro hCol hPC hAv hA hF hU μc cstar Rdep hlaw margin Lb Kp hm k
  obtain ⟨hμ, hc0, hc1, -, -, -, hell⟩ := id hlaw
  set mg : ℝ := min margin 1 with hmg
  have hmg0 : 0 < mg := lt_min hm one_pos
  have hmg1 : mg ≤ 1 := min_le_right _ _
  set a : ℝ := -2 + mg / 2 with ha
  set b : ℝ := 2 - mg / 2 with hb
  set L : ℝ := |Lb| + 2 with hL
  have hL1 : 1 ≤ L := by linarith only [hL, abs_nonneg Lb]
  set r : ℝ := mg / 6 with hr
  have hr0 : 0 < r := div_pos hmg0 (by norm_num)
  obtain ⟨M₀, hM₀⟩ := column_bound hCol hPC hc0 hc1 (a := a) (b := b) (by linarith only [ha, hmg0])
    (by linarith only [ha, hb, hmg1]) (by linarith only [hb, hmg0]) L k
  obtain ⟨K₀, hK₀0, hplat⟩ := exists_plateau hr0 (k + 4)
  obtain ⟨Kc, hKc, hcut⟩ := exists_cut
  obtain ⟨Af, hAf0, hAf⟩ := exists_tf_bound (k + 4)
  set Kp' : ℝ := max Kp 0 with hKp'
  have hKp0 : 0 ≤ Kp' := le_max_right _ _
  refine ⟨M₀, fun M hM => ?_⟩
  obtain ⟨-, C, hC, hcol⟩ := hM₀ M hM
  set Cs : ℝ := 2 * (Kp' ^ 2 * avC k L C Af K₀ + (Kc * K₀) ^ 2 * avC k L C Af Kp') with hCs
  set Cm : ℝ := 4 * C * (2 ^ (k + 4) * 1 * Kp') ^ 2 with hCm
  set Cd : ℝ := 4 * C * (2 ^ (k + 4) * L * Kp') ^ 2 with hCd
  have hL0 : 0 ≤ L := zero_le_one.trans hL1
  have hCs0 : 0 ≤ Cs := mul_nonneg zero_le_two
    (add_nonneg (mul_nonneg (sq_nonneg _) (avC_nonneg k hL0 hC Af _))
      (mul_nonneg (sq_nonneg _) (avC_nonneg k hL0 hC Af _)))
  have hCm0 : 0 ≤ Cm := mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hCd0 : 0 ≤ Cd := mul_nonneg (mul_nonneg (by norm_num) hC) (sq_nonneg _)
  have hCK : 0 ≤ C * Kp' ^ 2 := mul_nonneg hC (sq_nonneg _)
  have hLK : 0 ≤ L * Kp' := mul_nonneg (zero_le_one.trans hL1) hKp0
  set Cfin : ℝ := C * Kp' ^ 2 + Cs + Cm + Cd + L * Kp' with hCfin
  refine ⟨Cfin, fun Ω _ P c H hP hmap hH Φf hΦ χ E δ hχ hsupp hder hδ hδ1 hadm u x₀ R hR => ?_⟩
  intro Tu mn tail T₁ T₂
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hHm : Measurable H := hH.2.1
  have hsL : tsupport χ ⊆ Set.Icc (-L) L := hsupp.trans (Set.Icc_subset_Icc
    (by linarith only [hL, le_abs_self Lb]) (by linarith only [hL, le_abs_self Lb]))
  have hder' : ∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ θ| ≤ Kp' := fun i hi θ =>
    (hder i hi θ).trans (le_max_left _ _)
  have hbulk0 : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc (-2 + mg) (2 - mg) := by
    intro θ hθ
    have h1 := (hadm θ hθ mg (by rw [abs_of_pos hmg0]; exact min_le_left _ _)).2
    have h2 := (hadm θ hθ (-mg) (by rw [abs_neg, abs_of_pos hmg0]; exact min_le_left _ _)).1
    exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have hbulk : ∀ θ ∈ tsupport χ, E + δ * θ ∈ Set.Icc a b := fun θ hθ => by
    have h := hbulk0 θ hθ
    exact ⟨by linarith only [h.1, ha, hmg0], by linarith only [h.2, hb, hmg0]⟩
  have hgood : ∀ᵐ w ∂P, QD.Lib.ResolventLimit.Good (H w) := by
    refine ae_mem_of_mixture hH measurableSet_good ?_
    rw [hmap]
    exact hell.mono fun cf h => QD.Lib.GoodAe.ae_good_hamLaw hPC hc0 hc1 h.1 h.2 (hM₀ M hM).1
  have ann : ∀ (wt : Site → ℝ) (y : Site) (F : ℝ → ℂ), Continuous F → HasCompactSupport F → ∀ B : ℝ≥0∞,
      (∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
        ∫⁻ A : Mat M, mass wt y (psi A F) ∂hamLaw M cf ≤ B) → ∫⁻ w, mass wt y (psi (H w) F) ∂P ≤ B := by
    intro wt y F hFc hFs B h
    exact annealed (g := fun A => mass wt y (psi A F)) hH hmap (measurable_mass (wmeas_psi hFc hFs) wt y)
      (hell.mono fun cf hh => h cf hh.1 hh.2)
  have colP : ∀ (y : Site) (χ' : ℝ → ℝ) (E' δ' K : ℝ), ContDiff ℝ ∞ χ' → tsupport χ' ⊆ Set.Icc (-L) L → 0 < δ' →
      δ' ≤ 1 → (∀ θ ∈ tsupport χ', E' + δ' * θ ∈ Set.Icc a b) → (∀ i ≤ k + 4, ∀ θ, |iteratedDeriv i χ' θ| ≤ K) →
      ∫⁻ w, mass (wk k y) y (psi (H w) (filterFn χ' E' δ')) ∂P ≤
          ENNReal.ofReal (C * K ^ 2 * δ' ^ (1 / 2 - (k : ℝ))) ∧
        ∫⁻ w, mass (fun _ => 1) y (psi (H w) (filterFn χ' E' δ')) ∂P ≤ ENNReal.ofReal (C * K ^ 2 * δ') := by
    intro y χ' E' δ' K h1 h2 h3 h4 h5 h6
    have hFc := continuous_filterFn h1 E' δ'
    have hFs := compact_filterFn (E := E') h2 h3
    exact ⟨ann _ y _ hFc hFs _ fun cf e1 e2 => (hcol cf e1 e2 y χ' E' δ' K h1 h2 h3 h4 h5 h6).1,
      ann _ y _ hFc hFs _ fun cf e1 e2 => (hcol cf e1 e2 y χ' E' δ' K h1 h2 h3 h4 h5 h6).2⟩
  set F : ℝ → ℂ := filterFn χ E δ with hFd
  have hFc : Continuous F := continuous_filterFn hχ E δ
  have hFs : HasCompactSupport F := compact_filterFn hsL hδ
  have hFn : ∀ s, ‖F s‖ ≤ Kp' := fun s => by
    have k0 := hder' 0 (Nat.zero_le _) ((s - E) / δ)
    rw [iteratedDeriv_zero] at k0
    rw [hFd, filterFn, Complex.norm_real, Real.norm_eq_abs]
    exact k0
  have hFb := bdd_of_compact hFc hFs
  have huniq : ∀ᵐ w ∂P, ∀ f : ℝ → ℂ, Bdd f → Φf w f = psi (H w) f := by
    filter_upwards [hΦ, hgood] with w hw g f hf
    exact (hU (Hil M) _ _ (psi_calc g) f hf.1 hf.2).1 (Φf w) hw
  -- the two operators as functions of `H`
  set G₁ : ℝ → ℂ := esym u * F with hG₁
  set G₂ : ℝ → ℂ := (esym u - fun _ => esym u E) * F with hG₂
  have hG₁c : Continuous G₁ := (continuous_esym u).mul hFc
  have hG₁s : HasCompactSupport G₁ := hFs.mul_left
  have hG₂c : Continuous G₂ := ((continuous_esym u).sub continuous_const).mul hFc
  have hG₂s : HasCompactSupport G₂ := hFs.mul_left
  have hT₁ : ∀ᵐ w ∂P, T₁ w = psi (H w) G₁ := by
    refine huniq.mono fun w h => ?_
    change Φf w (esym u) ∘L Φf w F = _
    rw [h _ (bdd_esym u), h _ hFb, psi_mul hA (bdd_esym u) hFb]
  have hG₂e : G₂ = G₁ + (-(esym u E)) • F := by
    funext s
    simp only [hG₂, hG₁, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hG₁b := bdd_of_compact hG₁c hG₁s
  have hnF : Bdd ((-(esym u E)) • F) := by
    refine ⟨hFc.measurable.const_smul _, Kp', fun s => ?_⟩
    have n1 : ‖esym u E‖ = 1 := QD.Lib.PhaseNorm.norm_phase u E
    rw [Pi.smul_apply, norm_smul, norm_neg, n1, one_mul]
    exact hFn s
  have hc : Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ))) = esym u E := rfl
  have hT₂ : ∀ᵐ w ∂P, T₂ w = psi (H w) G₂ := by
    refine huniq.mono fun w h => ?_
    change (Φf w (esym u) - Complex.exp (-(Complex.I * (u : ℂ) * (E : ℂ))) • ContinuousLinearMap.id ℂ (Hil M)) ∘L
      Φf w F = _
    rw [h _ (bdd_esym u), h _ hFb, hc, ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
      ContinuousLinearMap.id_comp, psi_mul hA (bdd_esym u) hFb, hG₂e, psi_add hA hG₁b hnF, psi_smul hA hFb,
      sub_eq_add_neg]
    exact congrArg _ (neg_smul (esym u E) (psi (H w) F)).symm
  have nG₁ : ∀ s, ‖G₁ s‖ ≤ Kp' := fun s => by
    have n1 : ‖esym u s‖ = 1 := QD.Lib.PhaseNorm.norm_phase u s
    rw [hG₁, Pi.mul_apply, norm_mul, n1, one_mul]
    exact hFn s
  -- the time scale
  have hTuδ : δ⁻¹ ≤ Tu := le_max_right _ _
  have hTu1 : 1 ≤ Tu := (one_le_inv_iff₀.2 ⟨hδ, hδ1⟩).trans hTuδ
  have hTu0 : 0 < Tu := zero_lt_one.trans_le hTu1
  have hsq : √Tu * (√Tu / R) ^ (2 * k) = √Tu * Tu ^ k * (R ^ (2 * k))⁻¹ := by
    rw [div_pow, pow_mul √Tu, Real.sq_sqrt hTu0.le]
    ring
  have hmn0 : 0 ≤ mn := le_min zero_le_one
    (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (div_nonneg (Real.sqrt_nonneg _) hR0.le) _))
  have hmn : ∀ Q X : ℝ≥0∞, ∀ A : ℝ, 0 ≤ A → Q ≤ ENNReal.ofReal (A * δ) →
      Q ≤ ENNReal.ofReal (A * δ * (√Tu * Tu ^ k * (R ^ (2 * k))⁻¹)) → A ≤ A → Q ≤ ENNReal.ofReal (A * δ * mn) := by
    intro Q _ A _ h1 h2 _
    change Q ≤ ENNReal.ofReal (A * δ * min 1 (√Tu * (√Tu / R) ^ (2 * k)))
    rcases le_total 1 (√Tu * (√Tu / R) ^ (2 * k)) with h | h
    · rwa [min_eq_left h, mul_one]
    · rwa [min_eq_right h, hsq]
  have hsmall : |u| ≤ δ⁻¹ → δ ^ (1 / 2 - (k : ℝ)) * (R ^ (2 * k))⁻¹ =
      δ * (√Tu * Tu ^ k * (R ^ (2 * k))⁻¹) := by
    intro hu
    have e : Tu = δ⁻¹ := max_eq_right hu
    have h1 : δ ^ (1 / 2 - (k : ℝ)) = √δ * (δ ^ k)⁻¹ := by
      rw [Real.rpow_sub hδ, Real.rpow_natCast, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
    have h2 : δ * √δ⁻¹ = √δ := by
      have hs0 : √δ ≠ 0 := (Real.sqrt_pos.2 hδ).ne'
      rw [Real.sqrt_inv, mul_inv_eq_iff_eq_mul₀ hs0, Real.mul_self_sqrt hδ.le]
    rw [h1, e, inv_pow, ← h2]
    ring
  -- the profiles of the modulation
  have hθL : ∀ θ ∈ tsupport χ, |θ| ≤ L := fun θ hθ => abs_le.2 (hsL hθ)
  have hau : |u| ≤ δ⁻¹ → |u * δ| ≤ 1 := fun hu => by
    rw [abs_mul, abs_of_pos hδ]
    have m := mul_le_mul_of_nonneg_right hu hδ.le
    rwa [inv_mul_cancel₀ hδ.ne'] at m
  have hexp : ∀ s, esym u s = esym u E * ((Real.cos (u * δ * ((s - E) / δ)) : ℂ) +
      (-Complex.I) * (Real.sin (u * δ * ((s - E) / δ)) : ℂ)) := by
    intro s
    have e : u * δ * ((s - E) / δ) = u * (s - E) := by
      field_simp
    have e2 : (Real.cos (u * (s - E)) : ℂ) + (-Complex.I) * (Real.sin (u * (s - E)) : ℂ) =
        Complex.exp (((-(u * (s - E)) : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
        Complex.ofReal_neg]
      ring
    rw [e, e2, esym, esym, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hcos : ContDiff ℝ ∞ fun θ => Real.cos (u * δ * θ) := Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have hsin : ContDiff ℝ ∞ fun θ => Real.sin (u * δ * θ) := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  constructor
  · -- the tail of `e^{-iuH} F(H)`
    refine finish hHm (T := fun A => psi A G₁) (wmeas_psi hG₁c hG₁s) (B := Kp')
      (fun A => psi_norm hA hG₁c.measurable hKp0 nG₁ A) hT₁ R x₀
      (mul_nonneg (mul_nonneg (by positivity) hδ.le) hmn0) ?_
    by_cases hu : |u| ≤ δ⁻¹
    · have hG : G₁ = esym u E • (filterFn (fun θ => Real.cos (u * δ * θ) * χ θ) E δ +
          (-Complex.I) • filterFn (fun θ => Real.sin (u * δ * θ) * χ θ) E δ) := by
        funext s
        simp only [hG₁, hFd, Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, filterFn, Complex.ofReal_mul]
        rw [hexp s]
        ring
      obtain ⟨k1, k2⟩ := mod_le hA hHm k x₀ hC (colP x₀) (A := 1) hχ hsL hδ hδ1 hbulk hder' hcos hsin zero_le_one
        (fun j _ θ _ => abs_iteratedDeriv_cos_scaled_le (hau hu) j θ)
        (fun j _ θ _ => abs_iteratedDeriv_sin_scaled_le (hau hu) j θ) (QD.Lib.PhaseNorm.norm_phase u E).le hG hR
      have k3 : ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G₁) ∂P ≤ ENNReal.ofReal (Cm * δ * mn) := by
        refine hmn _ 0 Cm hCm0 k1 (k2.trans_eq ?_) le_rfl
        congr 1
        rw [mul_assoc (4 * C * _), hsmall hu, hCm]
        ring
      refine k3.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hδ.le) hmn0))
      linarith only [hCfin, hCK, hCs0, hCd0, hLK]
    · have hu' : δ⁻¹ < |u| := not_le.1 hu
      have hTu : Tu = |u| := max_eq_left hu'.le
      set D : ℝ := max (C * Kp' ^ 2) Cs with hD
      have hD0 : 0 ≤ D := hCs0.trans (le_max_right _ _)
      obtain ⟨χ₀, hχ₀, h1S, hs₀L, hbulk₀, hK0⟩ := plateau_data (k := k) hplat hmg0 hmg1 hr (a := a) (b := b) (L := L)
        ha hb hL hsupp hsL hδ hδ1 hbulk0
      obtain ⟨hwhole', htail'⟩ := long_le hA hF hAv hlaw hmap hH hgood hKc hcut k x₀ hC hL1 colP hAf0 hAf
        hχ hsL hδ hδ1 hbulk hder' hKp0 hχ₀ h1S hs₀L hbulk₀ hK0 hK₀0 hu' hR0
      have hwhole : ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G₁) ∂P ≤ ENNReal.ofReal (D * δ) :=
        hwhole'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ.le))
      have htail : ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G₁) ∂P ≤
          ENNReal.ofReal (D * δ * (√Tu * Tu ^ k * (R ^ (2 * k))⁻¹)) := by
        rw [hTu]
        refine htail'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le) ?_))
        exact mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg (abs_nonneg _) _))
          (inv_nonneg.2 (pow_nonneg hR0.le _))
      refine (hmn _ 0 D hD0 hwhole htail le_rfl).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (max_le ?_ ?_) hδ.le) hmn0))
      · linarith only [hCfin, hCs0, hCm0, hCd0, hLK]
      · linarith only [hCfin, hCK, hCm0, hCd0, hLK]
  · -- short times
    intro hu
    have nG₂ : ∀ s, ‖G₂ s‖ ≤ L * Kp' * |u| * δ := by
      intro s
      have n0 : 0 ≤ L * Kp' * |u| * δ := mul_nonneg (mul_nonneg hLK (abs_nonneg _)) hδ.le
      rw [hG₂, Pi.mul_apply, Pi.sub_apply, norm_mul]
      by_cases h0 : F s = 0
      · rw [h0, norm_zero, mul_zero]
        exact n0
      have h1 := abs_le_of_filterFn_ne_zero hsL hδ h0
      have h2 : ‖esym u s - esym u E‖ ≤ (δ * L) * |u| := by
        rw [esym_comm u s, esym_comm u E]
        exact (QD.Lib.PhaseLipschitz.norm_phase_sub_le s E u).trans (mul_le_mul_of_nonneg_right h1 (abs_nonneg _))
      refine (mul_le_mul h2 (hFn s) (norm_nonneg _) (mul_nonneg (mul_nonneg hδ.le (zero_le_one.trans hL1))
        (abs_nonneg _))).trans_eq ?_
      ring
    have n0 : 0 ≤ L * Kp' * |u| * δ := mul_nonneg (mul_nonneg hLK (abs_nonneg _)) hδ.le
    refine ⟨?_, ?_⟩
    · filter_upwards [hT₂] with w hw
      rw [hw]
      refine (psi_norm hA hG₂c.measurable n0 nG₂ _).trans ?_
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hδ.le
      linarith only [hCfin, hCK, hCs0, hCm0, hCd0]
    have ha1 := hau hu
    have hcos1 : ContDiff ℝ ∞ fun θ => Real.cos (u * δ * θ) - 1 := hcos.sub contDiff_const
    have hG : G₂ = esym u E • (filterFn (fun θ => (Real.cos (u * δ * θ) - 1) * χ θ) E δ +
        (-Complex.I) • filterFn (fun θ => Real.sin (u * δ * θ) * χ θ) E δ) := by
      funext s
      simp only [hG₂, hFd, Pi.mul_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, filterFn,
        Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one]
      rw [hexp s]
      ring
    obtain ⟨k1, k2⟩ := mod_le hA hHm k x₀ hC (colP x₀) (A := |u * δ| * L) hχ hsL hδ hδ1 hbulk hder' hcos1 hsin
      (mul_nonneg (abs_nonneg _) (zero_le_one.trans hL1))
      (fun j _ θ hθ => abs_iteratedDeriv_cos_sub_one_small ha1 hL1 j (hθL θ hθ))
      (fun j _ θ hθ => abs_iteratedDeriv_sin_small ha1 hL1 j (hθL θ hθ)) (QD.Lib.PhaseNorm.norm_phase u E).le hG hR
    have eK : 4 * C * (2 ^ (k + 4) * (|u * δ| * L) * Kp') ^ 2 = Cd * (u * δ) ^ 2 := by
      rw [hCd, ← sq_abs (u * δ)]
      ring
    have hCda : 0 ≤ Cd * (u * δ) ^ 2 := mul_nonneg hCd0 (sq_nonneg _)
    have k3 : ∫⁻ w, mass (tailW R x₀) x₀ (psi (H w) G₂) ∂P ≤ ENNReal.ofReal (Cd * (u * δ) ^ 2 * δ * mn) := by
      refine hmn _ 0 _ hCda (by rwa [eK] at k1) ?_ le_rfl
      refine k2.trans_eq ?_
      congr 1
      rw [eK, mul_assoc (Cd * _), hsmall hu]
      ring
    have hfin := finish hHm (T := fun A => psi A G₂) (wmeas_psi hG₂c hG₂s) (B := L * Kp' * |u| * δ)
      (fun A => psi_norm hA hG₂c.measurable n0 nG₂ A) hT₂ R x₀
      (mul_nonneg (mul_nonneg hCda hδ.le) hmn0) k3
    refine ⟨hfin.1, hfin.2.1, hfin.2.2.trans ?_⟩
    have e : Cd * (u * δ) ^ 2 * δ * mn = Cd * (δ * mn * (u * δ) ^ 2) := by ring
    have e2 : Cfin * δ * mn * (u * δ) ^ 2 = Cfin * (δ * mn * (u * δ) ^ 2) := by ring
    rw [e, e2]
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hδ.le hmn0) (sq_nonneg _))
    linarith only [hCfin, hCK, hCs0, hCm0, hLK]

end QD.IncrementsTime
