module

public import QD.Statements.Background.SupermartingaleMaximal
public import QD.Lib.TimeIto
public import Mathlib.Probability.Process.Stopping

/-!
# The scalar exponential martingale inequality (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "By the scalar exponential martingale inequality with `w = ℓ_in^{0.001}` and a union over all rows".

For a real Itô integral `N = ∑ᵢ∫bᵢ dWᵢ` whose bracket rate `∑ᵢbᵢ²` is at most `c` on `[s₀, s₁]` up to a stopping time `τ`, and
`c(s₁ - s₀) ≤ K`: `P(A ∩ {∃ t ∈ [s₀, s₁ ∧ τ], N_t - N_{s₀} ≥ u}) ≤ exp(-u²/(2K)) P(A)` for `A ∈ ℱ_{s₀}`. Itô's formula
(`QD.Lib.TimeIto.time_ito`) for `φ(t, y) = exp(λy - λ²c(t - s₀)/2)`, `λ = u/K`, gives a nonnegative process with nonpositive
drift, and `SupermartingaleMaximal` bounds its maximum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace QD.M8Tail

section Exponential

variable (lam c t₀ : ℝ)

/-- The exponent `λy - λ²c(t - t₀)/2` as an affine map of `(t, y)`: its linear part. -/
noncomputable def expLin : ℝ × ℝ →L[ℝ] ℝ :=
  lam • ContinuousLinearMap.snd ℝ ℝ ℝ - (lam ^ 2 * c / 2) • ContinuousLinearMap.fst ℝ ℝ ℝ

/-- `φ(t, y) = exp(λy - λ²c(t - t₀)/2)`. -/
noncomputable def expFn (p : ℝ × ℝ) : ℝ := Real.exp (expLin lam c p + lam ^ 2 * c / 2 * t₀)

variable {lam c t₀}

lemma expLin_apply (p : ℝ × ℝ) : expLin lam c p = lam * p.2 - lam ^ 2 * c / 2 * p.1 := by
  simp [expLin]

lemma expFn_eq (t y : ℝ) : expFn lam c t₀ (t, y) = Real.exp (lam * y - lam ^ 2 * c / 2 * (t - t₀)) := by
  rw [expFn, expLin_apply]
  congr 1
  ring

lemma contDiff_expFn : ContDiff ℝ 2 (expFn lam c t₀) :=
  Real.contDiff_exp.comp ((expLin lam c).contDiff.add contDiff_const)

lemma hasFDerivAt_expFn (p : ℝ × ℝ) : HasFDerivAt (expFn lam c t₀) (expFn lam c t₀ p • expLin lam c) p :=
  ((expLin lam c).hasFDerivAt.add_const _).exp

lemma fderiv_expFn : fderiv ℝ (expFn lam c t₀) = fun p => expFn lam c t₀ p • expLin lam c :=
  funext fun p => (hasFDerivAt_expFn p).fderiv

lemma fderiv2_expFn (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (expFn lam c t₀)) p v w = expFn lam c t₀ p * expLin lam c v * expLin lam c w := by
  rw [fderiv_expFn]
  have h : HasFDerivAt (fun q => expFn lam c t₀ q • expLin lam c)
      ((expFn lam c t₀ p • expLin lam c).smulRight (expLin lam c)) p :=
    (hasFDerivAt_expFn p).smul_const (expLin lam c)
  rw [h.fderiv]
  simp [mul_assoc]

/-- The drift of `φ(t, Y_t)` with `dY = ∑ᵢbᵢdWᵢ`: `φ λ²(∑ᵢbᵢ² - c)/2`. -/
lemma drift_expFn {κ : Type*} [Fintype κ] (p : ℝ × ℝ) (b : κ → ℝ) :
    fderiv ℝ (expFn lam c t₀) p ((1 : ℝ), (0 : ℝ)) +
        (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (expFn lam c t₀)) p ((0 : ℝ), b i) ((0 : ℝ), b i)
      = expFn lam c t₀ p * (lam ^ 2 / 2) * (∑ i, b i ^ 2 - c) := by
  simp only [fderiv2_expFn]
  rw [(hasFDerivAt_expFn p).fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, expLin_apply, smul_eq_mul]
  have h : ∑ i, expFn lam c t₀ p * (lam * b i - lam ^ 2 * c / 2 * 0) * (lam * b i - lam ^ 2 * c / 2 * 0)
      = expFn lam c t₀ p * lam ^ 2 * ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h]
  ring

end Exponential

section Tail

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- **The scalar exponential martingale inequality**, one-sided: a bracket rate `∑ᵢbᵢ² ≤ c` on `[s₀, s₁]` up to `τ`, with
`c(s₁ - s₀) ≤ K`, gives `P(A ∩ {∃ t ∈ [s₀, s₁], t ≤ τ, N_t - N_{s₀} ≥ u}) ≤ exp(-u²/(2K)) P(A)` for `A ∈ ℱ_{s₀}`. -/
theorem exp_tail (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {b : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W b N) {s₀ s₁ : ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {c K u : ℝ} (hK : 0 < K) (hc : 0 ≤ c)
    (hcK : c * ((s₁ : ℝ) - s₀) ≤ K) (hu : 0 ≤ u)
    (hb : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → (s : WithTop ℝ≥0) ≤ τ ω → ∑ i, b i s ω ^ 2 ≤ c)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ u ≤ N t ω - N s₀ ω}) ≤
      ENNReal.ofReal (Real.exp (-(u ^ 2) / (2 * K))) * P A := by
  classical
  set lam : ℝ := u / K with hlamd
  -- the centred path `Y_t = N_t - N_{t ∧ s₀}`, progressive
  obtain ⟨J, hJprog, hJ⟩ := QD.Lib.Ito.exists_progressive_version (QD.Lib.Ito.stronglyAdapted_of_isItoIntegral hN)
  have hst : IsStoppingTime ℱ fun _ : Ω => (s₀ : WithTop ℝ≥0) := isStoppingTime_const ℱ s₀
  set Y : ℝ≥0 → Ω → ℝ := fun t ω => J t ω - stoppedProcess J (fun _ => (s₀ : WithTop ℝ≥0)) t ω with hY
  have hYprog : IsStronglyProgressive ℱ Y := fun t => (hJprog t).sub (hJprog.stoppedProcess hst t)
  have hstop : ∀ (t : ℝ≥0) ω, s₀ ≤ t → stoppedProcess J (fun _ => (s₀ : WithTop ℝ≥0)) t ω = J s₀ ω := by
    intro t ω ht
    rw [stoppedProcess_eq_of_ge]
    · rfl
    · exact WithTop.coe_le_coe.2 ht
  have hY0 : ∀ ω, Y s₀ ω = 0 := fun ω => by simp only [Y, hstop s₀ ω le_rfl, sub_self]
  have hYN : ∀ᵐ ω ∂P, ∀ t, s₀ ≤ t → Y t ω = N t ω - N s₀ ω := by
    filter_upwards [QD.Lib.Ito.ae_continuous_of_isItoIntegral hN] with ω hω t ht
    simp only [Y, hstop t ω ht, hJ ω hω]
  -- the stop at `τ ∧ s₁`
  set τ' : Ω → WithTop ℝ≥0 := fun ω => min (τ ω) s₁ with hτ'
  have hτ'st : IsStoppingTime ℱ τ' := hτ.min (isStoppingTime_const ℱ s₁)
  have hle : ∀ ω (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ τ' ω → t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω := fun ω t h =>
    ⟨WithTop.coe_le_coe.1 (h.trans (min_le_right _ _)), h.trans (min_le_left _ _)⟩
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ' ω →
      Y t ω = Y s₀ ω + (N t ω - N s₀ ω) + timeIntegral (fun s => (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) s ω) s₀ t ∧
        (t : ℝ) < s₁ + 1 := by
    filter_upwards [hYN] with ω hω t ht htτ
    refine ⟨?_, ?_⟩
    · rw [hω t ht, hY0]
      simp [timeIntegral]
    · have := NNReal.coe_le_coe.2 (hle ω t htτ).1
      linarith
  obtain ⟨Nφ, hNφ, hform⟩ := QD.Lib.TimeIto.time_ito hItoF hW (e := (s₁ : ℝ) + 1)
    (contDiff_expFn (lam := lam) (c := c) (t₀ := s₀)).contDiffOn hτ'st hYprog hN
    (DZ := fun _ _ => 0) (ae_of_all _ fun _ _ => intervalIntegrable_const) hdec
  -- the exponential process and its drift
  set Z : ℝ≥0 → Ω → ℝ := fun t ω => expFn lam c s₀ ((t : ℝ), Y t ω) with hZ
  set D : ℝ≥0 → Ω → ℝ := fun s ω => fderiv ℝ (expFn lam c s₀) ((s : ℝ), Y s ω) ((1 : ℝ), (0 : ℝ)) +
    (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (expFn lam c s₀)) ((s : ℝ), Y s ω) ((0 : ℝ), b i s ω) ((0 : ℝ), b i s ω)
    with hD
  have hZ0 : ∀ ω, Z s₀ ω = 1 := fun ω => by simp [Z, hY0, expFn_eq]
  have hZm : Measurable[ℱ s₀] (Z s₀) := by
    rw [show Z s₀ = fun _ => 1 from funext hZ0]
    exact measurable_const
  have hNφ' : IsItoIntegralReal P ℱ W _ Nφ := hNφ LinearMap.id
  have hsuper : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ' ω →
      Z t ω = Z s₀ ω + (Nφ t ω - Nφ s₀ ω) + timeIntegral (fun s => D s ω) s₀ t ∧ 0 ≤ Z t ω ∧ D t ω ≤ 0 := by
    filter_upwards [hform, hb] with ω hω hbω t ht htτ
    have h0 : Nφ s₀ ω = 0 := by
      have h := hω s₀ le_rfl ((WithTop.coe_le_coe.2 ht).trans htτ)
      rw [show timeIntegral _ s₀ s₀ = (0 : ℝ) from intervalIntegral.integral_same, add_zero] at h
      exact left_eq_add.1 h
    refine ⟨?_, (Real.exp_pos _).le, ?_⟩
    · rw [h0, sub_zero]
      exact hω t ht htτ
    · obtain ⟨ht1, htτ0⟩ := hle ω t htτ
      simp only [hD]
      rw [drift_expFn]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (Real.exp_pos _).le (by positivity))
        (sub_nonpos.2 (hbω t ht ht1 htτ0))
  have hmain := hVille Ω mΩ P ℱ κ W hW s₀ τ' hτ'st Z _ Nφ D hZm hNφ' hsuper A hA
    (Real.exp (u ^ 2 / (2 * K))) (Real.exp_pos _)
  have hint : ∫⁻ ω in A, ENNReal.ofReal (Z s₀ ω) ∂P = P A := by
    simp only [hZ0, ENNReal.ofReal_one, lintegral_const, one_mul, Measure.restrict_apply_univ]
  rw [hint, ← Real.exp_neg, ← neg_div] at hmain
  refine le_trans (measure_mono_ae ?_) hmain
  filter_upwards [hYN] with ω hω
  rintro ⟨hωA, t, ht0, ht1, htτ, hut⟩
  refine ⟨hωA, t, ht0, le_min htτ (WithTop.coe_le_coe.2 ht1), ?_⟩
  simp only [Z, expFn_eq, hω t ht0]
  refine Real.exp_le_exp.2 ?_
  have hlam : 0 ≤ lam := div_nonneg hu hK.le
  have h1 : lam * u ≤ lam * (N t ω - N s₀ ω) := mul_le_mul_of_nonneg_left hut hlam
  have hts : c * ((t : ℝ) - s₀) ≤ K := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) hcK
    have := NNReal.coe_le_coe.2 ht1
    linarith
  have h2 : lam ^ 2 * c / 2 * ((t : ℝ) - s₀) ≤ lam ^ 2 / 2 * K := by
    calc lam ^ 2 * c / 2 * ((t : ℝ) - s₀) = lam ^ 2 / 2 * (c * ((t : ℝ) - s₀)) := by ring
      _ ≤ lam ^ 2 / 2 * K := mul_le_mul_of_nonneg_left hts (by positivity)
  have h3 : lam * u - lam ^ 2 / 2 * K = u ^ 2 / (2 * K) := by
    rw [hlamd]
    field_simp
    ring
  linarith

/-- **The scalar exponential martingale inequality**, two-sided: `P(A ∩ {∃ t ∈ [s₀, s₁], t ≤ τ, |N_t - N_{s₀}| ≥ u})
≤ 2exp(-u²/(2K)) P(A)`. -/
theorem abs_tail (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {b : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W b N) {s₀ s₁ : ℝ≥0}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ) {c K u : ℝ} (hK : 0 < K) (hc : 0 ≤ c)
    (hcK : c * ((s₁ : ℝ) - s₀) ≤ K) (hu : 0 ≤ u)
    (hb : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → (s : WithTop ℝ≥0) ≤ τ ω → ∑ i, b i s ω ^ 2 ≤ c)
    {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ u ≤ |N t ω - N s₀ ω|}) ≤
      ENNReal.ofReal (2 * Real.exp (-(u ^ 2) / (2 * K))) * P A := by
  have hN' := QD.Lib.Ito.isItoIntegral_linearMap hN (-LinearMap.id)
  have hb' : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, s₀ ≤ s → s ≤ s₁ → (s : WithTop ℝ≥0) ≤ τ ω →
      ∑ i, (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (b i s ω) ^ 2 ≤ c := by
    filter_upwards [hb] with ω hω s h0 h1 h2
    simpa using hω s h0 h1 h2
  have e1 := exp_tail hItoF hVille hW hN hτ hK hc hcK hu hb hA
  have e2 := exp_tail hItoF hVille hW hN' hτ hK hc hcK hu hb' hA
  have hsub : A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ u ≤ |N t ω - N s₀ ω|} ⊆
      (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ u ≤ N t ω - N s₀ ω}) ∪
      (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ t ≤ s₁ ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
        u ≤ (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (N t ω) - (-LinearMap.id : ℝ →ₗ[ℝ] ℝ) (N s₀ ω)}) := by
    rintro ω ⟨hωA, t, h0, h1, h2, h3⟩
    rcases le_abs'.1 h3 with h | h
    · exact Or.inr ⟨hωA, t, h0, h1, h2, by simp only [LinearMap.neg_apply, LinearMap.id_apply]; linarith⟩
    · exact Or.inl ⟨hωA, t, h0, h1, h2, h⟩
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, mul_assoc, two_mul]
  exact add_le_add e1 e2

end Tail

end QD.M8Tail
