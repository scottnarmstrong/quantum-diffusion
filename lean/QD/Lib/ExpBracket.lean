module

public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.SupermartingaleMaximal
public import QD.Lib.Ito
public import QD.Lib.TimeIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Library: the scalar exponential martingale inequality, with the bracket

Let `N = ∑ᵢ ∫ σᵢ dWᵢ` be a real Itô integral, `τ` a stopping time, `s₀` a deterministic time and `A ∈ ℱ_{s₀}`. For `x, K > 0`,
the probability of `A` and of some time `t ∈ [s₀, τ]` with `N_t - N_{s₀} ≥ x` and bracket `∫_{s₀}^t ∑ᵢ σᵢ² ≤ K²` is at most
`e^{-x²/(2K²)} P(A)` (`exp_tail`); for `|N_t - N_{s₀}| ≥ x` it is at most `2e^{-x²/(2K²)} P(A)` (`abs_tail`).

Proof. By Itô's formula (`ItoFormula`, a hypothesis) applied to `exp(λy - λ²a/2)` and the pair
`(N - N_{s₀}, ∫_{s₀} ∑σᵢ²)`, the process `Z = exp(λ(N - N_{s₀}) - λ²/2 ∫_{s₀} ∑σᵢ²)` is `1` plus an Itô integral on `[s₀, τ]`: its
drift vanishes identically (`drift_eq_zero`). The maximal inequality for nonnegative supermartingales
(`SupermartingaleMaximal`, a hypothesis) at the level `e^{x²/(2K²)}`, with `λ = x/K²`, gives the bound. The pair is
adapted with almost surely continuous paths, so a progressive version (`QD.Lib.Ito.exists_progressive_version`) is used.

This is the "scalar exponential martingale inequality" of the proof of Lemma 13.8 (and of its other uses), with a random bracket.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace QD.Lib.ExpBracket

/-! ### The exponential function of the pair -/

/-- The linear form `(y, a) ↦ λy - λ²a/2`. -/
noncomputable def expForm (lam : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  lam • ContinuousLinearMap.fst ℝ ℝ ℝ - (lam ^ 2 / 2) • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- `(y, a) ↦ exp(λy - λ²a/2)`. -/
noncomputable def expFun (lam : ℝ) (p : ℝ × ℝ) : ℝ := Real.exp (expForm lam p)

lemma expForm_apply (lam : ℝ) (p : ℝ × ℝ) : expForm lam p = lam * p.1 - lam ^ 2 / 2 * p.2 := by
  simp [expForm, smul_eq_mul]

lemma contDiff_expFun (lam : ℝ) : ContDiff ℝ 2 (expFun lam) :=
  (expForm lam).contDiff.exp

lemma continuous_expFun (lam : ℝ) : Continuous (expFun lam) :=
  (expForm lam).continuous.rexp

lemma fderiv_expFun (lam : ℝ) : fderiv ℝ (expFun lam) = fun p => expFun lam p • expForm lam :=
  funext fun _ => ((expForm lam).hasFDerivAt.exp).fderiv

lemma fderiv_fderiv_expFun (lam : ℝ) (p v w : ℝ × ℝ) :
    fderiv ℝ (fderiv ℝ (expFun lam)) p v w = expFun lam p * expForm lam v * expForm lam w := by
  have h : HasFDerivAt (fun q => expFun lam q • expForm lam)
      ((expFun lam p • expForm lam).smulRight (expForm lam)) p :=
    ((expForm lam).hasFDerivAt.exp).smul_const (expForm lam)
  rw [fderiv_expFun, h.fderiv]
  simp [smul_eq_mul]

/-- **The drift vanishes**: the Itô drift of `exp(λy - λ²a/2)` along `dy = ∑ bᵢ dWᵢ`, `da = ∑ bᵢ² dt` is zero. -/
lemma drift_eq_zero {κ : Type*} [Fintype κ] (lam : ℝ) (p : ℝ × ℝ) (b : κ → ℝ) :
    fderiv ℝ (expFun lam) p ((0 : ℝ), ∑ i, b i ^ 2) +
      (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (expFun lam)) p (LinearMap.inl ℝ ℝ ℝ (b i))
        (LinearMap.inl ℝ ℝ ℝ (b i)) = 0 := by
  simp only [fderiv_fderiv_expFun]
  simp only [fderiv_expFun, smul_apply, expForm_apply, LinearMap.inl_apply, smul_eq_mul, mul_zero, sub_zero, zero_sub]
  have e : ∑ i, expFun lam p * (lam * b i) * (lam * b i) = expFun lam p * lam ^ 2 * ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e]
  ring

/-! ### Continuity of a primitive on `ℝ≥0` -/

/-- `t ↦ ∫₀ᵗ f` is continuous on `ℝ≥0` when `f` is integrable on every `[0, t]`. -/
lemma continuous_timeIntegral {f : ℝ≥0 → ℝ}
    (hf : ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume 0 t) :
    Continuous fun t : ℝ≥0 => timeIntegral f 0 t := by
  refine continuous_iff_continuousAt.2 fun T => ?_
  have hneg : IntervalIntegrable (fun s : ℝ => f s.toNNReal) volume (-1) 0 := by
    refine (intervalIntegrable_const (c := f 0)).congr ?_
    intro s hs
    rw [Set.uIoc_of_le (by norm_num)] at hs
    simp [Real.toNNReal_of_nonpos hs.2]
  have hint := hneg.trans (hf (T + 1))
  have hmem : (0 : ℝ) ∈ Set.uIcc (-1 : ℝ) ((T + 1 : ℝ≥0) : ℝ) :=
    Set.mem_uIcc_of_le (by norm_num) (NNReal.coe_nonneg _)
  have hcont := intervalIntegral.continuousOn_primitive_interval' hint hmem
  have hnhds : Set.uIcc (-1 : ℝ) ((T + 1 : ℝ≥0) : ℝ) ∈ 𝓝 (T : ℝ) := by
    rw [Set.uIcc_of_le (by linarith [NNReal.coe_nonneg (T + 1)])]
    refine Icc_mem_nhds (by linarith [T.coe_nonneg]) ?_
    push_cast
    linarith
  exact (hcont.continuousAt hnhds).comp NNReal.continuous_coe.continuousAt

/-! ### The pair `(N - N_{s₀}, ∫_{s₀} ∑σᵢ²)` -/

section Tail

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The pair `(N_t - N_{t∧s₀}, ∫_{t∧s₀}^t ∑ᵢ σᵢ²)`; it is `0` up to `s₀`. -/
noncomputable def pairProc (σ : κ → ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℝ) (s₀ t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  (N t ω - N (min t s₀) ω, timeIntegral (fun s => ∑ i, σ i s ω ^ 2) 0 t -
    timeIntegral (fun s => ∑ i, σ i s ω ^ 2) 0 (min t s₀))

lemma intervalIntegrable_sum_sq {σ : κ → ℝ≥0 → Ω → ℝ} {ω : Ω}
    (h : ∀ i (t : ℝ≥0), IntervalIntegrable (fun s : ℝ => σ i s.toNNReal ω ^ 2) volume 0 t) (t : ℝ≥0) :
    IntervalIntegrable (fun s : ℝ => ∑ i, σ i s.toNNReal ω ^ 2) volume 0 t := by
  have h' := IntervalIntegrable.sum Finset.univ fun i _ => h i t
  convert h' using 1
  funext s
  simp [Finset.sum_apply]

lemma stronglyAdapted_pairProc {σ : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hσ : ∀ i, IsStronglyProgressive ℱ (σ i))
    (hN : StronglyAdapted ℱ N) (s₀ : ℝ≥0) : StronglyAdapted ℱ (pairProc σ N s₀) := by
  have hq : IsStronglyProgressive ℱ fun s ω => ∑ i, σ i s ω ^ 2 := fun i =>
    Finset.stronglyMeasurable_fun_sum _ fun j _ => (hσ j i).pow 2
  have hQ := QD.Lib.TimeIntegral.stronglyAdapted_timeIntegral hq
  intro t
  have hle : ℱ (min t s₀) ≤ ℱ t := ℱ.mono (min_le_left _ _)
  exact ((hN t).sub ((hN _).mono hle)).prodMk ((hQ t).sub ((hQ _).mono hle))

lemma continuous_pairProc {σ : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} {s₀ : ℝ≥0} {ω : Ω}
    (hN : Continuous fun t => N t ω)
    (hq : ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => ∑ i, σ i s.toNNReal ω ^ 2) volume 0 t) :
    Continuous fun t => pairProc σ N s₀ t ω := by
  have hQ := continuous_timeIntegral (f := fun s => ∑ i, σ i s ω ^ 2) hq
  have hm : Continuous fun t : ℝ≥0 => min t s₀ := continuous_id.min continuous_const
  exact (hN.sub (hN.comp hm)).prodMk (hQ.sub (hQ.comp hm))

lemma pairProc_self (σ : κ → ℝ≥0 → Ω → ℝ) (N : ℝ≥0 → Ω → ℝ) (s₀ : ℝ≥0) (ω : Ω) : pairProc σ N s₀ s₀ ω = 0 := by
  simp [pairProc]

lemma pairProc_of_le {σ : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} {s₀ t : ℝ≥0} {ω : Ω} (hst : s₀ ≤ t)
    (hq : ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => ∑ i, σ i s.toNNReal ω ^ 2) volume 0 t) :
    pairProc σ N s₀ t ω = (N t ω - N s₀ ω, timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t) := by
  simp only [pairProc, timeIntegral, min_eq_right hst, NNReal.coe_zero]
  congr 1
  exact intervalIntegral.integral_interval_sub_left (hq t) (hq s₀)

lemma timeIntegral_zero' (a b : ℝ≥0) : timeIntegral (fun _ => (0 : ℝ)) a b = 0 := by
  simp [timeIntegral]

/-! ### The inequality -/

/-- **The scalar exponential martingale inequality.** For a real Itô integral `N = ∑ᵢ ∫ σᵢ dWᵢ`, a stopping time `τ`, a time `s₀`
and `A ∈ ℱ_{s₀}`: `P(A, ∃ t ∈ [s₀, τ], N_t - N_{s₀} ≥ x and ∫_{s₀}^t ∑ᵢ σᵢ² ≤ K²) ≤ e^{-x²/(2K²)} P(A)`. -/
theorem exp_tail (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {σ : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W σ N) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s₀ : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) {x K : ℝ} (hx : 0 < x)
    (hK : 0 < K) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ x ≤ N t ω - N s₀ ω ∧
        timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t ≤ K ^ 2}) ≤
      ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * K ^ 2)))) * P A := by
  have hR : IsItoIntegralReal P ℱ W σ N := hN LinearMap.id
  obtain ⟨hσ, hint, hNad, -, hNc, -, -⟩ := hR
  set lam : ℝ := x / K ^ 2 with hlam
  have hgood : ∀ᵐ ω ∂P, (Continuous fun t => N t ω) ∧
      ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => ∑ i, σ i s.toNNReal ω ^ 2) volume 0 t := by
    filter_upwards [hNc.1, hint] with ω h1 h2
    exact ⟨h1, intervalIntegrable_sum_sq h2⟩
  obtain ⟨J, hJ, hJX⟩ := QD.Lib.Ito.exists_progressive_version (stronglyAdapted_pairProc hσ hNad s₀)
  have hJeq : ∀ᵐ ω ∂P, ∀ t, J t ω = pairProc σ N s₀ t ω := by
    filter_upwards [hgood] with ω hω
    exact hJX ω (continuous_pairProc hω.1 hω.2)
  have hN' := QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inl ℝ ℝ ℝ)
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => ((0 : ℝ), ∑ i, σ i s.toNNReal ω ^ 2)) volume s₀ t := by
    filter_upwards [hgood] with ω hω t
    have h := (hω.2 s₀).symm.trans (hω.2 t)
    exact ⟨(intervalIntegrable_const (c := (0 : ℝ))).1.prodMk h.1, (intervalIntegrable_const (c := (0 : ℝ))).2.prodMk h.2⟩
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      J t ω = J s₀ ω + (LinearMap.inl ℝ ℝ ℝ (N t ω) - LinearMap.inl ℝ ℝ ℝ (N s₀ ω)) +
        timeIntegral (fun s => ((0 : ℝ), ∑ i, σ i s ω ^ 2)) s₀ t ∧ J t ω ∈ (Set.univ : Set (ℝ × ℝ)) := by
    filter_upwards [hgood, hJeq] with ω hω hJω t hst _
    refine ⟨?_, Set.mem_univ _⟩
    have hqst := (hω.2 s₀).symm.trans (hω.2 t)
    have e : timeIntegral (fun s => ((0 : ℝ), ∑ i, σ i s ω ^ 2)) s₀ t =
        ((0 : ℝ), timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t) := by
      unfold timeIntegral
      exact (ContinuousLinearMap.inr ℝ ℝ ℝ).intervalIntegral_comp_comm hqst
    rw [hJω t, hJω s₀, pairProc_of_le hst hω.2, pairProc_self, e]
    ext <;> simp
  obtain ⟨Nφ, hNφ, hφ⟩ := hItoF Ω mΩ P ℱ κ W hW (ℝ × ℝ) ℝ Set.univ (expFun lam) isOpen_univ
    (contDiff_expFun lam).contDiffOn s₀ τ hτ J (fun i t ω => LinearMap.inl ℝ ℝ ℝ (σ i t ω))
    (fun t ω => LinearMap.inl ℝ ℝ ℝ (N t ω)) (fun s ω => ((0 : ℝ), ∑ i, σ i s ω ^ 2)) hJ hN' hDint hdec
  have hdrift : ∀ ω, (fun s => fderiv ℝ (expFun lam) (J s ω) ((0 : ℝ), ∑ i, σ i s ω ^ 2) +
      (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (expFun lam)) (J s ω) (LinearMap.inl ℝ ℝ ℝ (σ i s ω))
        (LinearMap.inl ℝ ℝ ℝ (σ i s ω))) = fun _ => 0 :=
    fun ω => funext fun s => drift_eq_zero lam (J s ω) fun i => σ i s ω
  have hdecZ : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      expFun lam (J t ω) = expFun lam (J s₀ ω) + (Nφ t ω - Nφ s₀ ω) +
        timeIntegral (fun s => (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) s ω) s₀ t ∧
      0 ≤ expFun lam (J t ω) ∧ (fun (_ : ℝ≥0) (_ : Ω) => (0 : ℝ)) t ω ≤ 0 := by
    filter_upwards [hφ] with ω hω t hst htτ
    have h1 := hω t hst htτ
    have h0 := hω s₀ le_rfl ((WithTop.coe_le_coe.2 hst).trans htτ)
    rw [hdrift ω, timeIntegral_zero'] at h1 h0
    refine ⟨?_, (Real.exp_pos _).le, le_rfl⟩
    rw [timeIntegral_zero']
    linarith
  have hZ0 : Measurable[ℱ s₀] fun ω => expFun lam (J s₀ ω) :=
    (continuous_expFun lam).measurable.comp (hJ.stronglyAdapted s₀).measurable
  have hlam0 : 0 ≤ lam := by positivity
  have hsub : (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ x ≤ N t ω - N s₀ ω ∧
        timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t ≤ K ^ 2}) ≤ᵐ[P]
      (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧
        Real.exp (x ^ 2 / (2 * K ^ 2)) ≤ expFun lam (J t ω)}) := by
    filter_upwards [hgood, hJeq] with ω hω hJω h
    obtain ⟨hωA, t, hst, htτ, hxN, hbr⟩ := h
    refine ⟨hωA, t, hst, htτ, ?_⟩
    rw [hJω t, pairProc_of_le hst hω.2, expFun, expForm_apply]
    refine Real.exp_le_exp.2 ?_
    have h1 : lam * x ≤ lam * (N t ω - N s₀ ω) := mul_le_mul_of_nonneg_left hxN hlam0
    have h2 : lam ^ 2 / 2 * timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t ≤ lam ^ 2 / 2 * K ^ 2 :=
      mul_le_mul_of_nonneg_left hbr (by positivity)
    have h3 : lam * x - lam ^ 2 / 2 * K ^ 2 = x ^ 2 / (2 * K ^ 2) := by
      rw [hlam]
      field_simp
      ring
    dsimp only
    linarith
  have hZs : ∀ᵐ ω ∂P, ENNReal.ofReal (expFun lam (J s₀ ω)) = 1 := by
    filter_upwards [hJeq] with ω h
    rw [h s₀, pairProc_self]
    simp [expFun, expForm_apply]
  calc _ ≤ _ := measure_mono_ae hsub
    _ ≤ ENNReal.ofReal (Real.exp (x ^ 2 / (2 * K ^ 2)))⁻¹ * ∫⁻ ω in A, ENNReal.ofReal (expFun lam (J s₀ ω)) ∂P :=
      hVille Ω mΩ P ℱ κ W hW s₀ τ hτ (fun t ω => expFun lam (J t ω)) _ Nφ (fun _ _ => 0) hZ0 (hNφ LinearMap.id)
        hdecZ A hA _ (Real.exp_pos _)
    _ = _ := by
      rw [← Real.exp_neg, lintegral_congr_ae (ae_restrict_of_ae hZs), setLIntegral_one]

/-- **Two-sided form**: with `|N_t - N_{s₀}| ≥ x` the bound is `2e^{-x²/(2K²)} P(A)`. -/
theorem abs_tail (hItoF : QD.ItoFormula.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt) (hW : IsBrownianFamily P ℱ W)
    {σ : κ → ℝ≥0 → Ω → ℝ} {N : ℝ≥0 → Ω → ℝ} (hN : IsItoIntegral P ℱ W σ N) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) (s₀ : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[ℱ s₀] A) {x K : ℝ} (hx : 0 < x)
    (hK : 0 < K) :
    P (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ x ≤ |N t ω - N s₀ ω| ∧
        timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t ≤ K ^ 2}) ≤
      2 * ENNReal.ofReal (Real.exp (-(x ^ 2 / (2 * K ^ 2)))) * P A := by
  have hneg := QD.Lib.Ito.isItoIntegral_linearMap hN (-LinearMap.id)
  have hpos := exp_tail hItoF hVille hW hN hτ s₀ hA hx hK
  have hneg2 := exp_tail hItoF hVille hW hneg hτ s₀ hA hx hK
  simp only [LinearMap.neg_apply, LinearMap.id_apply, even_two, Even.neg_pow, neg_sub_neg] at hneg2
  calc _ ≤ P ((A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ x ≤ N t ω - N s₀ ω ∧
          timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t ≤ K ^ 2}) ∪
        (A ∩ {ω | ∃ t : ℝ≥0, s₀ ≤ t ∧ (t : WithTop ℝ≥0) ≤ τ ω ∧ x ≤ N s₀ ω - N t ω ∧
          timeIntegral (fun s => ∑ i, σ i s ω ^ 2) s₀ t ≤ K ^ 2})) := by
        refine measure_mono ?_
        rintro ω ⟨hωA, t, hst, htτ, hxN, hbr⟩
        rcases le_abs'.1 hxN with h | h
        · exact Or.inr ⟨hωA, t, hst, htτ, by linarith, hbr⟩
        · exact Or.inl ⟨hωA, t, hst, htτ, h, hbr⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add hpos hneg2
    _ = _ := by rw [← add_mul, ← two_mul]

end Tail

end QD.Lib.ExpBracket
