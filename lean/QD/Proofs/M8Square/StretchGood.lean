module

public import QD.Proofs.M8Square.DriftGood
public import QD.Proofs.M8Square.StretchPatch
public import QD.Proofs.M8Square.GoodBounds
public import QD.Lib.BranchRegularity.Thresholds

/-!
# Lemma 13.10, Steps 1 and 3 on one stretch in the good set

For the Itô setting of a stretch `[s_a, s_b]` whose states stay in the good set
`goodSet c s_a s_b E' η n R(ℓ_in) μ (squareQ …)` up to `σ` (`itoSetup_of_goodSet`), a stopping time `ρ ∈ [s_a, σ]` and an
event `A ∈ ℱ_{s_a}`: `E[φ(t ∧ ρ); A] ≤ E[φ(s_a); A] + ∫_{s_a}^t a + B ∫_{s_a}^t β` with `a(s) = C_f·128 C_k² R⁶ h(s) (#Λ_obs)²`,
`β(s) = (1 + 5C_f) β₀ h(s)²` (`stretchDrift`, `stretchRate`), whenever `E[φ_s; A, s ≤ ρ] ≤ B` on `(s_a, t]`
(`stretch_good`: `stretch_expect_patch` with `hV`, `hN` from `stretch_bounds` and `hD` from `drift_good`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.M8GoodSet QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The deterministic part of the drift bound on a stretch, `a(s) = C_f·128 C_k² R⁶ h(s) (#Λ_obs)²`. -/
noncomputable def stretchDrift (Cf Ck R η nb : ℝ) (s : ℝ≥0) : ℝ :=
  Cf * (128 * Ck ^ 2 * R ^ 6 * heightLength (1 - s) η * nb ^ 2)

/-- The rate of the drift bound on a stretch, `β(s) = (1 + 5C_f) β₀ h(s)²`. -/
noncomputable def stretchRate (Cf β₀ η : ℝ) (s : ℝ≥0) : ℝ :=
  (1 + 5 * Cf) * β₀ * heightLength (1 - s) η ^ 2

lemma measurable_heightLength (η : ℝ) : Measurable fun s : ℝ≥0 => heightLength (1 - s) η := by
  unfold heightLength
  fun_prop

lemma measurable_stretchDrift (Cf Ck R η nb : ℝ) : Measurable (stretchDrift Cf Ck R η nb) :=
  measurable_const.mul ((measurable_const.mul (measurable_heightLength η)).mul measurable_const)

lemma measurable_stretchRate (Cf β₀ η : ℝ) : Measurable (stretchRate Cf β₀ η) :=
  measurable_const.mul ((measurable_heightLength η).pow_const 2)

/-- `0 < h(s) ≤ h(t)` for `s ≤ t`, `0 < 1 - t + η`. -/
lemma heightLength_bounds {η : ℝ} {s t : ℝ≥0} (hst : s ≤ t) (ht : 0 < 1 - (t : ℝ) + η) :
    0 < heightLength (1 - s) η ∧ heightLength (1 - s) η ≤ heightLength (1 - t) η := by
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.2 hst
  exact ⟨Real.rpow_pos_of_pos (by linarith) _, QD.Lib.BranchRegularity.heightLength_mono ht hst'⟩

lemma stretchDrift_bounds {Cf Ck R η nb : ℝ} (hCf : 0 ≤ Cf) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : 0 < 1 - (t : ℝ) + η) :
    0 ≤ stretchDrift Cf Ck R η nb s ∧ stretchDrift Cf Ck R η nb s ≤ stretchDrift Cf Ck R η nb t := by
  obtain ⟨h0, h1⟩ := heightLength_bounds hst ht
  unfold stretchDrift
  refine ⟨by positivity, mul_le_mul_of_nonneg_left ?_ hCf⟩
  have : 0 ≤ 128 * Ck ^ 2 * R ^ 6 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 this) (sq_nonneg _)

lemma stretchRate_bounds {Cf β₀ η : ℝ} (hCf : 0 ≤ Cf) (hβ : 0 ≤ β₀) {s t : ℝ≥0} (hst : s ≤ t)
    (ht : 0 < 1 - (t : ℝ) + η) :
    0 ≤ stretchRate Cf β₀ η s ∧ stretchRate Cf β₀ η s ≤ stretchRate Cf β₀ η t := by
  obtain ⟨h0, h1⟩ := heightLength_bounds hst ht
  unfold stretchRate
  refine ⟨by positivity, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0.le h1 2) (by positivity)⟩

variable {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : LatticeDirection M → ℝ≥0 → Ω → ℝ}

/-- **The expectation on one stretch in the good set** (see the module docstring). -/
theorem stretch_good [IsProbabilityMeasure P] (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hIso : QD.ItoIsometry.Stmt) (hstab : QD.Stability.Stmt)
    {cstar a b Cf Ck CU CV L₀ ε₀ : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hDL : DriftLiveAt cstar a b Cf Ck CU CV L₀ ε₀) (hCf : 0 < Cf) (hCU : 0 < CU) (hCV : 0 < CV) (hL₀ : 2 ≤ L₀)
    {ℓin : ℝ} (hL : L₀ ≤ ℓin) {μ : ℝ} (hμ0 : 0 < μ) (hμε : μ ≤ ε₀) (hμ16 : μ ≤ 1 / 16) {n : ℕ}
    (hΛ : IsCubeOfSide Λ n) (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {E' η A' : ℝ} (hE : E' ∈ Set.Icc a b) (hη : 0 < η) (hη1 : η ≤ 1) (hA' : A' < 2) (hre : |E'| ≤ A')
    (hLA : 1024 / (4 - A' ^ 2) ≤ ℓin) {s₀ sF : ℝ} (hs₀ : 1 / 2 ≤ s₀) (hs₀F : s₀ < sF) (hsF1 : sF < 1)
    (hst₀ : M8.startTime ℓin ≤ s₀) {qpol qstar qmax : ℕ} (hq1 : 1 ≤ qpol)
    (hqv : ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ ℓin ^ (5 / 10 ^ 6 : ℝ)) (hqs1 : 1 ≤ qstar)
    (hqs : qstar ≤ qmax) {υ Rq : ℝ} (hυ0 : 0 < υ) (hυ1 : υ ≤ 1)
    (hβ : (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ ≤ 1 / 16)
    (hpar : ItoSetup.ItoParams Λ M c ⟨E', η⟩) {sa sb : ℝ≥0} (hsa : s₀ ≤ sa) (hsb : (sb : ℝ) ≤ sF)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    (h : ItoSetup P ℱ W (walkMatrix c Λ) ⟨E', η⟩ sa sb σ H' (branchProc c sa sb ⟨E', η⟩ H'))
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈
        goodSet c sa sb E' η n (M8.radius ℓin) μ (squareQ c E' η ℓin (M8.radius ℓin) Rq υ s₀ n))
    (Λobs : Finset (Fin 3 → ℤ)) {ρ : Ω → ℝ≥0} (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0))
    (hsρ : ∀ ω, sa ≤ ρ ω) (hρσ : ∀ ω, ρ ω ≤ σ ω) {A : Set Ω} (hA : MeasurableSet[ℱ sa] A) {t : ℝ≥0}
    (hst : sa ≤ t) (htb : t ≤ sb) {B : ℝ}
    (hB : ∀ s, sa < s → s ≤ t → ∫ ω, A.indicator (fun ω => if s ≤ ρ ω then phiPath (QD.indicator Λobs) Cf (1 + η)
      (walkMatrix c Λ) ⟨E', η⟩ H' (branchProc c sa sb ⟨E', η⟩ H') s ω else 0) ω ∂P ≤ B) :
    let φ := phiPath (QD.indicator Λobs) Cf (1 + η) (walkMatrix c Λ) ⟨E', η⟩ H' (branchProc c sa sb ⟨E', η⟩ H')
    ∫ ω, A.indicator (fun ω => φ (min t (ρ ω)) ω) ω ∂P ≤ ∫ ω, A.indicator (φ sa) ω ∂P +
      (timeIntegral (stretchDrift Cf Ck (M8.radius ℓin) η Λobs.card) sa t +
        B * timeIntegral (stretchRate Cf ((4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 +
          CV * M8.radius ℓin ^ 8) * υ) η) sa t) := by
  intro φ
  have hM0 : 0 < M := hM
  have hℓ0 : 0 ≤ ℓin := by linarith
  have hR0 : 0 ≤ M8.radius ℓin := Real.rpow_nonneg hℓ0 _
  have hβ0 : 0 ≤ (4 * CU * M8.radius ℓin ^ 151 + CV * M8.radius ℓin ^ 154 + CV * M8.radius ℓin ^ 8) * υ := by
    positivity
  have hσb : ∀ ω, σ ω ≤ sb := h.le_fin
  have hb1 : (sb : ℝ) ≤ 1 := hsb.trans hsF1.le
  have ht1 : 0 < 1 - (t : ℝ) + η := by
    have : (t : ℝ) ≤ sb := NNReal.coe_le_coe.2 htb
    linarith
  obtain ⟨K, Kn, hK0, hKn0, hV, hN⟩ := stretch_bounds hstab hc0 hc1 hbox hc hdeg hM0 hA' hre hη hη1 hLA
    (by linarith : μ ≤ 1 / 4) (hst₀.trans hsa) hb1 Λobs hCf.le hσb hlive
  refine stretch_expect_patch hIto hFormula hEx hIso hpar h _ Cf (1 + η) hρ hsρ hρσ hA hst
    (fun s ω h1 h2 => hV s ω h1 (h2.trans (hρσ ω))) hK0 (measurable_stretchDrift _ _ _ _ _)
    (measurable_stretchRate _ _ _) (fun s _ h2 => stretchDrift_bounds hCf.le h2 ht1)
    (fun s _ h2 => stretchRate_bounds hCf.le hβ0 h2 ht1) (fun ω s h1 h2 => ?_) hKn0
    (fun ω ι s h1 h2 => hN ω ι s h1 (h2.trans (hρσ ω))) hB
  have h2' := h2.trans (hρσ ω)
  have hs1 : s₀ ≤ (s : ℝ) := hsa.trans (NNReal.coe_le_coe.2 h1)
  have hs2 : (s : ℝ) ≤ sF := (NNReal.coe_le_coe.2 (h2'.trans (hσb ω))).trans hsb
  have key := drift_good hstab hc0 hc1 hDL hCf hCU hCV hL₀ hL hμ0 hμε hμ16 hΛ hbox hc hdeg hM hE hη hη1 hs₀ hs₀F hsF1
    hq1 hqv hqs1 hqs hυ0 hυ1 hβ hb1 hs1 hs2 (hlive ω s h1 h2') Λobs
  simp only [driftPath, phiPath, pairX, pairD, pairN, branchProc_eq h1 (h2'.trans (hσb ω)) ω, stretchDrift,
    stretchRate]
  exact key
