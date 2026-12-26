module

public import QD.Proofs.M8Square.StretchIto
public import QD.Proofs.M8Square.ZeroMean
public import QD.Proofs.M8Square.DriftInt
public import QD.Proofs.M8Square.StopMeas

/-!
# Lemma 13.10, Step 3 on one stretch: the expectation of `b + C_f Q_f` at `t ∧ σ`

proof of Lemma 13.10 ("Thereafter integrate the upper drift of Step 1. The stopped stochastic integrals have zero
expectation, since the finite volume and positive imaginary parts give bounded coefficients up to stopping").

* `ItoSetup.mono_stop`: the Itô setting of a stretch stays one for a smaller stopping time `ρ ∈ [s_in, σ]` (for the stop of the
  comparison, which comes before the exit of the good set).
* `intervalIntegrable_driftPath`: the Itô drift of `φ` is integrable along every good path (`LegsGood`).
* `stretch_expect`: in the Itô setting, `stretch_ito` (Itô's formula), `integral_stopped_eq_zero` (zero mean of the noise) and
  `integral_stopped_le` (integration of the upper drift) give
  `E φ(t ∧ σ) ≤ E φ(s_in) + ∫_{s_in}^t A + B ∫_{s_in}^t β`, `φ_s = phiV f c_f a (s, X_s)` (`phiPath`), under: `0 ≤ φ ≤ K` on
  `[s_in, σ]`, the drift bound `driftV ≤ A(s) + β(s) φ_s` on `[s_in, σ]` (Step 1: `drift_live`), the noise integrand `≤ K_n` on
  `(s_in, σ]`, and `E[φ_s; s ≤ σ] ≤ B` on `(s_in, t]` (the `b_*` of the absorption). The joint measurability of `φ` stopped at
  `σ` is `measurable_phiPath_clamp` (`StopMeas`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- `φ_s = phiV f c a (s, X_s)` along the path. -/
noncomputable def phiPath (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (z : ℂ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  phiV f cf a₀ (s, pairX S z H' g s ω)

/-- The Itô drift of `φ` along the path. -/
noncomputable def driftPath (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (z : ℂ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  driftV f cf a₀ s (pairX S z H' g s ω) (pairD S z H' g s ω) (fun ι => pairN S z H' g ι s ω)

/-- The Itô noise of `φ` along the path, in direction `ι`. -/
noncomputable def noisePath (f : Λ → ℂ) (cf a₀ : ℝ) (S : Matrix Λ Λ ℝ) (z : ℂ)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (ι : CubeDirection Λ M) (s : ℝ≥0)
    (ω : Ω) : ℝ :=
  noiseV f cf a₀ s (pairX S z H' g s ω) (pairN S z H' g ι s ω)

section Good

variable {S : Matrix Λ Λ ℝ} {z : ℂ} {sIn : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {g : ℝ≥0 → Ω → Λ → ℂ} {e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M} {n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M}
  {ω : Ω}

/-- **The drift of `φ` is integrable along a good path** (`X`, `N_ι` continuous, the drift `D` of `X` integrable). -/
lemma intervalIntegrable_driftPath (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω)
    {t : ℝ≥0} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) (f : Λ → ℂ) (cf a₀ : ℝ) :
    IntervalIntegrable (fun r : ℝ => driftPath f cf a₀ S z H' g r.toNNReal ω) volume sIn t := by
  obtain ⟨⟨-, -, -, -, c1, n1⟩, ⟨-, -, -, -, c2, n2⟩⟩ := hg t h1 h2
  have hX : ContinuousOn (fun r : ℝ => pairX S z H' g r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) := by
    have hF : ContinuousOn (fun r : ℝ =>
        pairCLM (Matrix.of.symm (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))))
          (Matrix.of.symm (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)))))
        (Set.uIcc (sIn : ℝ) t) :=
      (pairCLM.continuous.comp_continuousOn c1).clm_apply c2
    refine hF.congr fun r _ => ?_
    simp only [pairCLM_apply]
    rfl
  have hN : ∀ ι, ContinuousOn (fun r : ℝ => pairN S z H' g ι r.toNNReal ω) (Set.uIcc (sIn : ℝ) t) := fun ι => by
    have hF : ContinuousOn (fun r : ℝ =>
        pairCLM (Matrix.of.symm (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))))
          (Matrix.of.symm (resolventNoise S r.toNNReal
            (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) ι)) +
        pairCLM (Matrix.of.symm (resolventNoise S r.toNNReal
            (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) ι))
          (Matrix.of.symm (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω)))))
        (Set.uIcc (sIn : ℝ) t) :=
      ((pairCLM.continuous.comp_continuousOn c1).clm_apply (n2 ι)).add
        ((pairCLM.continuous.comp_continuousOn (n1 ι)).clm_apply c2)
    exact hF.congr fun r _ => pairNoise_eq_clm S _ _ _ ι
  have hD : IntervalIntegrable (fun r : ℝ => pairD S z H' g r.toNNReal ω) volume sIn t :=
    intervalIntegrable_pairDrift hg h1 h2
  have hb : IntervalIntegrable (fun r : ℝ => massL f (pairD S z H' g r.toNNReal ω)) volume sIn t :=
    QD.Lib.ItoTools.intervalIntegrable_clm_apply continuousOn_const hD
  have hq : IntervalIntegrable (fun r : ℝ => sqForm f (pairX S z H' g r.toNNReal ω) (pairD S z H' g r.toNNReal ω))
      volume sIn t :=
    QD.Lib.ItoTools.intervalIntegrable_clm_apply ((sqForm f).continuous.comp_continuousOn hX) hD
  have hNN : ContinuousOn (fun r : ℝ => ∑ ι, sqForm f (pairN S z H' g ι r.toNNReal ω) (pairN S z H' g ι r.toNNReal ω))
      (Set.uIcc (sIn : ℝ) t) :=
    continuousOn_finsetSum _ fun ι _ => ((sqForm f).continuous.comp_continuousOn (hN ι)).clm_apply (hN ι)
  have hXX : ContinuousOn (fun r : ℝ => sqForm f (pairX S z H' g r.toNNReal ω) (pairX S z H' g r.toNNReal ω))
      (Set.uIcc (sIn : ℝ) t) :=
    ((sqForm f).continuous.comp_continuousOn hX).clm_apply hX
  have hco : ContinuousOn (fun r : ℝ => a₀ - ((r.toNNReal : ℝ≥0) : ℝ)) (Set.uIcc (sIn : ℝ) t) :=
    (continuous_const.sub (NNReal.continuous_coe.comp continuous_real_toNNReal)).continuousOn
  exact hb.add ((((hq.const_mul 2).add hNN.intervalIntegrable).continuousOn_mul hco).sub
    hXX.intervalIntegrable |>.const_mul cf)

end Good

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {c : Cond}
  {z : ℂ} {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

/-- The Itô setting for a smaller stopping time. -/
lemma ItoSetup.mono_stop (h : ItoSetup P ℱ W S z sIn sFin σ H' g) {ρ : Ω → ℝ≥0}
    (hρ : IsStoppingTime ℱ fun ω => (ρ ω : WithTop ℝ≥0)) (hsρ : ∀ ω, sIn ≤ ρ ω) (hρσ : ∀ ω, ρ ω ≤ σ ω) :
    ItoSetup P ℱ W S z sIn sFin ρ H' g where
  brownian := h.brownian
  continuous_W := h.continuous_W
  start_le_fin := h.start_le_fin
  fin_le_one := h.fin_le_one
  isStopping := hρ
  start_le := hsρ
  le_fin := fun ω => (hρσ ω).trans (h.le_fin ω)
  measurable_start := h.measurable_start
  hermitian_start := h.hermitian_start
  input := h.input
  adapted_g := h.adapted_g
  continuousOn_g := fun ω => (h.continuousOn_g ω).mono (Set.Icc_subset_Icc le_rfl (hρσ ω))
  branch := fun t ω h1 h2 => h.branch t ω h1 (h2.trans (hρσ ω))

/-- `φ` at `s_in ∨ (s ∧ σ)` is jointly measurable. -/
lemma measurable_phiPath_clamp (h : ItoSetup P ℱ W S z sIn sFin σ H' g) (f : Λ → ℂ) (cf a₀ : ℝ) :
    Measurable fun p : ℝ≥0 × Ω => phiPath f cf a₀ S z H' g (max sIn (min p.1 (σ p.2))) p.2 := by
  have hΦ : Measurable fun p : ℝ≥0 × InState Λ M =>
      phiV f cf a₀ (((p.1 : ℝ≥0) : ℝ), Matrix.of.symm (twoRes (resAt S z p) (resAt S z p)ᴴ)) :=
    (contDiff_phiV f cf a₀).continuous.measurable.comp ((measurable_time_fst (Λ := Λ) (M := M)).prodMk
      (measurable_pairAt S z))
  exact measurable_clamp_comp h hΦ

/-- **The expectation on one stretch** (see the module docstring). -/
theorem stretch_expect [IsProbabilityMeasure P] (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt)
    (hEx : QD.ItoIntegralExists.Stmt) (hIso : QD.ItoIsometry.Stmt) (hpar : ItoSetup.ItoParams Λ M c z)
    (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g) (f : Λ → ℂ) (cf a₀ : ℝ) {A β : ℝ≥0 → ℝ} {t : ℝ≥0}
    {K KA Kβ Kn B : ℝ} (hst : sIn ≤ t)
    (hV : ∀ s ω, sIn ≤ s → s ≤ σ ω →
      0 ≤ phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω ∧ phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω ≤ K) (hK : 0 ≤ K)
    (hA : Measurable A) (hβ : Measurable β) (hAK : ∀ s, sIn ≤ s → s ≤ t → 0 ≤ A s ∧ A s ≤ KA)
    (hβK : ∀ s, sIn ≤ s → s ≤ t → 0 ≤ β s ∧ β s ≤ Kβ)
    (hD : ∀ ω s, sIn ≤ s → s ≤ σ ω → driftPath f cf a₀ (walkMatrix c Λ) z H' g s ω ≤
      A s + β s * phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω)
    (hKn : 0 ≤ Kn) (hN : ∀ ω ι s, sIn < s → s ≤ σ ω → |noisePath f cf a₀ (walkMatrix c Λ) z H' g ι s ω| ≤ Kn)
    (hB : ∀ s, sIn < s → s ≤ t →
      ∫ ω, (if s ≤ σ ω then phiPath f cf a₀ (walkMatrix c Λ) z H' g s ω else 0) ∂P ≤ B) :
    ∫ ω, phiPath f cf a₀ (walkMatrix c Λ) z H' g (min t (σ ω)) ω ∂P ≤
      ∫ ω, phiPath f cf a₀ (walkMatrix c Λ) z H' g sIn ω ∂P + timeIntegral A sIn t + B * timeIntegral β sIn t := by
  obtain ⟨Bn, NV, hNV, hB0, hBae, hform⟩ := stretch_ito hIto hFormula hEx hpar h f cf a₀
  obtain ⟨e₁, N₁, e₂, N₂, n₁, n₂, -, -, -, -, hg⟩ := h.exists_legsGood hIto hpar
  have hDi : ∀ᵐ ω ∂P, IntervalIntegrable (fun x : ℝ => driftPath f cf a₀ (walkMatrix c Λ) z H' g x.toNNReal ω)
      volume sIn (min t (σ ω)) := by
    filter_upwards [hg] with ω hω
    exact intervalIntegrable_driftPath hω (le_min hst (h.start_le ω)) (min_le_right _ _) f cf a₀
  have hBK : ∀ᵐ ω ∂P, ∀ ι s, |Bn ι s ω| ≤ Kn := by
    filter_upwards [hBae] with ω hω ι s
    rw [hω ι s]
    split_ifs with hs
    · exact hN ω ι s hs.1 hs.2
    · rw [abs_zero]
      exact hKn
  obtain ⟨hNi, hN0⟩ := integral_stopped_eq_zero hEx hIso h.brownian_cube hNV h.isStopping hB0 hBK t
  have hdec : ∀ᵐ ω ∂P, phiPath f cf a₀ (walkMatrix c Λ) z H' g (min t (σ ω)) ω =
      phiPath f cf a₀ (walkMatrix c Λ) z H' g sIn ω + NV (min t (σ ω)) ω +
        timeIntegral (fun s => driftPath f cf a₀ (walkMatrix c Λ) z H' g s ω) sIn (min t (σ ω)) := by
    filter_upwards [hform] with ω hω
    exact hω _ (le_min hst (h.start_le ω)) (min_le_right _ _)
  exact integral_stopped_le hst h.start_le (measurable_stop_of_setup h) hV hK hA hβ hAK hβK
    (measurable_phiPath_clamp h f cf a₀) hdec
    (ae_of_all _ fun ω s h1 h2 => hD ω s h1 (h2.trans (min_le_right _ _))) hDi hNi hN0 hB

end QD.M8Square
