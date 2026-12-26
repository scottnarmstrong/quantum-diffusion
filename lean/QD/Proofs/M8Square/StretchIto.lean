module

public import QD.Proofs.M8Square.PhiCalc
public import QD.Lib.M8Stretch.Ito
public import QD.Lib.TimeIto

/-!
# Lemma 13.10, Step 1: Itô's formula for `b + C_f Q_f` on one stretch

In the Itô setting of one stretch (`QD.Lib.M8Stretch.ItoSetup`, the stop `σ`), with
`X_t = 𝒳(G_t, G_t^*)` (`pairX`), its drift over all roots `D_t` (`pairD`) and its noises `N_ι` (`pairN`),
`QD.Lib.M8Stretch.ItoSetup.exists_pairIto` and Itô's formula for `φ(t, X_t)` (`QD.Lib.TimeIto.time_ito`) give
(`stretch_ito`): almost surely, for `t ∈ [s_in, σ]`,
`φ(t, X_t) = φ(s_in, X_{s_in}) + N^V_t + ∫_{s_in}^t driftV(s, X_s, D_s, N_s) ds`, with `φ = phiV f c a` and `N^V` an Itô integral
whose integrand is, almost surely, `noiseV(s, X_s, N_{ι,s})` on `(s_in, σ]` and zero elsewhere.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.M8Square

open QD.Lib.M8Stretch QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- `X_t = 𝒳(G_t, G_t^*)` on the entries. -/
noncomputable def pairX (S : Matrix Λ Λ ℝ) (z : ℂ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (twoRes (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ)

/-- The drift of `X` over all roots. -/
noncomputable def pairD (S : Matrix Λ Λ ℝ) (z : ℂ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (M3.pairDriftOn S t (shiftedResolvent (H' t ω) S t z (g t ω))
    (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ Finset.univ)

/-- The noise of `X` in direction `ι`. -/
noncomputable def pairN (S : Matrix Λ Λ ℝ) (z : ℂ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℝ≥0 → Ω → Λ → ℂ) (ι : CubeDirection Λ M) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  Matrix.of.symm (pairNoise S t (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ ι)

/-- The drift of `X`, cut to `[s_in, σ]`. -/
noncomputable def pairDcut (S : Matrix Λ Λ ℝ) (z : ℂ) (sIn : ℝ≥0) (σ : Ω → ℝ≥0)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (t : ℝ≥0) (ω : Ω) : Λ → Λ → ℂ :=
  if sIn ≤ t ∧ t ≤ σ ω then pairD S z H' g t ω else 0

section Good

variable {S : Matrix Λ Λ ℝ} {z : ℂ} {sIn : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {g : ℝ≥0 → Ω → Λ → ℂ} {e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M} {n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M}
  {ω : Ω}

lemma pairCLM_legs (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) {s : ℝ≥0} (h1 : sIn ≤ s) (h2 : s ≤ σ ω) :
    pairCLM (e₁ s ω) (e₂ s ω) = pairX S z H' g s ω := by
  obtain ⟨⟨a1, -⟩, ⟨b1, -⟩⟩ := hg s h1 h2
  rw [a1, b1, pairCLM_apply]
  rfl

lemma intervalIntegrable_pairDcut (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => pairDcut S z sIn σ H' g r.toNNReal ω) volume sIn t := by
  refine (intervalIntegrable_live sIn (σ ω) _ (fun hσ => intervalIntegrable_pairDrift hg hσ le_rfl) t).congr
    fun r _ => ?_
  by_cases hr : sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω
  · rw [Set.indicator_of_mem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω}) hr]
    exact (ite_eq_left hr).symm
  · rw [Set.indicator_of_notMem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω}) hr]
    exact (ite_eq_right hr).symm

lemma timeIntegral_pairDcut {t : ℝ≥0} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) :
    timeIntegral (fun s => pairDcut S z sIn σ H' g s ω) sIn t = timeIntegral (fun s => pairD S z H' g s ω) sIn t := by
  rw [timeIntegral, timeIntegral]
  exact intervalIntegral.integral_congr fun r hr => ite_eq_left (live_of_mem h1 h2 hr)

end Good

section Stretch

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {c : Cond} {z : ℂ}
  {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}

/-- **Itô's formula for `φ(t, X_t)` on the stretch** (see the module docstring). -/
theorem stretch_ito (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hEx : QD.ItoIntegralExists.Stmt)
    (hpar : QD.Lib.M8Stretch.ItoSetup.ItoParams Λ M c z) (h : ItoSetup P ℱ W (walkMatrix c Λ) z sIn sFin σ H' g)
    (f : Λ → ℂ) (cf a : ℝ) :
    ∃ (B : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (NV : ℝ≥0 → Ω → ℝ),
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) B NV ∧ (∀ ι s ω, σ ω < s → B ι s ω = 0) ∧
      (∀ᵐ ω ∂P, ∀ ι s, B ι s ω = if sIn < s ∧ s ≤ σ ω then
        noiseV f cf a s (pairX (walkMatrix c Λ) z H' g s ω) (pairN (walkMatrix c Λ) z H' g ι s ω) else 0) ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        phiV f cf a (t, pairX (walkMatrix c Λ) z H' g t ω) = phiV f cf a (sIn, pairX (walkMatrix c Λ) z H' g sIn ω) +
          NV t ω + timeIntegral (fun s => driftV f cf a s (pairX (walkMatrix c Λ) z H' g s ω)
            (pairD (walkMatrix c Λ) z H' g s ω) (fun ι => pairN (walkMatrix c Λ) z H' g ι s ω)) sIn t := by
  obtain ⟨e₁, N₁, e₂, N₂, n₁, n₂, he₁, he₂, hN₁, hN₂, hg⟩ := h.exists_legsGood hIto hpar
  obtain ⟨Nφ, hNφ, hdecX⟩ := h.exists_pairIto hFormula hEx he₁ he₂ hN₁ hN₂ hg
  have hcont : Continuous fun q : OrbE Λ M × OrbE Λ M => pairCLM q.1 q.2 :=
    (pairCLM.continuous.comp continuous_fst).clm_apply continuous_snd
  have hZ : IsStronglyProgressive ℱ fun t ω => pairCLM (e₁ t ω) (e₂ t ω) := by
    intro i
    have h2 := (he₁ i).prodMk (he₂ i)
    exact hcont.comp_stronglyMeasurable (f := fun p : Set.Iic i × Ω => (e₁ p.1 p.2, e₂ p.1 p.2)) h2
  have hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => pairDcut (walkMatrix c Λ) z sIn σ H' g s.toNNReal ω) volume
      (sIn : ℝ) t := by
    filter_upwards [hg] with ω hω t using intervalIntegrable_pairDcut hω t
  have hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ (σ ω : WithTop ℝ≥0) →
      pairCLM (e₁ t ω) (e₂ t ω) = pairCLM (e₁ sIn ω) (e₂ sIn ω) + (Nφ t ω - Nφ sIn ω) +
        timeIntegral (fun s => pairDcut (walkMatrix c Λ) z sIn σ H' g s ω) sIn t ∧ (t : ℝ) < sFin + 1 := by
    filter_upwards [hg, hdecX] with ω hω hd t h1 h2
    have h2' := WithTop.coe_le_coe.1 h2
    have hσ := h1.trans h2'
    have e0 := hd sIn le_rfl hσ
    have e1 := hd t h1 h2'
    rw [timeIntegral, intervalIntegral.integral_same, add_zero, left_eq_add] at e0
    refine ⟨?_, ?_⟩
    · rw [pairCLM_legs hω h1 h2', pairCLM_legs hω le_rfl hσ, timeIntegral_pairDcut h1 h2', e0, sub_zero]
      exact e1
    · have := NNReal.coe_le_coe.2 (h2'.trans (h.le_fin ω))
      linarith
  obtain ⟨NV, hNV, hform⟩ := QD.Lib.TimeIto.time_ito hFormula h.brownian_cube (e := sFin + 1)
    (contDiff_phiV f cf a).contDiffOn h.isStopping hZ hNφ hD hdec
  refine ⟨_, NV, hNV, fun ι s ω hs => Set.indicator_of_notMem
    (s := {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)}) (fun h' => absurd (WithTop.coe_le_coe.1 h'.2) (not_le.2 hs)) _,
    ?_, ?_⟩
  · filter_upwards [hg] with ω hω ι s
    by_cases hl : sIn ≤ s ∧ s ≤ σ ω
    · rw [Set.indicator_of_mem (s := {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)})
        ⟨hl.1, WithTop.coe_le_coe.2 hl.2⟩, pairCLM_legs hω hl.1 hl.2]
      by_cases hs : sIn < s
      · rw [ite_eq_left ⟨hs, hl.2⟩, ite_eq_left ⟨hs, hl.2⟩, ito_noise_phiV]
        rfl
      · rw [ite_eq_right fun h' => hs h'.1, ite_eq_right fun h' => hs h'.1, Prod.mk_zero_zero, map_zero]
    · rw [Set.indicator_of_notMem (s := {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)})
        fun h' => hl ⟨h'.1, WithTop.coe_le_coe.1 h'.2⟩, ite_eq_right fun h' => hl ⟨h'.1.le, h'.2⟩]
  · filter_upwards [hg, hform] with ω hω hf t h1 h2
    have e := hf t h1 (WithTop.coe_le_coe.2 h2)
    rw [pairCLM_legs hω h1 h2, pairCLM_legs hω le_rfl (h1.trans h2)] at e
    rw [e]
    congr 1
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr => ?_)
    obtain ⟨hr1, hr2⟩ := live_of_mem h1 h2 (Set.uIoc_subset_uIcc hr)
    rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 h1)] at hr
    have hr0 : sIn < r.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hr.1
    dsimp only
    rw [pairCLM_legs hω hr1 hr2, ← ito_drift_phiV]
    simp only [pairDcut, pairN, ite_eq_left (And.intro hr1 hr2), ite_eq_left (And.intro hr0 hr2)]

end Stretch

end QD.M8Square
