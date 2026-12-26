module

public import QD.Lib.M8Stretch.ItoLeg
public import QD.Lib.M8Stretch.ItoProg
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists

/-!
# `QD.Lib.M8Stretch`: Itô's formula for `X = 𝒳(G, G^*)` on the stopped interval

From the two factors `G`, `G^*` (`QD.Lib.M8Stretch.ItoSetup.exists_legs`), Itô's formula (`ItoFormula`) for the bilinear
map `𝒳` (`QD.Lib.PairIncrement.pairCLM`, `fderiv_bilin_diag`) gives, almost surely for `t ∈ [s_in, σ]`,
`X_t = X_{s_in} + Nφ_t + ∫_{s_in}^t (drift of X over all roots)` (`exists_pairIto`), with `Nφ` the Itô integral of the noise of
`X` (`QD.pairNoise`) cut to `[s_in, σ]`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix

namespace QD.Lib.M8Stretch

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma side_false {n : Type*} (A : Matrix n n ℂ) : side false A = A := rfl

lemma side_true {n : Type*} (A : Matrix n n ℂ) : side true A = Aᴴ := rfl

/-- The noise of `X = 𝒳(A, B)` through the bilinear map `𝒳`. -/
lemma pairNoise_eq_clm (S : Matrix Λ Λ ℝ) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (ι : CubeDirection Λ M) :
    Matrix.of.symm (pairNoise S s A B ι) = pairCLM (Matrix.of.symm A) (Matrix.of.symm (resolventNoise S s B ι)) +
      pairCLM (Matrix.of.symm (resolventNoise S s A ι)) (Matrix.of.symm B) := by
  simp only [pairCLM_apply, Equiv.apply_symm_apply, pairNoise]
  rw [add_comm]
  rfl

/-- The drift of `X = 𝒳(A, B)` over all roots through the bilinear map `𝒳`. -/
lemma pairDrift_eq_clm (S : Matrix Λ Λ ℝ) (s : ℝ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix.of.symm (M3.pairDriftOn S s A B Finset.univ) =
      pairCLM (Matrix.of.symm A) (Matrix.of.symm (M3.resolventDriftOn S s B Finset.univ)) +
        pairCLM (Matrix.of.symm (M3.resolventDriftOn S s A Finset.univ)) (Matrix.of.symm B) +
        ∑ ι, pairCLM (Matrix.of.symm (resolventNoise S s A ι)) (Matrix.of.symm (resolventNoise S s B ι)) := by
  simp only [pairCLM_apply, Equiv.apply_symm_apply]
  rw [M3.pairDriftOn, Finset.sum_fiberwise]
  have hL : ∀ X : Matrix Λ Λ ℂ, Matrix.of.symm X = (Matrix.ofLinearEquiv ℝ).symm X := fun _ => rfl
  rw [hL, map_add, map_add, map_sum, add_comm ((Matrix.ofLinearEquiv ℝ).symm (twoRes _ _))]
  rfl

variable {Ω : Type} {mΩ : MeasurableSpace Ω}

/-- On the path `ω`, both factors `G` and `G^*` of `X` have the facts of `LegAt` at every time of `[s_in, σ]`. -/
def LegsGood (S : Matrix Λ Λ ℝ) (z : ℂ) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (g : ℝ≥0 → Ω → Λ → ℂ) (e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M) (n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M)
    (ω : Ω) : Prop :=
  ∀ t, sIn ≤ t → t ≤ σ ω → LegAt S z sIn H' g false e₁ N₁ n₁ t ω ∧ LegAt S z sIn H' g true e₂ N₂ n₂ t ω

/-- The drift of the pair `(G, G^*)` on the stopped interval, zero elsewhere. -/
noncomputable def pairDP (S : Matrix Λ Λ ℝ) (z : ℂ) (sIn : ℝ≥0) (σ : Ω → ℝ≥0)
    (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (s : ℝ≥0) (ω : Ω) :
    OrbE Λ M × OrbE Λ M :=
  if sIn ≤ s ∧ s ≤ σ ω then
    (Matrix.of.symm (M3.resolventDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω)) Finset.univ),
      Matrix.of.symm (M3.resolventDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ Finset.univ))
  else 0

section Good

variable {S : Matrix Λ Λ ℝ} {z : ℂ} {sIn : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {g : ℝ≥0 → Ω → Λ → ℂ} {e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M} {n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M}
  {ω : Ω}

lemma live_of_mem {t : ℝ≥0} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) {r : ℝ} (hr : r ∈ Set.uIcc (sIn : ℝ) t) :
    sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω := by
  rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 h1)] at hr
  exact ⟨NNReal.le_toNNReal_of_coe_le hr.1, (Real.toNNReal_le_iff_le_coe.2 hr.2).trans h2⟩

/-- The drift of the pair integrated over a live interval. -/
lemma timeIntegral_pairDP (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) {t : ℝ≥0} (h1 : sIn ≤ t)
    (h2 : t ≤ σ ω) :
    IntervalIntegrable (fun r : ℝ => pairDP S z sIn σ H' g r.toNNReal ω) volume sIn t ∧
    timeIntegral (fun s => pairDP S z sIn σ H' g s ω) sIn t =
      (timeIntegral (fun s => Matrix.of.symm (M3.resolventDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))
          Finset.univ)) sIn t,
        timeIntegral (fun s => Matrix.of.symm (M3.resolventDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ
          Finset.univ)) sIn t) := by
  obtain ⟨⟨-, -, i1, -⟩, ⟨-, -, i2, -⟩⟩ := hg t h1 h2
  have hp : IntervalIntegrable (fun r : ℝ => (Matrix.of.symm (M3.resolventDriftOn S r.toNNReal
          (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) Finset.univ),
        Matrix.of.symm (M3.resolventDriftOn S r.toNNReal
          (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) Finset.univ)))
      volume sIn t := ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
  have heq : Set.EqOn (fun r : ℝ => pairDP S z sIn σ H' g r.toNNReal ω)
      (fun r : ℝ => (Matrix.of.symm (M3.resolventDriftOn S r.toNNReal
          (side false (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) Finset.univ),
        Matrix.of.symm (M3.resolventDriftOn S r.toNNReal
          (side true (shiftedResolvent (H' r.toNNReal ω) S r.toNNReal z (g r.toNNReal ω))) Finset.univ)))
      (Set.uIcc (sIn : ℝ) t) := fun r hr => ite_eq_left (live_of_mem h1 h2 hr)
  refine ⟨hp.congr fun r hr => (heq (Set.uIoc_subset_uIcc hr)).symm, ?_⟩
  rw [timeIntegral, intervalIntegral.integral_congr heq]
  exact Prod.ext ((ContinuousLinearMap.fst ℝ _ _).intervalIntegral_comp_comm hp).symm
    ((ContinuousLinearMap.snd ℝ _ _).intervalIntegral_comp_comm hp).symm

/-- The noise of `X` at a live time of a good path, through the derivative of `𝒳`. -/
lemma noise_live (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) {s : ℝ≥0} (h1 : sIn ≤ s) (h2 : s ≤ σ ω)
    (ι : CubeDirection Λ M) :
    fderiv ℝ (fun p : OrbE Λ M × OrbE Λ M => pairCLM p.1 p.2) (e₁ s ω, e₂ s ω) (n₁ ι s ω, n₂ ι s ω) =
      Matrix.of.symm (pairNoise S s (shiftedResolvent (H' s ω) S s z (g s ω))
        (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ ι) := by
  obtain ⟨-, hφ1, -⟩ := fderiv_bilin_diag (pairCLM (Λ := Λ) (M := M))
  obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩⟩ := hg s h1 h2
  rw [hφ1]
  dsimp only
  rw [a1, b1, a2 ι, b2 ι, pairNoise_eq_clm]
  rfl

/-- The drift of `X` at a live time of a good path, through the derivatives of `𝒳` (Itô's formula). -/
lemma drift_live (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) {s : ℝ≥0} (h1 : sIn ≤ s) (h2 : s ≤ σ ω) :
    fderiv ℝ (fun p : OrbE Λ M × OrbE Λ M => pairCLM p.1 p.2) (e₁ s ω, e₂ s ω) (pairDP S z sIn σ H' g s ω) +
      (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ (fun p : OrbE Λ M × OrbE Λ M => pairCLM p.1 p.2)) (e₁ s ω, e₂ s ω)
        (n₁ ι s ω, n₂ ι s ω) (n₁ ι s ω, n₂ ι s ω) =
      Matrix.of.symm (M3.pairDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))
        (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ Finset.univ) := by
  obtain ⟨-, hφ1, hφ2⟩ := fderiv_bilin_diag (pairCLM (Λ := Λ) (M := M))
  obtain ⟨⟨a1, a2, -⟩, ⟨b1, b2, -⟩⟩ := hg s h1 h2
  have hD : pairDP S z sIn σ H' g s ω =
      (Matrix.of.symm (M3.resolventDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω)) Finset.univ),
        Matrix.of.symm (M3.resolventDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ Finset.univ)) :=
    ite_eq_left ⟨h1, h2⟩
  simp only [hφ1, hφ2, hD, ← Finset.smul_sum, smul_smul]
  rw [show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, pairDrift_eq_clm]
  simp only [a1, b1, a2, b2, side_false, side_true]

/-- The drift of the pair is integrable from `s_in` on a good path. -/
lemma intervalIntegrable_pairDP (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) (t : ℝ≥0) :
    IntervalIntegrable (fun r : ℝ => pairDP S z sIn σ H' g r.toNNReal ω) volume sIn t := by
  refine (intervalIntegrable_live sIn (σ ω) _ (fun hσ => (timeIntegral_pairDP hg hσ le_rfl).1) t).congr fun r _ => ?_
  by_cases hr : sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω
  · exact Set.indicator_of_mem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω}) hr _
  · rw [Set.indicator_of_notMem (s := {r : ℝ | sIn ≤ r.toNNReal ∧ r.toNNReal ≤ σ ω}) hr]
    exact (ite_eq_right hr).symm

/-- The decomposition of the pair `(G, G^*)` at a live time of a good path. -/
lemma decomp_pair (hg : LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) {t : ℝ≥0} (h1 : sIn ≤ t) (h2 : t ≤ σ ω) :
    (e₁ t ω, e₂ t ω) = (e₁ sIn ω, e₂ sIn ω) + ((N₁ t ω, N₂ t ω) - (N₁ sIn ω, N₂ sIn ω)) +
      timeIntegral (fun s => pairDP S z sIn σ H' g s ω) sIn t := by
  obtain ⟨⟨a1, -, -, a4, -⟩, ⟨b1, -, -, b4, -⟩⟩ := hg t h1 h2
  obtain ⟨⟨a0, -⟩, ⟨b0, -⟩⟩ := hg sIn le_rfl (h1.trans h2)
  rw [(timeIntegral_pairDP hg h1 h2).2, a1, b1, a0, b0]
  exact Prod.ext a4 b4

end Good

namespace ItoSetup

variable {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {S : Matrix Λ Λ ℝ} {z : ℂ}
  {sIn sFin : ℝ≥0} {σ : Ω → ℝ≥0} {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
  {e₁ N₁ e₂ N₂ : ℝ≥0 → Ω → OrbE Λ M} {n₁ n₂ : CubeDirection Λ M → ℝ≥0 → Ω → OrbE Λ M}

/-- The Itô integral of the pair of noises is the pair of the Itô integrals (clause (4) of `ItoIntegralExists`). -/
lemma isItoIntegral_pair (hEx : QD.ItoIntegralExists.Stmt) (h : ItoSetup P ℱ W S z sIn sFin σ H' g)
    (hN₁ : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n₁ N₁)
    (hN₂ : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n₂ N₂) :
    IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) (fun ι s ω => (n₁ ι s ω, n₂ ι s ω))
      (fun t ω => (N₁ t ω, N₂ t ω)) := by
  have hl := (hEx Ω mΩ P ℱ _ _ h.brownian_cube (OrbE Λ M × OrbE Λ M)).2.2.2.1 _ _ _ _ 1 1
    (QD.Lib.Ito.isItoIntegral_linearMap hN₁ (LinearMap.inl ℝ (OrbE Λ M) (OrbE Λ M)))
    (QD.Lib.Ito.isItoIntegral_linearMap hN₂ (LinearMap.inr ℝ (OrbE Λ M) (OrbE Λ M)))
  convert hl using 2 <;> simp

/-- **Itô's formula for `X = 𝒳(G, G^*)`.** Almost surely, for `t ∈ [s_in, σ]`,
`X_t = X_{s_in} + Nφ_t + ∫_{s_in}^t (drift of X over all roots)`, with `Nφ` the Itô integral of the noise of `X` on `(s_in, σ]`. -/
lemma exists_pairIto (hFormula : QD.ItoFormula.Stmt) (hEx : QD.ItoIntegralExists.Stmt)
    (h : ItoSetup P ℱ W S z sIn sFin σ H' g) (he₁ : IsStronglyProgressive ℱ e₁) (he₂ : IsStronglyProgressive ℱ e₂)
    (hN₁ : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n₁ N₁)
    (hN₂ : IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) n₂ N₂)
    (hg : ∀ᵐ ω ∂P, LegsGood S z sIn σ H' g e₁ N₁ e₂ N₂ n₁ n₂ ω) :
    ∃ Nφ : ℝ≥0 → Ω → (Λ → Λ → ℂ),
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice) (fun ι t ω => if sIn < t ∧ t ≤ σ ω then
        Matrix.of.symm (pairNoise S t (shiftedResolvent (H' t ω) S t z (g t ω))
          (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ ι) else 0) Nφ ∧
      ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ σ ω →
        Matrix.of.symm (twoRes (shiftedResolvent (H' t ω) S t z (g t ω)) (shiftedResolvent (H' t ω) S t z (g t ω))ᴴ) =
          Matrix.of.symm (twoRes (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))
            (shiftedResolvent (H' sIn ω) S sIn z (g sIn ω))ᴴ) + Nφ t ω +
          timeIntegral (fun s => Matrix.of.symm (M3.pairDriftOn S s (shiftedResolvent (H' s ω) S s z (g s ω))
            (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ Finset.univ)) sIn t := by
  obtain ⟨hφ, -, -⟩ := fderiv_bilin_diag (pairCLM (Λ := Λ) (M := M))
  obtain ⟨Nφ, hNφ, hform⟩ := hFormula Ω mΩ P ℱ _ _ h.brownian_cube (OrbE Λ M × OrbE Λ M) (Λ → Λ → ℂ) Set.univ
    (fun p => pairCLM p.1 p.2) isOpen_univ hφ.contDiffOn sIn (fun ω => (σ ω : WithTop ℝ≥0)) h.isStopping
    (fun t ω => (e₁ t ω, e₂ t ω)) (fun ι s ω => (n₁ ι s ω, n₂ ι s ω)) (fun t ω => (N₁ t ω, N₂ t ω))
    (pairDP S z sIn σ H' g) (fun i => (he₁ i).prodMk (he₂ i)) (h.isItoIntegral_pair hEx hN₁ hN₂)
    (by filter_upwards [hg] with ω hω t using intervalIntegrable_pairDP hω t)
    (by
      filter_upwards [hg] with ω hω t h1 h2
      exact ⟨decomp_pair hω h1 (WithTop.coe_le_coe.1 h2), Set.mem_univ _⟩)
  refine ⟨Nφ, QD.Lib.ItoWindow.isItoIntegral_congr_ae_time hNφ
    (fun ℓ ι => progressive_dual (h.progressive_open (measurable_pairNoiseAt S z ι)) ℓ) ?_, ?_⟩
  · filter_upwards [hg] with ω hω ι
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (sIn : ℝ))] with s hs h0
    have hne : sIn ≠ s.toNNReal := fun e => hs (by rw [e, Real.coe_toNNReal s h0]; rfl)
    by_cases hl : sIn ≤ s.toNNReal ∧ s.toNNReal ≤ σ ω
    · rw [Set.indicator_of_mem (s := {ω' | sIn ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)})
        ⟨hl.1, WithTop.coe_le_coe.2 hl.2⟩, ite_eq_left ⟨lt_of_le_of_ne hl.1 hne, hl.2⟩]
      exact noise_live hω hl.1 hl.2 ι
    · rw [Set.indicator_of_notMem (s := {ω' | sIn ≤ s.toNNReal ∧ (s.toNNReal : WithTop ℝ≥0) ≤ (σ ω' : WithTop ℝ≥0)})
        fun h' => hl ⟨h'.1, WithTop.coe_le_coe.1 h'.2⟩, ite_eq_right fun h' => hl ⟨h'.1.le, h'.2⟩]
  · filter_upwards [hg, hform] with ω hω hf t h1 h2
    have hX : ∀ s : ℝ≥0, sIn ≤ s → s ≤ σ ω → pairCLM (e₁ s ω) (e₂ s ω) =
        Matrix.of.symm (twoRes (shiftedResolvent (H' s ω) S s z (g s ω)) (shiftedResolvent (H' s ω) S s z (g s ω))ᴴ) :=
      fun s hs1 hs2 => by
        obtain ⟨⟨a1, -⟩, ⟨b1, -⟩⟩ := hω s hs1 hs2
        rw [a1, b1, pairCLM_apply]
        rfl
    have e := hf t h1 (WithTop.coe_le_coe.2 h2)
    rw [hX t h1 h2, hX sIn le_rfl (h1.trans h2)] at e
    rw [e]
    congr 1
    exact intervalIntegral.integral_congr fun r hr =>
      drift_live hω (live_of_mem h1 h2 hr).1 (live_of_mem h1 h2 hr).2

end ItoSetup

end QD.Lib.M8Stretch
