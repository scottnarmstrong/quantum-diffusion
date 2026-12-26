module

public import QD.Proofs.M8Tail.PairAlg
public import QD.Statements.M2.M2Ito
public import QD.Statements.Background.ItoFormula
public import QD.Statements.Background.ItoIntegralExists

/-!
# `X = 𝒳(G, G*)` as an Itô process (proof of Lemma 13.9)

Step 1 of Lemma 13.9: "Write the differential of `X_s` as `X_sSX_s ds + dN_s + Y_s ds`, with `N_s` its martingale part."
On a Brownian interval with no input drift, Lemma 6.1 at `z` makes both factors `G` and `G*` Itô processes
(`QD.Lib.PairIncrement.exists_leg` with `l = false, true`), and `ItoFormula` for the bilinear `𝒳` gives
`dX = ∑_ι X'_ι dW_ι + M3.pairDriftOn(all roots) ds` (`pair_ito`), with `X'_ι = pairNoise`. Up to the stopped time, read
through progressive versions `G₁ = G`, `G₂ = G*` almost surely.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal ComplexConjugate
open QD.Lib.PairIncrement

namespace QD.M8Tail

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **`X = 𝒳(G, G*)` as an Itô process** with all roots, from Lemma 6.1 and Itô's formula, up to `τ = σ ∧ s_fin`. -/
theorem pair_ito (hIto : QD.M2Ito.Stmt) (hFormula : QD.ItoFormula.Stmt) (hExists : QD.ItoIntegralExists.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    {n : ℕ} (hΛ : IsCubeOfSide Λ n) (c : Cond) (hcl : ∀ x j, cstar ≤ c x j) (hcd : ∀ x, c.degree x ≤ 1 / 2)
    (hM : 1 ≤ M) {z : ℂ} (hz : z.re ∈ Set.Icc a b) (hz0 : 0 < z.im) (hz1 : z.im ≤ 1)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P ℱ W)
    {sIn sFin : ℝ≥0} {σ : Ω → WithTop ℝ≥0} (hIn : sIn ≤ sFin) (hFin : (sFin : ℝ) ≤ 1) (hσ : IsStoppingTime ℱ σ)
    (H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ)
    (hmeas : Measurable[ℱ sIn] (H sIn))
    (hherm : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin → (H t ω).IsHermitian)
    (hinput : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin → H t ω = H sIn ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hbranch : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin → (t : WithTop ℝ≥0) ≤ σ ω →
      IsUpperSolution (H t ω) (walkMatrix c Λ) t z (g t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω))
        (shiftedResolvent (H t ω) (walkMatrix c Λ) t z (g t ω)) * cplx (walkMatrix c Λ)))) :
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H t ω) S t z (g t ω)
    let τ : Ω → WithTop ℝ≥0 := fun ω => min (σ ω) (sFin : WithTop ℝ≥0)
    let DX : ℝ≥0 → Ω → (Λ → Λ → ℂ) := fun s ω => {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
      (fun ω' => Matrix.of.symm (M3.pairDriftOn S s (G s ω') (G s ω')ᴴ Finset.univ)) ω
    ∃ (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (NX : ℝ≥0 → Ω → (Λ → Λ → ℂ)),
      IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (twoRes (G₁ t ω) (G₂ t ω))) ∧
      IsItoIntegral P ℱ (fun ι : CubeDirection Λ M => W ι.toLattice)
        (fun ι s ω => {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
          (fun ω' => Matrix.of.symm (pairNoise S s (G₁ s ω') (G₂ s ω') ι)) ω) NX ∧
      ∀ᵐ ω ∂P, (∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => DX r.toNNReal ω) volume sIn t) ∧
        ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
          G₁ t ω = G t ω ∧ G₂ t ω = (G t ω)ᴴ ∧
          Matrix.of.symm (twoRes (G₁ t ω) (G₂ t ω)) = Matrix.of.symm (twoRes (G₁ sIn ω) (G₂ sIn ω)) +
            (NX t ω - NX sIn ω) + timeIntegral (fun s => DX s ω) sIn t := by
  intro S G τ DX
  have hτ : IsStoppingTime ℱ τ := hσ.min_const sFin
  have hτT : ∀ ω, τ ω ≤ sFin := fun ω => min_le_right _ _
  have hset : ∀ s : ℝ≥0, {ω | sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω} =
      {ω | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω} := by
    intro s
    ext ω
    simp only [Set.mem_ofPred_eq, τ, le_min_iff, WithTop.coe_le_coe]
    tauto
  have hlive : ∀ (s : ℝ≥0) ω, sIn ≤ s → (s : WithTop ℝ≥0) ≤ τ ω → sIn ≤ s ∧ s ≤ sFin ∧ (s : WithTop ℝ≥0) ≤ σ ω :=
    fun s ω h1 h2 => (Set.ext_iff.1 (hset s) ω).2 ⟨h1, h2⟩
  -- Lemma 6.1 at `z`, with no input drift
  have hHs : ∀ᵐ ω ∂P, (H sIn ω).IsHermitian := by
    filter_upwards [hherm] with ω h using h sIn le_rfl hIn
  have hin0 : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ sFin → H t ω = H sIn ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι +
        Matrix.of (timeIntegral (fun s => Matrix.of.symm
          ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) s ω)) sIn t) := by
    filter_upwards [hinput] with ω h t h1 h2
    have e : timeIntegral (fun _ : ℝ≥0 => (0 : Λ × Fin M → Λ × Fin M → ℂ)) sIn t = 0 :=
      intervalIntegral.integral_zero
    have e' := congrArg Matrix.of e
    rw [h t h1 h2]
    exact (add_zero _).symm.trans (congrArg _ e'.symm)
  have hbr : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      (if 0 < z.im then IsUpperSolution (H t ω) S t z (g t ω) else IsPositiveBranch (H t ω) S t z.re (g t ω)) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (G t ω) (G t ω) * cplx S)) := by
    filter_upwards [hbranch] with ω h t ht
    simp only [hz0, ↓reduceIte]
    exact h t ht.1 ht.2.1 ht.2.2
  obtain ⟨H₀, g₀, hH₀, hg₀, hagree, NG, Ng, hNG, -, hdec⟩ := hIto cstar hc0 hc1 a b ha hab hb n Λ hΛ c hcl hcd M hM z
    hz hz0.le hz1 Ω mΩ P ℱ W hW sIn sFin σ hIn hFin hσ H (fun _ _ => 0) g hmeas hHs (isStronglyProgressive_const _ _)
    (fun _ _ => Matrix.isHermitian_zero) (ae_of_all _ fun _ _ => intervalIntegrable_const) hin0 hbr
  set Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice with hWcd
  have hgood : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω →
      H₀ t ω = H t ω ∧ H₀ t ω = H t ω ∧ g₀ t ω = g t ω ∧ (H t ω).IsHermitian ∧
      ((fun (_ : ℝ≥0) (_ : Ω) => (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) t ω).IsHermitian ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (G t ω) (G t ω) * cplx S)) := by
    filter_upwards [hagree, hherm, hbranch] with ω h1 h2 h3 t ht
    exact ⟨(h1 t ht).1, (h1 t ht).1, (h1 t ht).2, h2 t ht.1 ht.2.1, Matrix.isHermitian_zero,
      (h3 t ht.1 ht.2.1 ht.2.2).2⟩
  have hdec' := hdec
  obtain ⟨hp₁, -, N₁, hN₁, hleg₁⟩ := exists_leg (P := P) Wc S sIn sFin σ hσ H (fun _ _ => 0) H₀ H₀ g g₀ false z
    hH₀ hg₀ NG hNG hgood (by
      filter_upwards [hdec'] with ω h t ht
      exact ⟨(h t ht).1, (h t ht).2.2.1⟩)
  obtain ⟨hp₂, -, N₂, hN₂, hleg₂⟩ := exists_leg (P := P) Wc S sIn sFin σ hσ H (fun _ _ => 0) H₀ H₀ g g₀ true z
    hH₀ hg₀ NG hNG hgood (by
      filter_upwards [hdec'] with ω h t ht
      exact ⟨(h t ht).1, (h t ht).2.2.1⟩)
  have hWc : IsBrownianFamily P ℱ Wc := QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective
  simp only [hset] at hN₁ hN₂
  beta_reduce at hleg₁ hleg₂
  -- the pair of factors
  set σ₁ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun ι s ω =>
    {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
      (fun ω' => Matrix.of.symm (resolventNoise S s (sideRes (H₀ s ω') S s false z (g₀ s ω')) ι)) ω with hσ₁
  set σ₂ : CubeDirection Λ M → ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun ι s ω =>
    {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
      (fun ω' => Matrix.of.symm (resolventNoise S s (sideRes (H₀ s ω') S s true z (g₀ s ω')) ι)) ω with hσ₂
  have hNpair : IsItoIntegral P ℱ Wc (fun ι s ω => (σ₁ ι s ω, σ₂ ι s ω)) (fun t ω => (N₁ t ω, N₂ t ω)) := by
    have h1 := QD.Lib.Ito.isItoIntegral_linearMap hN₁ (LinearMap.inl ℝ (Λ × Fin M → Λ × Fin M → ℂ)
      (Λ × Fin M → Λ × Fin M → ℂ))
    have h2 := QD.Lib.Ito.isItoIntegral_linearMap hN₂ (LinearMap.inr ℝ (Λ × Fin M → Λ × Fin M → ℂ)
      (Λ × Fin M → Λ × Fin M → ℂ))
    have h := (hExists Ω mΩ P ℱ _ Wc hWc
      ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ))).2.2.2.1 _ _ _ _ 1 1 h1 h2
    simp only [one_smul, LinearMap.inl_apply, LinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] at h
    exact h
  set D₁ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun s ω => Matrix.of.symm
    (resolventDrift S s (sideRes (H s ω) S s false z (g s ω)) +
      inputDrift S s (sideRes (H s ω) S s false z (g s ω)) 0) with hD₁
  set D₂ : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) := fun s ω => Matrix.of.symm
    (resolventDrift S s (sideRes (H s ω) S s true z (g s ω)) +
      inputDrift S s (sideRes (H s ω) S s true z (g s ω)) 0) with hD₂
  set DP : ℝ≥0 → Ω → (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) := fun s ω =>
    {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator (fun ω' => (D₁ s ω', D₂ s ω')) ω with hDP
  have hDPint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun r : ℝ => DP r.toNNReal ω) volume sIn t := by
    filter_upwards [hleg₁, hleg₂] with ω h1 h2 t
    refine intervalIntegrable_cut sIn sFin τ hτT (fun s ω' => (D₁ s ω', D₂ s ω')) ω (fun t ht1 ht2 => ?_) t
    have i1 : IntervalIntegrable (fun r : ℝ => D₁ r.toNNReal ω) volume sIn t := (h1 t (hlive t ω ht1 ht2)).2.1
    have i2 : IntervalIntegrable (fun r : ℝ => D₂ r.toNNReal ω) volume sIn t := (h2 t (hlive t ω ht1 ht2)).2.1
    exact ⟨i1.1.prodMk i2.1, i1.2.prodMk i2.2⟩
  have hdecP : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      (Matrix.of.symm (sideRes (H₀ t ω) S t false z (g₀ t ω)),
          Matrix.of.symm (sideRes (H₀ t ω) S t true z (g₀ t ω))) =
        (Matrix.of.symm (sideRes (H₀ sIn ω) S sIn false z (g₀ sIn ω)),
          Matrix.of.symm (sideRes (H₀ sIn ω) S sIn true z (g₀ sIn ω))) +
        ((N₁ t ω, N₂ t ω) - (N₁ sIn ω, N₂ sIn ω)) + timeIntegral (fun s => DP s ω) sIn t ∧
      (Matrix.of.symm (sideRes (H₀ t ω) S t false z (g₀ t ω)),
          Matrix.of.symm (sideRes (H₀ t ω) S t true z (g₀ t ω))) ∈ Set.univ := by
    filter_upwards [hleg₁, hleg₂] with ω h1 h2 t ht1 ht2
    have ht := hlive t ω ht1 ht2
    have h0 := hlive sIn ω le_rfl ((WithTop.coe_le_coe.2 ht1).trans ht2)
    obtain ⟨a1, a2, a3, -⟩ := h1 t ht
    obtain ⟨b1, b2, b3, -⟩ := h2 t ht
    have hI : timeIntegral (fun s => DP s ω) sIn t =
        (timeIntegral (fun s => D₁ s ω) sIn t, timeIntegral (fun s => D₂ s ω) sIn t) := by
      rw [← timeIntegral_prod (fun s => D₁ s ω) (fun s => D₂ s ω) sIn t a2 b2]
      refine intervalIntegral.integral_congr fun r hr => ?_
      exact Set.indicator_of_mem (s := {ω' | sIn ≤ r.toNNReal ∧ (r.toNNReal : WithTop ℝ≥0) ≤ τ ω'})
        (live_of_mem_uIcc ht1 ht2 hr).1 _
    refine ⟨?_, Set.mem_univ _⟩
    rw [hI, a1, b1, (h1 sIn h0).1, (h2 sIn h0).1]
    exact Prod.ext a3 b3
  obtain ⟨hφ, hφ1, hφ2⟩ := fderiv_bilin_diag (pairCLM (Λ := Λ) (M := M))
  obtain ⟨Nφ, hNφ, hform⟩ := hFormula Ω mΩ P ℱ _ Wc hWc
    ((Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)) (Λ → Λ → ℂ) Set.univ
    (fun p => pairCLM p.1 p.2) isOpen_univ hφ.contDiffOn sIn τ hτ
    (fun t ω => (Matrix.of.symm (sideRes (H₀ t ω) S t false z (g₀ t ω)),
      Matrix.of.symm (sideRes (H₀ t ω) S t true z (g₀ t ω))))
    (fun ι s ω => (σ₁ ι s ω, σ₂ ι s ω)) (fun t ω => (N₁ t ω, N₂ t ω)) DP
    (fun i => (hp₁ i).prodMk (hp₂ i)) hNpair hDPint hdecP
  refine ⟨fun t ω => sideRes (H₀ t ω) S t false z (g₀ t ω), fun t ω => sideRes (H₀ t ω) S t true z (g₀ t ω), Nφ,
    fun i => ?_, ?_, ?_⟩
  · have h := pairCLM.continuous₂.comp_stronglyMeasurable ((hp₁ i).prodMk (hp₂ i))
    simp only [pairCLM_apply] at h
    exact h
  · convert hNφ using 1
    funext ι s ω
    by_cases hs : ω ∈ {ω' | sIn ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem hs, hφ1]
      simp only [hσ₁, hσ₂, Set.indicator_of_mem hs, pairCLM_apply, pairNoise]
      rw [add_comm]
      rfl
    · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem hs]
  filter_upwards [hleg₁, hleg₂, hherm, hform] with ω h1 h2 hH hf
  have hB : ∀ r : ℝ≥0, sIn ≤ r → r ≤ sFin → sideRes (H r ω) S r true z (g r ω) = (G r ω)ᴴ := by
    intro r hr1 hr2
    rw [sideRes_eq (hH r hr1 hr2)]
    rfl
  -- the drift of Itô's formula at a live time
  have hpt : ∀ r : ℝ≥0, sIn ≤ r → (r : WithTop ℝ≥0) ≤ τ ω →
      fderiv ℝ (fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) => pairCLM p.1 p.2)
          (Matrix.of.symm (sideRes (H₀ r ω) S r false z (g₀ r ω)),
            Matrix.of.symm (sideRes (H₀ r ω) S r true z (g₀ r ω))) (DP r ω) +
        (1 / 2 : ℝ) • ∑ ι, fderiv ℝ (fderiv ℝ
          (fun p : (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ) => pairCLM p.1 p.2))
          (Matrix.of.symm (sideRes (H₀ r ω) S r false z (g₀ r ω)),
            Matrix.of.symm (sideRes (H₀ r ω) S r true z (g₀ r ω))) (σ₁ ι r ω, σ₂ ι r ω) (σ₁ ι r ω, σ₂ ι r ω) =
        DX r ω := by
    intro r hr1 hr2
    have hl := hlive r ω hr1 hr2
    have hm : ω ∈ {ω' | sIn ≤ r ∧ (r : WithTop ℝ≥0) ≤ τ ω'} := ⟨hr1, hr2⟩
    have e1 : sideRes (H₀ r ω) S r false z (g₀ r ω) = G r ω := (h1 r hl).1
    have e2 : sideRes (H₀ r ω) S r true z (g₀ r ω) = (G r ω)ᴴ := (h2 r hl).1.trans (hB r hl.1 hl.2.1)
    simp only [hDP, hσ₁, hσ₂, DX, Set.indicator_of_mem hm, hφ1, hφ2, e1, e2, hD₁, hD₂, hB r hl.1 hl.2.1]
    exact drift_pairCLM S r (G r ω) (G r ω)ᴴ
  refine ⟨fun t => intervalIntegrable_cut sIn sFin τ hτT
    (fun s ω' => Matrix.of.symm (M3.pairDriftOn S s (G s ω') (G s ω')ᴴ Finset.univ)) ω (fun t ht1 ht2 => ?_) t,
    fun t ht1 ht2 => ?_⟩
  · have ht := hlive t ω ht1 ht2
    obtain ⟨-, a2, -, a4, a5⟩ := h1 t ht
    obtain ⟨-, b2, -, b4, b5⟩ := h2 t ht
    have c1 : ContinuousOn (fun r : ℝ => Matrix.of.symm (G r.toNNReal ω)) (Set.uIcc (sIn : ℝ) t) := a4
    have c2 : ContinuousOn (fun r : ℝ => Matrix.of.symm
        (sideRes (H r.toNNReal ω) S r.toNNReal true z (g r.toNNReal ω))) (Set.uIcc (sIn : ℝ) t) := b4
    have n1 : ∀ ι, ContinuousOn (fun r : ℝ => Matrix.of.symm (resolventNoise S r.toNNReal (G r.toNNReal ω) ι))
        (Set.uIcc (sIn : ℝ) t) := a5
    have n2 : ∀ ι, ContinuousOn (fun r : ℝ => Matrix.of.symm (resolventNoise S r.toNNReal
        (sideRes (H r.toNNReal ω) S r.toNNReal true z (g r.toNNReal ω)) ι)) (Set.uIcc (sIn : ℝ) t) := b5
    have hpair : ∀ {f g : ℝ → (Λ × Fin M → Λ × Fin M → ℂ)} {A : Set ℝ}, ContinuousOn f A → ContinuousOn g A →
        ContinuousOn (fun r => pairCLM (f r) (g r)) A := fun hf hg =>
      (pairCLM.continuous.comp_continuousOn hf).clm_apply hg
    have i1 : IntervalIntegrable (fun r : ℝ => D₁ r.toNNReal ω) volume sIn t := a2
    have i2 : IntervalIntegrable (fun r : ℝ => D₂ r.toNNReal ω) volume sIn t := b2
    have i3 := ((continuousOn_finsetSum Finset.univ fun ι _ => (hpair (n1 ι) (n2 ι)).const_smul (2 : ℝ)).const_smul
      (1 / 2 : ℝ)).intervalIntegrable (μ := volume)
    refine (((intervalIntegrable_bilin (pairCLM (Λ := Λ) (M := M)).flip i2 c1).add
      (intervalIntegrable_bilin (pairCLM (Λ := Λ) (M := M)) i1 c2)).add i3).congr fun r hr => ?_
    obtain ⟨⟨hr1, hr2⟩, -⟩ := live_of_mem_uIcc ht1 ht2 (Set.uIoc_subset_uIcc hr)
    have hl := hlive _ ω hr1 hr2
    have hA : sideRes (H r.toNNReal ω) S r.toNNReal false z (g r.toNNReal ω) = G r.toNNReal ω := rfl
    simp only [ContinuousLinearMap.flip_apply, hD₁, hD₂, Pi.smul_apply, hB _ hl.1 hl.2.1, hA]
    exact drift_pairCLM S _ (G _ ω) (G _ ω)ᴴ
  · have ht := hlive t ω ht1 ht2
    have h0τ : ((sIn : ℝ≥0) : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.2 ht1).trans ht2
    refine ⟨(h1 t ht).1, (h2 t ht).1.trans (hB t ht.1 ht.2.1), ?_⟩
    have hN0 : Nφ sIn ω = 0 := by
      have h := hf sIn le_rfl h0τ
      simp only [timeIntegral, intervalIntegral.integral_same, add_zero] at h
      exact left_eq_add.1 h
    have h := hf t ht1 ht2
    rw [pairCLM_apply, pairCLM_apply] at h
    simp only [Equiv.apply_symm_apply] at h
    rw [hN0, sub_zero]
    refine h.trans ?_
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    obtain ⟨⟨hr1, hr2⟩, -⟩ := live_of_mem_uIcc ht1 ht2 hr
    exact hpt _ hr1 hr2

end QD.M8Tail
