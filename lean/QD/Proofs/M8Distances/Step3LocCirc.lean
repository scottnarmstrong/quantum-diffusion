module

public import QD.Proofs.M8Distances.Step3LocSum
public import QD.Proofs.M8Distances.Step3Circ
public import QD.Proofs.M8Distances.Step3Zero
public import QD.Lib.FContState.BStep1Grp

/-!
# Lemma 13.8, Step 3 (Step 3 ): the localized tail of `C°` on one interval, given the far coefficients

"On intervals starting with `h̃_in ≤ 2h_in`, group the sites and bonds as in Step 2. Lemma `M3RelincrementClaim` gives zero sums
for the increments of each group, and Proposition 7.1 bounds each of them. … Thus (6.28) and the block bound for the
diagonal give `ℓ_in^{-0.015}` in the distance."

`circLoc_tail` (`Step3.lean`): in the setting of `circ_tail`, for a grouping `assign : Root Λ → Fin N` of the roots
with enlargements `U k` (boxes of sides `≤ n₁ ≥ h₀`, overlap `≤ m`, `o k ∈ U k`) and the far coefficients of `C°` bounded on
`(s_in, σ ∧ s']` (noise entries `≤ δ` off `U (assign r) × U (assign r)` in the directions of `r`, group drift entries `≤ δ_D`
off `U k × U k`; these come from Lemma 7.10): outside probability
`N(C n³e^{-c'w} + 2|Λ × Λ × Bool|e^{-w})` given `A ∈ ℱ_{s_in}`, for all `t ∈ [s_in, σ ∧ s']`,
`‖C°_t - C°_{s_in}‖_{ℰ_{1-s',η}} ≤ C₂ m (n₁/h₀)²(ε₀ + ε₂) + C₂(1 + (1 - s')n²)ε₂` with `ε₀ = C R^{2000}(√(wυ) + υ)` and
`ε₂ = N|Λ|²(2√(2w)(#dirs + 1)^{1/2}δ + δ_D)`. The group increments are those of `StateHyp.exists_inc_groups` (Itô's formula for
`Φ = M7.centredCircMap`, as in `circ_tail`); zero sums by `zeroSums_of_live`, norms by `increments_of_live` (`up₂ = false`), and
the union bound by `loc_tail_of_groups`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M8Distances

open QD.Lib.PairIncrement QD.Lib.FContState

/-- **The localized tail of `C°` on one interval** (proof of Lemma 13.8). See the module docstring.
-/
theorem circLoc_tail (hEnt : QD.M2Entries.Stmt) (hcont : QD.M2Continuation.Stmt) (hito : QD.M2Ito.Stmt)
    (hInc : QD.Increments.Stmt) (hFl : QD.M1FloorClaim.Stmt) (hRel : QD.M3RelincrementClaim.Stmt)
    (hIF : QD.ItoFormula.Stmt) (hIE : QD.ItoIntegralExists.Stmt) (hVille : QD.SupermartingaleMaximal.Stmt)
    {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' C₂ L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < C₂ ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → 1 ≤ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ 𝒢 : Finpartition Λ,
    ∀ (sIn s' : ℝ≥0) (h₀ : ℝ), sIn ≤ s' → (s' : ℝ) < 1 →
      (∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) → 0 < h₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ σ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, sIn ≤ σ ω) →
    ∀ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ),
    (∀ t, sIn ≤ t → Measurable[ℱ t] (H' t)) → (∀ t ω, (H' t ω).IsHermitian) →
    (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) →
    (∀ ω, Continuous fun t => H' t ω) →
    StronglyAdapted ℱ g → (∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (min (σ ω) s'))) →
    (∀ t ω, sIn ≤ t → t ≤ min (σ ω) s' →
      IsUpperSolution (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω))
        (shiftedResolvent (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)) * cplx (walkMatrix c Λ)))) →
    (∀ t ω, sIn ≤ t → t ≤ min (σ ω) s' →
      LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L (M3.lengthR L ν₀) ε₂ E η t (H' t ω) (g t ω)) →
    ∀ (N : ℕ) (assign : Root Λ → Fin N) (U : Fin N → Finset (Fin 3 → ℤ)) (o : Fin N → Λ) (n₁ : ℝ) (m : ℕ),
      (∀ k, (o k).1 ∈ U k) → (∀ k, IsBoxWithSidesAtMost n₁ (U k)) → HasOverlapAtMost m U → h₀ ≤ n₁ →
    ∀ δ δD w : ℝ, 0 < δ → 0 ≤ δD → 1 ≤ w →
    let S := walkMatrix c Λ
    let ζ : ℂ := ⟨E, η⟩
    let mz : ℂ := scStieltjes ζ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t ζ (g t ω)
    (∀ ω ι t, sIn < t → t ≤ min (σ ω) s' → ∀ x y : Λ, ¬(x.1 ∈ U (assign ι.root) ∧ y.1 ∈ U (assign ι.root)) →
      ‖M7.centredCircNoise S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t s' (G t ω) (G t ω)ᴴ ι
        x y‖ ≤ δ) →
    (∀ k ω t, sIn < t → t ≤ min (σ ω) s' → ∀ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) →
      ‖(∑ r ∈ Finset.univ.filter (assign · = k), M7.centredCircRootDrift S (cellAverage 𝒢) (specGap ζ (conj ζ))
        (vStarPair mz (conj mz)) t s' (G t ω) (G t ω)ᴴ r) x y‖ ≤ δD) →
    ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
    let Cc : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => Matrix.of (M7.centredCircMap S (cellAverage 𝒢) (1 - s')
      (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) (M7.contPoint S t s' (G t ω) (G t ω)ᴴ))
    let ε₀ : ℝ := M3.incrementBound C (M3.lengthR L ν₀) w (L ^ (-(4 / 100 : ℝ)))
    let εf : ℝ := N * ((Fintype.card Λ : ℝ) ^ 2 *
      (2 * (√(2 * w) * (√(Fintype.card (CubeDirection Λ M) + 1) * δ)) + δD))
    P (A ∩ {ω | ∃ t, sIn ≤ t ∧ t ≤ min (σ ω) s' ∧
        ENNReal.ofReal (C₂ * m * (n₁ / h₀) ^ 2 * (ε₀ + εf) + C₂ * (1 + (1 - s') * n ^ 2) * εf) <
          relNorm (energyForm S (1 - s') η) (Cc t ω - Cc sIn ω)}) ≤
      (N : ℝ≥0∞) * (ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) +
        2 * Fintype.card (Λ × Λ × Bool) * ENNReal.ofReal (Real.exp (-w))) * P A := by
  obtain ⟨C, c', L₁, ε₁, hC, hc', hL₁, hε₁, hmain⟩ := increments_of_live hInc hc0 hc1 ha hab hb
  obtain ⟨L₂, ε₃, _, hε₃, hzs⟩ := zeroSums_of_live hRel hc0 hc1 ha hab hb
  obtain ⟨C₂, hC₂, hloc⟩ := loc_tail_of_groups hIF hVille hEnt hFl hc0 hc1
  refine ⟨C, c', C₂, max L₁ L₂, min ε₁ ε₃, hC, hc', hC₂, le_max_of_le_left hL₁, lt_min hε₁ hε₃, ?_⟩
  intro ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ hn c hc hdeg M hM E η hE hη hη1 𝒢 sIn s' h₀ hss hs1 hh hh₀ Ω mΩ P ℱ W hW
    σ hσ hsσ H' g hmeas hherm hform hHc hgad hgc hbr hlive N assign U o n₁ m hU hbox hm hr δ δD w hδ hδD hw S ζ mz G
    hN hD A hA Cc ε₀ εf
  have hL1 : L₁ ≤ L := (le_max_left _ _).trans hL
  have hL2 : L₂ ≤ L := (le_max_right _ _).trans hL
  have hLpos : 0 < L := by linarith
  obtain ⟨h2, h3, -⟩ := hmain ν₀ hν₀ hν₀' L hL1 ε₂ hε₂ (hε₂'.trans (min_le_left _ _)) n Λ hΛ c hc hdeg M hM E η hE hη
    hη1 false 𝒢 sIn s' h₀ hss hs1.le hh Ω mΩ P ℱ W hW σ hσ hsσ H' g (hmeas sIn le_rfl) (fun ω => hherm sIn ω) hform
    hgad hgc hlive w hw
  have hz := hzs ν₀ hν₀ hν₀' L hL2 ε₂ hε₂ (hε₂'.trans (min_le_right _ _)) n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 sIn
    s' h₀ hss hs1.le hh Ω mΩ P ℱ W hW σ hσ hsσ H' g (hmeas sIn le_rfl) (fun ω => hherm sIn ω) hform hgad hgc hlive
  have hside : ∀ t ω, sideRes (H' t ω) (walkMatrix c Λ) t true ζ (g t ω) = (G t ω)ᴴ := fun t ω => by
    rw [sideRes_ite (hherm t ω)]
    rfl
  have hSH : StateHyp ℱ c W ζ ζ true sIn s' (fun ω => min (σ ω) s') H' g g :=
    { stopT := QD.Lib.BlockRun.isStoppingTime_min_const hσ s'
      le_stop := fun ω => le_min (hsσ ω) hss
      stop_le := fun ω => min_le_right _ _
      in_le := hss
      le_one := hs1.le
      meas := hmeas
      herm := hherm
      formula := hform
      cont := hHc
      adapt₁ := hgad
      adapt₂ := hgad
      cont₁ := hgc
      cont₂ := hgc
      branch := fun ω t h1 h2' zg hzg => by
        have e : zg = (ζ, g) := by simpa using hzg
        subst e
        exact ⟨by rw [ite_eq_left (show 0 < ζ.im from hη)]; exact (hbr t ω h1 h2').1, (hbr t ω h1 h2').2⟩
      unit := fun ω t h1 h2' => by
        rw [hside]
        exact h2 t ω h1 h2' }
  set Φ := M7.centredCircMap S (cellAverage 𝒢) (1 - s') (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) with hΦ
  obtain ⟨I, hI, hIeq⟩ := hSH.exists_inc_groups hIF hito hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hE hE hη.le hη1 rfl
    hW Φ isOpen_univ (QD.Lib.TransformLine.contDiff_centredCircMap _ _ _ _ _ (m := 2)).contDiffOn
    (fun _ _ _ _ => mem_univ _) assign
  simp only [hside] at hI hIeq
  have hI' : ∀ k, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) (Finset.univ.filter (assign · = k)) sIn
      (fun ω => min (σ ω) s')
      (fun ι t ω => M7.centredCircNoise S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t s'
        (G t ω) (G t ω)ᴴ ι)
      (fun t ω => ∑ r ∈ Finset.univ.filter (assign · = k), M7.centredCircRootDrift S (cellAverage 𝒢)
        (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t s' (G t ω) (G t ω)ᴴ r) (I k) := fun k => hI k
  have hzero : ∀ k, ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ min (σ ω) s' → HasZeroSums (I k t ω - I k sIn ω) := fun k => by
    filter_upwards [hz _ (I k) (hI' k)] with ω hω t h1 _
    exact ⟨by rw [Matrix.sub_mulVec, (hω t h1).1, (hω sIn le_rfl).1, sub_zero],
      by rw [Matrix.vecMul_sub, (hω t h1).2, (hω sIn le_rfl).2, sub_zero]⟩
  have hsum : ∀ᵐ ω ∂P, ∀ t, sIn ≤ t → t ≤ min (σ ω) s' → ∑ k, (I k t ω - I k sIn ω) = Cc t ω - Cc sIn ω := by
    filter_upwards [hIeq] with ω hω t h1 h2
    have e0 := hω sIn le_rfl (h1.trans h2)
    rw [sub_self] at e0
    rw [Finset.sum_sub_distrib, hω t h1 h2, e0, sub_zero]
  have htail : ∀ k, P (A ∩ {ω | ∃ t, sIn ≤ t ∧ t ≤ min (σ ω) s' ∧ ε₀ < matOpNorm (I k t ω - I k sIn ω)}) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A := fun k => by
    refine le_trans (measure_mono ?_) ((h3 _).2 rfl (I k) (hI' k) A hA)
    rintro ω ⟨hωA, t, h1, h2, hbig⟩
    exact ⟨hωA, sIn, t, le_rfl, h1, h2, hbig⟩
  have hε₀ : 0 ≤ ε₀ := mul_nonneg (mul_nonneg hC.le (pow_nonneg (Real.rpow_nonneg hLpos.le _) _))
    (add_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hLpos.le _))
  have hN' : ∀ k ω ι t, ι.root ∈ Finset.univ.filter (assign · = k) → sIn < t → t ≤ min (σ ω) s' →
      ∀ x y : Λ, ¬(x.1 ∈ U k ∧ y.1 ∈ U k) →
        ‖M7.centredCircNoise S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t s' (G t ω)
          (G t ω)ᴴ ι x y‖ ≤ δ := fun k ω ι t hk h1 h2 x y hxy =>
    hN ω ι t h1 h2 x y (by rw [(Finset.mem_filter.1 hk).2]; exact hxy)
  have hσ1 : ∀ ω, ((min (σ ω) s' : ℝ≥0) : ℝ) ≤ sIn + 1 := fun ω => by
    have h1 : ((min (σ ω) s' : ℝ≥0) : ℝ) ≤ s' := NNReal.coe_le_coe.2 (min_le_right _ _)
    linarith [NNReal.coe_nonneg sIn]
  have key := hloc n Λ hΛ hn c hc hdeg (1 - s') η h₀ (by linarith) (by linarith [NNReal.coe_nonneg s']) hη.le hh₀
    (hh s' hss le_rfl).1 M Ω mΩ P ℱ _ (QD.Lib.ItoTools.brownian_subfamily hW QD.Lib.toLattice_injective) sIn
    (fun ω => min (σ ω) s') hSH.stopT hσ1 (Fin N) (fun k => Finset.univ.filter (assign · = k)) _ _ I hI'
    (fun t ω => Cc t ω - Cc sIn ω) hsum hzero U o n₁ m hU hbox hm hr δ δD w ε₀ hδ hδD (by linarith) hε₀ hN' hD _ A hA
    htail
  simpa only [Fintype.card_fin] using key

end QD.M8Distances
