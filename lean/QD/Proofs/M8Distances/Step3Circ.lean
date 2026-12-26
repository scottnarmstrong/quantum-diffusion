module

public import QD.Proofs.M8Distances.Step3Cont
public import QD.Lib.TransformLine

/-!
# Lemma 13.8, Step 3 (Step 3 ): the increments of `C°` along one interval

The `C°` analogue of `cont_tail` (`Step3.lean`). For the conjugate pair `(z_j, z̄_j)` (`l = true` of
`QD.Lib.FContState.StateHyp`, second resolvent `G^*`), `C°_{1-s'} = QD.M7.centredCircMap S 𝒬 (1 - s') Δ v_*` of the state
`(v, 𝒴) = QD.M7.contPoint` (`Δ = specGap z z̄`, `v_* = vStarPair m m̄`) is smooth everywhere
(`QD.Lib.TransformLine.contDiff_centredCircMap`), so `StateHyp.exists_inc` (Itô's formula, `U = univ`) makes its change a group
increment over all roots whose coefficients are, by definition, `QD.M7.centredCircNoise`, `QD.M7.centredCircRootDrift`: the
`up₂ = false` class of `increments_of_live`. `circ_tail`: outside probability `C n³ e^{-c'w}` given `ℱ_{s_in}`,
`‖C°(t₂) - C°(t₁)‖ ≤ C R^{2000}(√(wυ) + υ)` for all `s_in ≤ t₁ ≤ t₂ ≤ σ ∧ s'` (proof of Lemma 13.8).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal

namespace QD.M8Distances

open QD.Lib.PairIncrement QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The tail of `C°` on one interval** (proof of Lemma 13.8). See the module docstring. -/
theorem circ_tail (hInc : QD.Increments.Stmt) (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt)
    (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ 𝒢 : Finpartition Λ,
    ∀ (sIn s' : ℝ≥0) (h₀ : ℝ), sIn ≤ s' → (s' : ℝ) ≤ 1 →
      (∀ t : ℝ≥0, sIn ≤ t → t ≤ s' → h₀ ≤ heightLength (1 - t) η ∧ heightLength (1 - t) η ≤ 2 * h₀) →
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
    ∀ w : ℝ, 1 ≤ w → ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
    let S := walkMatrix c Λ
    let ζ : ℂ := ⟨E, η⟩
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t ζ (g t ω)
    let Cc : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => Matrix.of (M7.centredCircMap S (cellAverage 𝒢) (1 - s')
      (specGap ζ (conj ζ)) (vStarPair (scStieltjes ζ) (conj (scStieltjes ζ))) (M7.contPoint S t s' (G t ω) (G t ω)ᴴ))
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s' ∧
        M3.incrementBound C (M3.lengthR L ν₀) w (L ^ (-(4 / 100 : ℝ))) < matOpNorm (Cc t₂ ω - Cc t₁ ω)}) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hmain⟩ := increments_of_live hInc hc0 hc1 ha hab hb
  refine ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, ?_⟩
  intro ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 sIn s' h₀ hss hs1 hh Ω mΩ P ℱ W hW σ
    hσ hsσ H' g hmeas hherm hform hHc hgad hgc hbr hlive w hw A hA S ζ G Cc
  obtain ⟨h2, h3, -⟩ := hmain ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 false 𝒢 sIn s' h₀ hss
    hs1 hh Ω mΩ P ℱ W hW σ hσ hsσ H' g (hmeas sIn le_rfl) (fun ω => hherm sIn ω) hform hgad hgc hlive w hw
  have hside : ∀ t ω, sideRes (H' t ω) (walkMatrix c Λ) t true ζ (g t ω) = (G t ω)ᴴ := fun t ω => by
    rw [sideRes_ite (hherm t ω)]
    rfl
  have hSH : StateHyp ℱ c W ζ ζ true sIn s' (fun ω => min (σ ω) s') H' g g :=
    { stopT := QD.Lib.BlockRun.isStoppingTime_min_const hσ s'
      le_stop := fun ω => le_min (hsσ ω) hss
      stop_le := fun ω => min_le_right _ _
      in_le := hss
      le_one := hs1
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
  set Φ := M7.centredCircMap S (cellAverage 𝒢) (1 - s') (specGap ζ (conj ζ))
    (vStarPair (scStieltjes ζ) (conj (scStieltjes ζ))) with hΦ
  obtain ⟨I, hI, hIeq⟩ := hSH.exists_inc hIF hito hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hE hE hη.le hη1 rfl hW
    Φ isOpen_univ (QD.Lib.TransformLine.contDiff_centredCircMap _ _ _ _ _ (m := 2)).contDiffOn (fun _ _ _ _ => mem_univ _)
  simp only [hside] at hI hIeq
  refine le_trans (measure_mono_ae ?_) ((h3 Finset.univ).2 rfl I hI A hA)
  filter_upwards [hIeq] with ω hω
  rintro ⟨hωA, t₁, t₂, h1, h12, h2', hbig⟩
  refine ⟨hωA, t₁, t₂, h1, h12, h2', ?_⟩
  have e : I t₂ ω - I t₁ ω = Cc t₂ ω - Cc t₁ ω := by
    rw [hω t₂ (h1.trans h12) h2', hω t₁ h1 (h12.trans h2'), sub_sub_sub_cancel_right]
  rw [e]
  exact hbig

end QD.M8Distances
