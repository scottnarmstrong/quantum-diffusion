module

public import QD.Proofs.M8Distances.Step3Apply
public import QD.Lib.FContState.BStateInc
public import QD.Lib.FContState.LinMap
public import QD.Lib.BlockRunStop

/-!
# Lemma 13.8, Step 3 (Step 3 ): the continued pair along one interval and its increments

On one interval `[s_in, σ ∧ s']`, the state `(v, 𝒴)` of the pair
`(z_j, z_j)` (repeated, `l = false`) or `(z_j, z̄_j)` (conjugate, `l = true`) is an Itô process (Lemma 6.1, Lemma 6.2
with no input drift; `QD.Lib.FContState.StateHyp.exists_inc`, moved from Proposition 11.5). With `Φ = h₀⁻²𝒴`
(`QD.Lib.FContState.linMap`) its change is a group increment over all roots with the coefficients of Proposition 7.1
(`QD.M7.contNoise`, `QD.M7.contRootDrift`), and `increments_of_live` bounds it (`cont_tail`): outside probability
`C n³ e^{-c'w}` given `ℱ_{s_in}`, `‖h₀⁻²(𝒴_{t₂} - 𝒴_{t₁})‖ ≤ C R^{2000}(√(wυ) + υ)`, `υ = L^{-0.04}`, for all
`s_in ≤ t₁ ≤ t₂ ≤ σ ∧ s'`. The invertibility of the continuation needed by the state (`StateHyp.unit`) is the added conclusions
of Proposition 7.1.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal

namespace QD.M8Distances

open QD.Lib.PairIncrement QD.Lib.FContState

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The tail of the continued pair on one interval** (proof of Lemma 13.8). See the module docstring.
-/
theorem cont_tail (hInc : QD.Increments.Stmt) (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt)
    (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar)
    (hc1 : cstar ≤ 1 / 12) (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → ∀ E η : ℝ, E ∈ Set.Icc a b → 0 < η → η ≤ 1 → ∀ (l : Bool) (𝒢 : Finpartition Λ),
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
    let Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => continuation S (s' - t)
      (twoRes (shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω)) (sideRes (H' t ω) S t l ⟨E, η⟩ (g t ω)))
    P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sIn ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (σ ω) s' ∧
        M3.incrementBound C (M3.lengthR L ν₀) w (L ^ (-(4 / 100 : ℝ))) <
          matOpNorm ((((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (Y t₂ ω - Y t₁ ω))}) ≤
      ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hmain⟩ := increments_of_live hInc hc0 hc1 ha hab hb
  refine ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, ?_⟩
  intro ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 l 𝒢 sIn s' h₀ hss hs1 hh Ω mΩ P ℱ W hW σ
    hσ hsσ H' g hmeas hherm hform hHc hgad hgc hbr hlive w hw A hA S Y
  obtain ⟨h2, h3, -⟩ := hmain ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 (!l) 𝒢 sIn s' h₀ hss
    hs1 hh Ω mΩ P ℱ W hW σ hσ hsσ H' g (hmeas sIn le_rfl) (fun ω => hherm sIn ω) hform hgad hgc hlive w hw
  have hSH : StateHyp ℱ c W ⟨E, η⟩ ⟨E, η⟩ l sIn s' (fun ω => min (σ ω) s') H' g g :=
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
        have e : zg = (⟨E, η⟩, g) := by simpa using hzg
        subst e
        exact ⟨by rw [ite_eq_left (show 0 < (⟨E, η⟩ : ℂ).im from hη)]; exact (hbr t ω h1 h2').1, (hbr t ω h1 h2').2⟩
      unit := fun ω t h1 h2' => by
        rw [sideRes_ite (hherm t ω)]
        exact h2 t ω h1 h2' }
  obtain ⟨I, hI, hIeq⟩ := hSH.exists_inc hIF hito hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hE hE hη.le hη1 rfl hW
    (linMap Λ ((h₀ ^ 2)⁻¹)) isOpen_univ (linMap Λ ((h₀ ^ 2)⁻¹)).contDiff.contDiffOn (fun _ _ _ _ => mem_univ _)
  have hI' := groupIncrement_congr (N' := fun ι t ω => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • M7.contNoise S t s'
      (shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω))
      (if (!l) = true then shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω)
        else (shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω))ᴴ) ι)
    (D' := fun t ω => (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • ∑ r ∈ Finset.univ, M7.contRootDrift S t s'
      (shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω))
      (if (!l) = true then shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω)
        else (shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω))ᴴ) r)
    (fun ι t ω _ _ => by
      rw [linMap_noise, ← sideRes_ite (hherm t ω)]
      rfl)
    (fun t ω _ _ => by
      simp only [linMap_drift, ← sideRes_ite (hherm t ω), Finset.smul_sum]
      rfl) hI
  refine le_trans (measure_mono_ae ?_) ((h3 Finset.univ).1 I hI' A hA)
  filter_upwards [hIeq] with ω hω
  rintro ⟨hωA, t₁, t₂, h1, h12, h2', hbig⟩
  refine ⟨hωA, t₁, t₂, h1, h12, h2', ?_⟩
  have e : I t₂ ω - I t₁ ω = (((h₀ ^ 2)⁻¹ : ℝ) : ℂ) • (Y t₂ ω - Y t₁ ω) := by
    rw [hω t₂ (h1.trans h12) h2', hω t₁ h1 (h12.trans h2'), sub_sub_sub_cancel_right, linMap_apply, linMap_apply,
      ← smul_sub]
    rfl
  rw [e]
  exact hbig

end QD.M8Distances
