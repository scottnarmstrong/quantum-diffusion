module

public import QD.Statements.M3.M3RelincrementClaim
public import QD.Proofs.M8Distances.Step3Apply

/-!
# Lemma 13.8, Step 3 (Step 3 ): zero sums of the group increments of `C°`, from the live clauses

"On intervals starting with `h̃_in ≤ 2h_in`, group the sites and bonds as in Step 2"; Step 2: "the centered matrix
`C°_τ` for the conjugate pair has zero sums. Hence the same holds for each group derivative." For the increments over a group of
roots this is `M3RelincrementClaim` (`QD.M3RelincrementClaim.Stmt`), applied exactly as `QD.Increments.Stmt` is in
`increments_of_live`: `ζ₁ = ζ₂ = E + iη` (`η > 0`), `up₁ = true`, `up₂ = false` (the conjugate pair), `gf ζ = g`,
`υ = υ_* = L^{-0.04}`, the per-time hypotheses from `LiveAt` (`liveClause_of_param`).

`zeroSums_of_live`: every increment over a group `𝒮` of `C°_{τ'}` (coefficients `QD.M7.centredCircNoise`,
`QD.M7.centredCircRootDrift`) has, almost surely, both sums zero at every `t ≥ s_in`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal

namespace QD.M8Distances

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **Zero sums of the group increments of `C°`** (proof of Lemma 13.8; `M3RelincrementClaim`). See the module docstring.
-/
theorem zeroSums_of_live (hRel : QD.M3RelincrementClaim.Stmt) {cstar a b : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ L₀ ε₂₀ : ℝ, 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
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
    Measurable[ℱ sIn] (H' sIn) → (∀ ω, (H' sIn ω).IsHermitian) →
    (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M,
      ((W ι.toLattice t ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) →
    StronglyAdapted ℱ g → (∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (min (σ ω) s'))) →
    (∀ t ω, sIn ≤ t → t ≤ min (σ ω) s' →
      LiveAt (walkMatrix c Λ) (cellAverage 𝒢) n L (M3.lengthR L ν₀) ε₂ E η t (H' t ω) (g t ω)) →
    let S := walkMatrix c Λ
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t ⟨E, η⟩ (g t ω)
    let σ' : Ω → ℝ≥0 := fun ω => min (σ ω) s'
    let ζ : ℂ := ⟨E, η⟩
    let mz : ℂ := scStieltjes ζ
    ∀ 𝒮 : Finset (Root Λ), ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) 𝒮 sIn σ'
        (fun ι t ω => M7.centredCircNoise S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t s'
          (G t ω) (G t ω)ᴴ ι)
        (fun t ω => ∑ r ∈ 𝒮, M7.centredCircRootDrift S (cellAverage 𝒢) (specGap ζ (conj ζ)) (vStarPair mz (conj mz)) t
          s' (G t ω) (G t ω)ᴴ r) I →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, sIn ≤ t → HasZeroSums (I t ω) := by
  obtain ⟨L₀, ε₂₀, hL₀, hε₂₀, hmain⟩ := hRel cstar hc0 hc1 a b ha hab hb
  refine ⟨L₀, ε₂₀, hL₀, hε₂₀, ?_⟩
  intro ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E η hE hη hη1 𝒢 sIn s' h₀ hss hs1 hh Ω mΩ P ℱ W hW σ
    hσ hsσ H' g hH0 hherm hform hgad hgc hlive S G σ' ζ mz 𝒮 I hI
  have hLpos : 0 < L := by linarith
  have hυ1 : L ^ (-(4 / 100 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hυ0 : 0 < L ^ (-(4 / 100 : ℝ)) := Real.rpow_pos_of_pos hLpos _
  have key := hmain ν₀ hν₀ hν₀' L hL ε₂ hε₂ hε₂' n Λ hΛ c hc hdeg M hM E E η hE hE hη.le hη1 true false
    (fun h => absurd h (by decide)) 𝒢 sIn s' h₀ hss hs1 (fun h => absurd h hη.ne') hh Ω mΩ P ℱ W hW σ hσ
    hsσ H' (fun _ => g) (fun _ _ => L ^ (-(4 / 100 : ℝ))) (fun _ => L ^ (-(4 / 100 : ℝ))) hH0 hherm hform
    (fun _ _ => ⟨hgad, hgc⟩) measurable_const (fun _ => ⟨hυ0, hυ1⟩) (fun t ω hl => by
      have h := liveClause_of_param (M := M) (𝒬 := cellAverage 𝒢) (gf := fun _ => g t ω) (up₂ := false) hη hLpos rfl rfl
        (hlive t ω hl.1 hl.2)
      exact ⟨h.1.1, h.1.2, h.2.1, h.2.2.1, h.2.2.2, fun hr => absurd hr.1 hη.ne'⟩) 𝒮
  have hm : (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary (⟨E, η⟩ : ℂ).re) = scStieltjes ⟨E, η⟩ := ite_eq_left hη
  simp only [mz, ζ] at hI
  rw [← hm] at hI
  exact key.1 (by decide) I hI

end QD.M8Distances
