module

public import QD.Statements.M4.Column
public import QD.Lib.BranchRegularity.OkRight
public import QD.Proofs.Persist.FourthOk

/-!
# Persistence: Lemma 8.19 at a time at which the bounds hold

Proposition 8.11 (Step 1). As `QD.Persist.fourth_ok`: at a time `t ∈ [s_in, s_fin]` at which `ok`
of the statement holds, the hypotheses of Lemma 8.19 hold for every tested family `F` and multi-index `k` (with `q_pol = 10⁹`
for the continuation), so its drift and bracket bounds hold, multiplied out by the normalization
`Ξ = γ_{F,|k|}² h² U(ψ) > 0`. The families are `none` (the base family, or the family with jumps) and `some F'`, `F' ∈ further`.
-/

public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- The order of a family. -/
@[expose] def famOrd (qstar : ℕ) : Option (ℕ × ℝ) → ℕ
  | none => qstar
  | some F => F.1

/-- The constant of a family. -/
@[expose] def famConst (Cd : ℝ) : Option (ℕ × ℝ) → ℝ
  | none => Cd
  | some F => F.2

/-- The denominators `γ` of a family at a time. -/
@[expose] noncomputable def famGamma (cont : Bool) (L J Cd η : ℝ) (qstar : ℕ) : Option (ℕ × ℝ) → ℝ → ℕ → ℝ
  | none, t => if cont then
      M3.familyDenominators (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - t) η)
        (heightLength (1 - timeOf J) η))
    else M3.jumpDenominators L (if cont then heightLength (1 - t) η else heightLength (1 - t) 0) qstar
  | some F, t => M3.familyDenominators (M3.familyLength F.2 M3.furtherLengthExp J (heightLength (1 - t) η)
      (heightLength (1 - timeOf J) η))

/-- **Lemma 8.19 where the bounds hold.** -/
theorem column_ok (hcol : QD.Column.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ (C ε₂₀ : ℝ) (Cq : ℕ → ℝ), 0 < C ∧ 0 < ε₂₀ ∧ (∀ q, 0 < Cq q) ∧ ∀ Cw : ℝ, 1 ≤ Cw → ∃ Cd₀ : ℕ → ℝ,
    ∀ (qpol qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)),
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) → ∀ M : ℕ, 1 ≤ M →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ (s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (qmax : ℝ≥0 → ℕ) (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
      (g₀ : Λ → ℂ) (H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Λ → ℂ) (t : ℝ≥0),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let G₀ := shiftedResolvent H₀ S s₀ z g₀
    let G := shiftedResolvent (H' t) S t z (g t)
    let hf : ℝ → ℝ := fun u => heightLength (1 - u) η
    let htf : ℝ → ℝ := fun u => if cont then hf u else heightLength (1 - u) 0
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let bb := if cont then M4.bCont J (hf t) else M4.bJump L
    let fF := if cont then M4.fCont (hf t) else M4.fJump L
    let υ := if cont then M4.upsilonCont R (hdf t) (hf t) else M4.upsilonJump L
    1 / 2 ≤ s₀ → s₀ ≤ sIn → sIn < sFin → (sFin : ℝ) ≤ 1 → (η = 0 → (sFin : ℝ) < 1) → sIn ≤ t → t ≤ sFin →
    H₀.IsHermitian → (H' t).IsHermitian → M4.IsStabilityBranch H₀ S s₀ z g₀ →
    (cont = true → L = J ∧ timeOf J ≤ sIn ∧ (M : ℝ) ≤ R ∧ IsRangeOne (H' t) ∧ 1 ≤ qstar ∧ 1 ≤ Cd ∧
      (∀ F ∈ further, qstar ≤ F.1 ∧ Cd ≤ F.2) ∧ M4.PersistP1 η J Cd Cw n S g₀ ∧ 100 ≤ Cd) →
    (cont = false → ν₀ = 1 / 10 ^ 16 ∧ (sFin : ℝ) < 1 ∧ 1 ≤ qpol ∧
      ((M : ℝ) * Λ.card) ^ (1 / (2 * (qpol : ℝ))) ≤ L ^ (5 / 10 ^ 6 : ℝ) ∧ 1 ≤ qstar ∧ qstar ≤ qmax t) →
    okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g t →
    ∀ F : Option (ℕ × ℝ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) →
    ∀ k : Fin 3 → ℕ, (cont = true → multiIndexAbs k = famOrd qstar F) →
      (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) →
      (cont = true → Cd₀ (famOrd qstar F) ≤ famConst Cd F) →
    ∀ (adj : Bool) (x₀ : Λ) (ψ : Fin M → ℂ), M3.IsUnitVec ψ →
    let Ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) ^ 2 * hf u ^ 2 * M4.testU G₀ x₀ ψ
    let Φ : ((Λ × Fin M) → (Λ × Fin M) → ℂ) → ℝ := fun Z =>
      ∑ x, M4.weightField S g₀ x * M3.columnWeight (orbDisplace k (Matrix.of Z)) x₀ ψ x
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2) volume t₁ t₂ ∧
        ∫ u in t₁..t₂, 3 / 4 * (multiIndexAbs k : ℝ) * htf u ^ 2 + hf u ^ 2 ≤ Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      fderiv ℝ Φ (oriL adj G) (oriL adj (resolventDrift S t G)) +
          (1 / 2 : ℝ) * ∑ ι, fderiv ℝ (fderiv ℝ Φ) (oriL adj G)
            (oriL adj (resolventNoise S t G ι)) (oriL adj (resolventNoise S t G ι)) ≤
        (C * (1 + Cw) ^ 2 * htf t ^ 2 + Cq (famOrd qstar F) * R ^ 201 * υ * fF * hf t ^ 2) * Ξ t ∧
      ∑ ι, fderiv ℝ Φ (oriL adj G) (oriL adj (resolventNoise S t G ι)) ^ 2 ≤
        (Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 10 * bb * fF * hf t ^ 2) * Ξ t ^ 2 := by
  obtain ⟨C, ε₂₀, Cq, hC, hε, hCq, hF⟩ := hcol cstar hc0 hc1 a b ha hab hb
  refine ⟨C, ε₂₀, Cq, hC, hε, hCq, fun Cw hCw => ?_⟩
  obtain ⟨Cd₀, hF⟩ := hF Cw hCw
  refine ⟨Cd₀, fun qpol qstar Cd further => ?_⟩
  obtain ⟨L₁, hL₁, h1⟩ := hF qpol qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  obtain ⟨L₂, hL₂, h2⟩ := hF (10 ^ 9) qstar Cd (further.map Prod.fst) (further.map Prod.snd)
  have hzip := zip_map_fst_snd further
  have hlen : (further.map Prod.snd).length = (further.map Prod.fst).length := by simp
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), fun ν₀ hν hν' L hL ε₂ hε2 hε2' n Λ hcube c hc hdeg M hM E η hE hη
    hη1 s₀ sIn sFin cont J qmax H₀ g₀ H' g t => ?_⟩
  intro S z R m G₀ G hf htf hdf bb fF υ hs1 hs2 hs3 hs4 hs5 ht1 ht2 hH₀ hH' hg₀ hcont hjump hok F hFam k hk1 hk2 hCd
    adj x₀ ψ hψ Ξ Φ
  simp only [okAt, Real.toNNReal_coe] at hok
  simp only [oriL_apply]
  obtain ⟨hbr, hbasic, hoff, hcore, hmom, hjw, htests⟩ := hok
  have hsIF : (sIn : ℝ) < sFin := hs3
  have ht1' : (sIn : ℝ) ≤ t := ht1
  have ht2' : (t : ℝ) ≤ sFin := ht2
  cases cont
  · obtain ⟨j1, j2, j3, j4, j5, j6⟩ := hjump rfl
    have hF' : F = none := by
      rcases hFam with h | ⟨h, -⟩
      · exact h
      · exact absurd h (by decide)
    subst hF'
    obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h1 ν₀ hν hν' L ((le_max_left _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE hη
      hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr false J (qmax t) hlen
      (fun h => absurd h (by decide)) (fun _ => ⟨j1, j2, j3, j4, j5, j6⟩) ε₂ hε2 hε2'
      (fun h => absurd h (by decide)) ⟨hbasic, hoff⟩ hcore (fun h => absurd h (by decide)) hjw
      htests none (Or.inl rfl) k (hk2 rfl) (fun h => absurd h (by decide)) adj x₀ ψ hψ
    have hΞ := hpos t ht1' ht2'
    exact ⟨hpos, hrate, (div_le_iff₀ hΞ).1 hdr, (div_le_iff₀ (pow_pos hΞ 2)).1 hbk⟩
  · obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ := hcont rfl
    have htests' : M4.ContinuationTests 1 S g₀ G₀ G n J η t sIn sFin qstar Cd
        ((further.map Prod.fst).zip (further.map Prod.snd)) := by
      rw [hzip]; exact htests
    have hFam' : F = none ∨ (true = true ∧ ∃ F' ∈ (further.map Prod.fst).zip (further.map Prod.snd), F = some F') := by
      rw [hzip]; exact hFam
    rcases F with _ | F'
    · obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h2 ν₀ hν hν' L ((le_max_right _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE
        hη hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr true J (qmax t) hlen
        (fun _ => ⟨c1, c2, c3, rfl, c4, c5, c6, by rw [hzip]; exact c7⟩) (fun h => absurd h (by decide)) ε₂ hε2
        hε2' (fun _ => ⟨c8, c9⟩) ⟨hbasic, hoff⟩ hcore hmom (fun h => absurd h (by decide)) htests' none hFam' k
        (hk1 rfl) (hCd) adj x₀ ψ hψ
      have hΞ := hpos t ht1' ht2'
      exact ⟨hpos, hrate, (div_le_iff₀ hΞ).1 hdr, (div_le_iff₀ (pow_pos hΞ 2)).1 hbk⟩
    · obtain ⟨-, hpos, hrate, hdr, hbk⟩ := h2 ν₀ hν hν' L ((le_max_right _ _).trans hL) n Λ hcube c hc hdeg M hM E η hE
        hη hη1 s₀ sIn sFin t hs1 hs2 hsIF hs4 hs5 ht1' ht2' H₀ (H' t) g₀ (g t) hH₀ hH' hg₀ hbr true J (qmax t) hlen
        (fun _ => ⟨c1, c2, c3, rfl, c4, c5, c6, by rw [hzip]; exact c7⟩) (fun h => absurd h (by decide)) ε₂ hε2
        hε2' (fun _ => ⟨c8, c9⟩) ⟨hbasic, hoff⟩ hcore hmom (fun h => absurd h (by decide)) htests' (some F') hFam' k
        (hk1 rfl) (hCd) adj x₀ ψ hψ
      have hΞ := hpos t ht1' ht2'
      exact ⟨hpos, hrate, (div_le_iff₀ hΞ).1 hdr, (div_le_iff₀ (pow_pos hΞ 2)).1 hbk⟩

end QD.Persist
