module

public import QD.Proofs.Persist.BlockOk
public import QD.Proofs.Persist.RangeOne

/-!
# Persistence, part 2 (block): Lemma 8.20 in the setting of the parts

Proposition 8.11 (Step 1). `QD.Persist.block_at`: `QD.Persist.block_ok` with its hypotheses
read off those of `QD.Persist.PartsBound`: the setting (`M4.IsOrbitalSetting`), the systems (with `100 ≤ C_d` for the
continuation, `Cfam₀ = 100`), (P1), at a time `t ∈ [s_in, s_fin]` at which `ok` holds along one path; the range one of `H'_t`
for the continuation by `isRangeOne_input_path`, and `q_* ≤ q_max(t)` with jumps from the formula of `q_max`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity

/-- With jumps, `q_* ≤ q_max(t)`. -/
lemma qstar_le_qmax {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {qmaxIn qstar : ℕ}
    (hq : ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card) (h : qstar ≤ qmaxIn - 3 * T.card) (t : ℝ≥0) :
    qstar ≤ qmax t := by
  rw [hq]
  refine h.trans (Nat.sub_le_sub_left (Nat.mul_le_mul_left _ (Finset.card_le_card (Finset.filter_subset _ _))) _)

/-- The conclusion of `QD.Persist.block_at` after its constants: Lemma 8.20 at the times with `ok`, in the setting of
the
parts. -/
@[expose] def BlockAtBound (cstar a b ε₂₀ : ℝ) (Cq : ℕ → ℝ) (Cw : ℝ) (qpol qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ))
    (L₀ : ℝ) : Prop :=
    ∀ ν₀ : ℝ, ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)) (c : Cond) (M : ℕ), 1 ≤ M →
    ∀ (E η s₀ : ℝ) (sIn sFin : ℝ≥0) (cont : Bool) (J : ℝ) (T : Finset ℝ≥0) (qmax : ℝ≥0 → ℕ) (qmaxIn : ℕ),
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₀ : Ω → Λ → ℂ)
      (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ),
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let R := M3.lengthR L ν₀
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let hf : ℝ → ℝ := fun u => heightLength (1 - u) η
    let hdf : ℝ → ℝ := fun u => M3.familyLength Cd M3.baseLengthExp J (hf u) (hf (timeOf J))
    let bf : ℝ → ℝ := fun u => if cont then M4.bCont J (hf u) else M4.bJump L
    M4.IsOrbitalSetting P ℱ c cstar n W (Set.Icc a b) ν₀ L z s₀ sIn sFin H₀ g₀ H' T →
    (cont = true → (∀ ω, M4.ContinuationSystem J L R sIn T (H' sIn ω) qstar Cd further) ∧ 100 ≤ Cd) →
    (cont = false → M4.JumpSystem (Λ := Λ) (M := M) ν₀ sFin L qpol qstar T qmax qmaxIn) →
    (cont = true → ∀ ω, M4.PersistP1 η J Cd Cw n S (g₀ ω)) →
    ∀ F : Option (ℕ × ℝ), (F = none ∨ (cont = true ∧ ∃ F' ∈ further, F = some F')) →
    ∀ k : Fin 3 → ℕ, (cont = true → multiIndexAbs k = famOrd qstar F) →
    ∀ ω (t : ℝ≥0), sIn ≤ t → t ≤ sFin →
    okAt cont n L R ε₂ η m z S J sIn sFin qpol qstar Cd further qmax (g₀ ω) (shiftedResolvent (H₀ ω) S s₀ z (g₀ ω))
      (fun t => H' t ω) (fun t => g t ω) t →
    (cont = false → qstar ≤ multiIndexAbs k ∧ multiIndexAbs k ≤ qmax t) →
    ∀ (adj : Bool) (x y : Λ),
    let G := shiftedResolvent (H' t ω) S t z (g t ω)
    let υ := if cont then M4.upsilonCont R (hdf t) (hf t) else M4.upsilonJump L
    let Ξ : ℝ → ℝ := fun u => famGamma cont L J Cd η qstar F u (multiIndexAbs k) * bf u
    (∀ u, (sIn : ℝ) ≤ u → u ≤ sFin → 0 < Ξ u) ∧
      (∀ t₁ t₂, (sIn : ℝ) ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ sFin →
        IntervalIntegrable (fun u => (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * hf u ^ 2 else 0)) volume
          t₁ t₂ ∧
        ∫ u in t₁..t₂, (if cont then (3 / 8 * (multiIndexAbs k : ℝ) - 1 / 4) * hf u ^ 2 else 0) ≤
          Real.log (Ξ t₂) - Real.log (Ξ t₁)) ∧
      matOpNorm (block (orbDisplace k (if adj then (resolventDrift S t G)ᴴ else resolventDrift S t G)) x y) ≤
        (Cq (famOrd qstar F) * R ^ 200 * (υ / bf t) * hf t ^ 2) * Ξ t ∧
      ∀ u u' : Fin M → ℂ, M3.IsUnitVec u → M3.IsUnitVec u' →
        ∑ ι, ‖star u ⬝ᵥ (block (orbDisplace k (if adj then (resolventNoise S t G ι)ᴴ else resolventNoise S t G ι)) x y *ᵥ u')‖ ^ 2 ≤
          (Cq (famOrd qstar F) * (M : ℝ)⁻¹ * R ^ 4 * hf t ^ 2 *
            (υ / bf t + if cont = false ∧ qstar < multiIndexAbs k then L ^ (-20 : ℤ) else 0)) * Ξ t ^ 2

/-- **Lemma 8.20 in the setting of the parts.** -/
theorem block_at (hblock : QD.Block.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ (ε₂₀ : ℝ) (Cq : ℕ → ℝ), 0 < ε₂₀ ∧ (∀ q, 0 < Cq q) ∧ ∀ Cw : ℝ, 1 ≤ Cw →
    ∀ (qpol qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)),
    ∃ L₀ : ℝ, 2 ≤ L₀ ∧ BlockAtBound cstar a b ε₂₀ Cq Cw qpol qstar Cd further L₀ := by
  obtain ⟨-, ε₂₀, Cq, -, hε, hCq, hF⟩ := block_ok hblock hc0 hc1 ha hab hb
  refine ⟨ε₂₀, Cq, hε, hCq, fun Cw hCw qpol qstar Cd further => ?_⟩
  obtain ⟨L₀, hL₀, h⟩ := hF Cw hCw qpol qstar Cd further
  refine ⟨L₀, hL₀, fun ν₀ L hL ε₂ hε2 hε2' n Λ c M hM E η s₀ sIn sFin cont J T qmax qmaxIn Ω mΩ P ℱ W H₀ g₀ H' g => ?_⟩
  intro S z R m hf hdf bf hset hcs hjs hP1 F hFam k hk1 ω t ht1 ht2 hok hk2 adj x y
  obtain ⟨⟨-, -, hc, hdeg⟩, hcube, -, hpar, -, hH₀, hpath⟩ := hset
  obtain ⟨hE, hη, hη1, hs1, hs2, hs3, hs4, hs5, -, hν0, hν⟩ := hpar
  have hH' : (H' t ω).IsHermitian := ((hpath.2.1 t ht1 ht2).2 ω)
  refine h ν₀ hν0 hν L hL ε₂ hε2 hε2' n Λ hcube c hc hdeg M hM E η hE hη hη1 s₀ sIn sFin cont J qmax (H₀ ω) (g₀ ω)
    (fun t => H' t ω) (fun t => g t ω) t hs1 hs2 hs3 hs4 hs5 ht1 ht2 (hH₀ ω).1 hH' (hH₀ ω).2 ?_ ?_ hok F hFam k hk1 hk2
    adj x y
  · intro hc'
    obtain ⟨hsys, h100⟩ := hcs hc'
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hsys ω
    have hrel : ∀ s t, sIn ≤ s → s ≤ t → t ≤ sFin → (∀ u ∈ (∅ : Finset ℝ≥0), ¬ (s < u ∧ u ≤ t)) → ∀ ω,
        H' t ω - hermitianBM S W t ω = H' s ω - hermitianBM S W s ω := fun s t h1 h2 h3 _ =>
      hpath.2.2 s t h1 h2 h3 (by rw [c4]; exact fun u hu => absurd hu (Finset.notMem_empty u))
    exact ⟨c1, c2, c3, isRangeOne_input_path hrel ht1 ht2 ω c5, c6, c7, c8, hP1 hc' ω, h100⟩
  · intro hj
    obtain ⟨j1, j2, j3, j4, j5, j6, j7⟩ := hjs hj
    exact ⟨j1, j2, j3, j4, j5, qstar_le_qmax j6 j7 t⟩

end QD.Persist
