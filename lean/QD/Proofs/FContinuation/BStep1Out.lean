module

public import QD.Proofs.FContinuation.BStep1Inc
public import QD.Lib.TransformLine

/-!
# Proposition 11.5, Steps 1–2: the increments of `h₀⁻²𝒴`, `C°` and `𝒞` over the groups of roots

proof of Proposition 11.5. On one doubling interval, for the pair `(z₁, z₂)`, the mesh time `s'` and a partition
`grp` of the roots (the boxes of Step 2, or one group for the whole cube): `StateHyp` holds on `[s_a, τ ∧ s']`
(`stateHyp_of`, with the invertibility of the added conclusions of `inc_pair`), so `StateHyp.exists_inc_groups` gives
increment processes
over the groups adding up to `Φ(p_t) - Φ(p_{s_a})` for `Φ` the scaled projection `h₀⁻²𝒴` (`linMap`), `C°_{τ'}` (opposite
signs, `C^∞`) and `𝒞_{τ'}` (a real pair, `C^∞` where the transfer is invertible, which holds up to `τ ∧ s'`), and `inc_pair`
bounds each of them by `b` outside an event of probability at most `C n³ e^{-cw}` given `ℱ_{s_a}` (`step1_groups`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.FContState

open QD.Lib.PairIncrement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The points where a continuous matrix function is invertible form an open set. -/
lemma isOpen_setOf_isUnit {X n : Type*} [TopologicalSpace X] [Fintype n] [DecidableEq n]
    {f : X → Matrix n n ℂ} (hf : Continuous f) : IsOpen {x | IsUnit (f x)} := by
  have e : {x | IsUnit (f x)} = (fun x => (f x).det) ⁻¹' {0}ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_singleton_iff]
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [e]
  exact isOpen_compl_singleton.preimage hf.matrix_det

/-- **The increments of `h₀⁻²𝒴`, `C°` and `𝒞` over the groups of a partition of the roots, with Proposition 7.1.**
-/
theorem step1_groups (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    (hIF : QD.ItoFormula.Stmt) (hito : QD.M2Ito.Stmt) (hcont : QD.M2Continuation.Stmt) (hIE : QD.ItoIntegralExists.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (qStar : ℕ) (hq : 1 ≤ qStar) (Cd : ℝ) (hCd : 1 ≤ Cd) (further : List (ℕ × ℝ))
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ J ^ ν₀ →
    ∀ E₁ E₂ η : ℝ, E₁ ∈ Icc a b → E₂ ∈ Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ δ : ℝ, 0 < δ → 2 * ε₂ < δ → 1 / 2 + δ ≤ ‖(mscBoundary E₁ * mscBoundary E₁)⁻¹ - 1 / 2‖ →
      1 / 2 + δ ≤ ‖(mscBoundary E₂ * mscBoundary E₂)⁻¹ - 1 / 2‖ →
    ∀ (U : List ℂ) (𝒢 : Finpartition Λ), (⟨E₁, η⟩ : ℂ) ∈ U → (⟨E₂, η⟩ : ℂ) ∈ U →
    ∀ sJ sa s' sb : ℝ≥0, 1 / 2 ≤ (sJ : ℝ) → timeOf J ≤ sJ → sJ < sb → sJ ≤ sa → sa ≤ s' → s' ≤ sb → (sb : ℝ) ≤ 1 →
      (η = 0 → (sb : ℝ) < 1) →
      (∀ t : ℝ≥0, sa ≤ t → t ≤ sb →
        heightLength (1 - (sa : ℝ)) η ≤ heightLength (1 - (t : ℝ)) η ∧
          heightLength (1 - (t : ℝ)) η ≤ 2 * heightLength (1 - (sa : ℝ)) η) →
      0 < heightLength (1 - timeOf J) η → heightLength (1 - timeOf J) η ≤ heightLength (1 - (sa : ℝ)) η →
      J / 2 ≤ heightLength (1 - (sa : ℝ)) η →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ τ : Ω → ℝ≥0, IsStoppingTime ℱ (fun ω => (τ ω : WithTop ℝ≥0)) → (∀ ω, sa ≤ τ ω) →
    ∀ (Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ht₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      (∀ t, sa ≤ t → Measurable[ℱ t] (Ht t)) → (∀ ω, Continuous fun t => Ht t ω) →
      (∀ t ω, Ht t ω = Ht sa ω +
        ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι) →
      (∀ ω t, sa ≤ t → t ≤ τ ω →
        okFC c n J (J ^ ν₀) ε₂ η U 𝒢 sJ sb qStar Cd further t (Ht t ω) (Ht₀ ω) ∧ IsRangeOne (Ht t ω)) →
    ∀ (l : Bool) (w : ℝ), 1 ≤ w → ∀ (K : Type) [Fintype K] [DecidableEq K] (grp : Root Λ → K),
    let S := walkMatrix c Λ
    let ζ₁ : ℂ := ⟨E₁, η⟩
    let ζ₂ : ℂ := ⟨E₂, η⟩
    let ha0 : ℝ := heightLength (1 - (sa : ℝ)) η
    let σ' : Ω → ℝ≥0 := fun ω => min (τ ω) s'
    let G₁ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
      shiftedResolvent (Ht t ω) S t ζ₁ (clampSel c sa sb ζ₁ Ht t ω)
    let G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
      sideRes (Ht t ω) S t l ζ₂ (clampSel c sa sb ζ₂ Ht t ω)
    let bnd : ℝ := M3.incrementBound C (J ^ ν₀) w
      ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)))
    let pr : ℝ := C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))
    (∀ ω t, sa ≤ t → t ≤ σ' ω → IsUnit (1 - (((s' : ℝ) - t : ℝ) : ℂ) • (twoRes (G₁ t ω) (G₂ t ω) * cplx S)) ∧
      (η = 0 → E₁ = E₂ → l = true → IsUnit (1 + ((1 - (s' : ℝ) : ℝ) : ℂ) •
        (continuation S ((s' : ℝ) - t) (twoRes (G₁ t ω) (G₂ t ω)) * (1 - cplx S))))) ∧
    ∀ Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ,
      (Φ = linMap Λ (ha0 ^ 2)⁻¹ ∨
        (l = true ∧ Φ = M7.centredCircMap S (cellAverage 𝒢) (1 - s') (specGap ζ₁ (conj ζ₂))
          (vStarPair (mscF ζ₁) (conj (mscF ζ₂)))) ∨
        (η = 0 ∧ E₁ = E₂ ∧ l = true ∧
          Φ = M7.comparisonMap S (cellAverage 𝒢) (1 - s') 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))))) →
      ∃ I : K → ℝ≥0 → Ω → Matrix Λ Λ ℂ,
        (∀ k, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) (Finset.univ.filter (grp · = k)) sa σ'
          (fun ι t ω => Matrix.of (M7.itoNoise Φ (M7.contPoint S t s' (G₁ t ω) (G₂ t ω))
            (M7.contPointNoise S t s' (G₁ t ω) (G₂ t ω) ι)))
          (fun t ω => ∑ r ∈ Finset.univ.filter (grp · = k), Matrix.of (M7.itoRootDrift Φ
            (M7.contPoint S t s' (G₁ t ω) (G₂ t ω)) (M7.contPointRootDrift S t s' (G₁ t ω) (G₂ t ω) r)
            (M7.directionSet r) (fun ι => M7.contPointNoise S t s' (G₁ t ω) (G₂ t ω) ι))) (I k)) ∧
        (∀ k (A : Set Ω), MeasurableSet[ℱ sa] A → P (A ∩ incBig bnd sa σ' (I k)) ≤ ENNReal.ofReal pr * P A) ∧
        ∀ᵐ ω ∂P, ∀ t, sa ≤ t → t ≤ σ' ω →
          ∑ k, I k t ω = Matrix.of (Φ (M7.contPoint S t s' (G₁ t ω) (G₂ t ω))) -
            Matrix.of (Φ (M7.contPoint S sa s' (G₁ sa ω) (G₂ sa ω))) := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hε₂₀, hP⟩ := inc_pair hInc hob hstab hc0 hc1 ha hab hb qStar hq Cd hCd further hfur
  refine ⟨C, c', max L₀ 2, ε₂₀, hC, hc', hε₂₀, fun ν₀ hν0 hν1 J hJ' ε₂ hε0 hε Λ n hΛ hbox c hc hdeg M hM
    hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ hlam₁ hlam₂ U 𝒢 hU₁ hU₂ sJ sa s' sb hsJ2 hJs hJb hJa hs' hs'b hb1 hb1η hhh
    hhJ0 hhJa hhalf Ω mΩ P ℱ W hW τ hτ hτa Ht Ht₀ hHm hHc hform hok l w hw K _ _ grp => ?_⟩
  intro S ζ₁ ζ₂ ha0 σ' G₁ G₂ bnd pr
  have hJ : L₀ ≤ J := (le_max_left _ _).trans hJ'
  have hJ2 : 2 ≤ J := (le_max_right _ _).trans hJ'
  obtain ⟨hcl2, hB⟩ := hP ν₀ hν0 hν1 J hJ ε₂ hε0 hε Λ n hΛ hbox c hc hdeg M hM hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ
    hlam₁ hlam₂ U 𝒢 hU₁ hU₂ sJ sa s' sb hsJ2 hJs hJb hJa hs' hs'b hb1 hb1η hhh hhJ0 hhJa hhalf Ω mΩ P ℱ W hW τ hτ hτa
    Ht Ht₀ hHm hHc hform hok l w hw
  refine ⟨hcl2, fun Φ hΦ => ?_⟩
  have hHerm : ∀ t ω, (Ht t ω).IsHermitian := fun t ω =>
    isHermitian_of_formula (hok ω sa le_rfl (hτa ω)).1.1 (hform t ω)
  have hE₁4 : E₁ ^ 2 ≤ 4 := by nlinarith [hE₁.1, hE₁.2]
  have hE₂4 : E₂ ^ 2 ≤ 4 := by nlinarith [hE₂.1, hE₂.2]
  have hR0 : 0 < J ^ ν₀ := Real.rpow_pos_of_pos (by linarith) _
  have hSH := stateHyp_of hstab hc0 hc1 hbox hc hdeg hM hR0 hη0 hE₁4 hE₂4 hδ hlam₁ hlam₂ hεδ hU₁ hU₂ (W := W) hs' hs'b
    hb1 hb1η hτ hτa hHm hHc hform hok l fun ω t h1 h2 => by
      have htb : t ≤ sb := (h2.trans (min_le_right _ _)).trans hs'b
      rw [← (sideRes_clampSel (c := c) (z := ⟨E₁, η⟩) (hHerm t ω) h1 htb l).1,
        ← (sideRes_clampSel (c := c) (z := ⟨E₂, η⟩) (hHerm t ω) h1 htb l).2]
      exact (hcl2 ω t h1 h2).1
  suffices H : ∃ U' : Set ((Λ → ℂ) × (Λ → Λ → ℂ)), IsOpen U' ∧ ContDiffOn ℝ 2 Φ U' ∧
      ∀ ω t, sa ≤ t → t ≤ σ' ω → M7.contPoint S t s' (G₁ t ω) (G₂ t ω) ∈ U' by
    obtain ⟨U', hU', hΦ', hpU⟩ := H
    obtain ⟨I, hI, hsum⟩ :=
      hSH.exists_inc_groups hIF hito hcont hIE hc0 hc1 ha hab hb hΛ hc hdeg hM hE₁ hE₂ hη0 hη1
        (show (⟨E₂, η⟩ : ℂ).im = (⟨E₁, η⟩ : ℂ).im from rfl) hW Φ hU' hΦ' hpU grp
    exact ⟨I, hI, fun k A hA => hB _ Φ hΦ (I k) (hI k) A hA, hsum⟩
  rcases hΦ with rfl | ⟨hl, rfl⟩ | ⟨h0, hE, hl, rfl⟩
  · exact ⟨univ, isOpen_univ, (linMap Λ (ha0 ^ 2)⁻¹).contDiff.contDiffOn, fun _ _ _ _ => mem_univ _⟩
  · exact ⟨univ, isOpen_univ, (QD.Lib.TransformLine.contDiff_centredCircMap S _ _ _ _).contDiffOn,
      fun _ _ _ _ => mem_univ _⟩
  · refine ⟨{p | IsUnit (QD.Lib.TransformLine.facM S (1 - (s' : ℝ)) p)}, isOpen_setOf_isUnit ?_,
      fun p hp => (QD.Lib.TransformLine.contDiffAt_comparisonMap S _ _ _ _ (m := 2) hp).contDiffWithinAt,
      fun ω t h1 h2 => (hcl2 ω t h1 h2).2 h0 hE hl⟩
    have hY : Continuous fun p : (Λ → ℂ) × (Λ → Λ → ℂ) => (Matrix.of p.2 : Matrix Λ Λ ℂ) := continuous_snd
    exact continuous_const.add ((continuous_const_smul _).comp (hY.matrix_mul continuous_const))

end QD.FContinuation
