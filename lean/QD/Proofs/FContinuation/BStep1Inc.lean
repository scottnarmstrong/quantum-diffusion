module

public import QD.Statements.M3.Increments
public import QD.Proofs.FContinuation.BStep1
public import QD.Lib.FContState.LinMap

/-!
# Proposition 11.5, Step 1: Proposition 7.1 for a pair on one doubling interval

proof of Proposition 11.5 ("Take `w = J^{0.00005}`. For a deterministic final time in the interval the bound of
Proposition 7.1 is `C R^{2000}(√(wῡ) + ῡ)`"). On one doubling interval `[s_a, s_b]`, with the stop `τ ≥ s_a` and the
input `Ht` of `exists_intervalStop_ok`, Proposition 7.1 is applied with `s_in = s_a`, the mesh time `s' ∈ [s_a, s_b]` as the
horizon, `h₀ = h_a`, the clamped trace fields, `υ` of the base family and `υ_* = ῡ` (as in `blockChange`), to the pair
`(z₁, z₂)` with `up₁ = true`, `up₂ = !l` (`l`: opposite signs). `inc_pair` restates its conclusion on the coefficients of
`Φ(p)` along the state `p = (v, 𝒴)` of `StateHyp` (`sideRes`, `QD.M7.itoNoise`, `QD.M7.itoRootDrift`): for `Φ` the scaled
projection `h₀⁻²𝒴` (`linMap`), `C°_{τ'}` (opposite signs) and `𝒞_{τ'}` (a real conjugate pair), every increment over a group of
roots exceeds `b = C R^{2000}(√(wῡ) + ῡ)` on `[s_a, τ ∧ s']` with probability at most `C n³ e^{-cw}` given `ℱ_{s_a}`; and the
continuation (and, for a real pair, the transfer) is invertible there.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal Matrix ComplexConjugate

namespace QD.FContinuation

open QD.Lib.FContState

open QD.Lib.PairIncrement QD.Lib.VStarConj

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The event that the increment process `I` exceeds `b` between two times of `[s_a, σ]`. -/
def incBig {Ω : Type} (b : ℝ) (sa : ℝ≥0) (σ : Ω → ℝ≥0) (I : ℝ≥0 → Ω → Matrix Λ Λ ℂ) : Set Ω :=
  {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ σ ω ∧ b < matOpNorm (I t₂ ω - I t₁ ω)}

/-- **Proposition 7.1 for the pair `(z₁, z₂)` on one doubling interval, read on the state of `StateHyp`.**
-/
theorem inc_pair (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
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
    ∀ (l : Bool) (w : ℝ), 1 ≤ w →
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
    ∀ (𝒮 : Finset (Root Λ)) (Φ : (Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ),
      (Φ = linMap Λ (ha0 ^ 2)⁻¹ ∨
        (l = true ∧ Φ = M7.centredCircMap S (cellAverage 𝒢) (1 - s') (specGap ζ₁ (conj ζ₂))
          (vStarPair (mscF ζ₁) (conj (mscF ζ₂)))) ∨
        (η = 0 ∧ E₁ = E₂ ∧ l = true ∧
          Φ = M7.comparisonMap S (cellAverage 𝒢) (1 - s') 0 (vStarPair (mscBoundary E₁) (conj (mscBoundary E₁))))) →
      ∀ I : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsGroupIncrement P ℱ (fun ι => W ι.toLattice) 𝒮 sa σ'
          (fun ι t ω => Matrix.of (M7.itoNoise Φ (M7.contPoint S t s' (G₁ t ω) (G₂ t ω))
            (M7.contPointNoise S t s' (G₁ t ω) (G₂ t ω) ι)))
          (fun t ω => ∑ r ∈ 𝒮, Matrix.of (M7.itoRootDrift Φ (M7.contPoint S t s' (G₁ t ω) (G₂ t ω))
            (M7.contPointRootDrift S t s' (G₁ t ω) (G₂ t ω) r) (M7.directionSet r)
            (fun ι => M7.contPointNoise S t s' (G₁ t ω) (G₂ t ω) ι))) I →
      ∀ A : Set Ω, MeasurableSet[ℱ sa] A → P (A ∩ incBig bnd sa σ' I) ≤ ENNReal.ofReal pr * P A := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hI⟩ := hInc cstar hc0 hc1 a b ha hab hb
  obtain ⟨L₀p, hPL⟩ := param_live hob hc0 hc1 ha hab hb qStar hq Cd hCd further hfur
  obtain ⟨J₁, -, hU1⟩ := upsilonBar_le_one (Cd := Cd) (by linarith)
  refine ⟨C, c', max L₀ (max L₀p J₁), ε₂₀, hC, hc', hε₂₀, fun ν₀ hν0 hν1 J hJ ε₂ hε0 hε Λ n hΛ hbox c hc hdeg M hM
    hMJ E₁ E₂ η hE₁ hE₂ hη0 hη1 δ hδ hεδ hlam₁ hlam₂ U 𝒢 hU₁ hU₂ sJ sa s' sb hsJ2 hJs hJb hJa hs' hs'b hb1 hb1η hhh
    hhJ0 hhJa hhalf Ω mΩ P ℱ W hW τ hτ hτa Ht Ht₀ hHm hHc hform hok l w hw => ?_⟩
  intro S ζ₁ ζ₂ ha0 σ' G₁ G₂ bnd pr
  have hJL : L₀ ≤ J := (le_max_left _ _).trans hJ
  have hJp : L₀p ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJ₁ : J₁ ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hν1' : ν₀ ≤ 10 ^ (-16 : ℝ) := by rw [ten_rpow_neg_sixteen]; exact hν1
  have hJ0 : 0 < J := by linarith
  have hR0 : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  have hapos : 0 < ha0 := by linarith
  set ub : ℝ := (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)) with hub
  have hub0 : 0 < ub := by
    have h1 : 0 < √(max Cd (J ^ M3.baseLengthExp)) := Real.sqrt_pos.2 (lt_max_of_lt_left (by linarith))
    have h2 : 0 < ha0 ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hapos _
    positivity
  have hHerm : ∀ t ω, (Ht t ω).IsHermitian := fun t ω =>
    isHermitian_of_formula (hok ω sa le_rfl (hτa ω)).1.1 (hform t ω)
  let υ : ℝ≥0 → Ω → ℝ := fun t _ => M4.upsilonCont (J ^ ν₀)
    (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - (t : ℝ)) η) (heightLength (1 - timeOf J) η))
    (heightLength (1 - (t : ℝ)) η)
  let gf : ℂ → ℝ≥0 → Ω → Λ → ℂ := fun ζ => clampSel c sa sb ζ Ht
  have hE₁4 : E₁ ^ 2 ≤ 4 := by nlinarith [hE₁.1, hE₁.2]
  have hE₂4 : E₂ ^ 2 ≤ 4 := by nlinarith [hE₂.1, hE₂.2]
  have hs'1 : (s' : ℝ) ≤ 1 := (NNReal.coe_le_coe.2 hs'b).trans hb1
  have hs'η : η = 0 → (s' : ℝ) < 1 := fun h => (NNReal.coe_le_coe.2 hs'b).trans_lt (hb1η h)
  have hgf : ∀ ζ ∈ ({ζ₁, ζ₂} : Set ℂ), StronglyAdapted ℱ (gf ζ) ∧
      ∀ ω, ContinuousOn (fun t => gf ζ t ω) (Icc sa (min (τ ω) s')) := by
    intro ζ hζ
    rcases hζ with rfl | rfl
    · exact clamp_live hstab hc0 hc1 hbox hc hdeg hM hR0 hη0 hE₁4 hδ hlam₁ hεδ hU₁ hs' hs'b hb1 hb1η hHm hHc hHerm hok
    · exact clamp_live hstab hc0 hc1 hbox hc hdeg hM hR0 hη0 hE₂4 hδ hlam₂ hεδ hU₂ hs' hs'b hb1 hb1η hHm hHc hHerm hok
  have hbd : ∀ _ω : Ω, 0 < ub ∧ ub ≤ 1 := fun _ => ⟨hub0, hU1 J hJ₁ ν₀ hν0 hν1' ha0 hhalf⟩
  have hmain := hI ν₀ hν0 hν1 J hJL ε₂ hε0 hε n Λ hΛ c hc hdeg M hM E₁ E₂ η hE₁ hE₂ hη0 hη1 true (!l)
    (fun h => absurd h (by decide)) 𝒢 sa s' ha0 hs' hs'1 hs'η
    (fun t h1 h2 => hhh t h1 (h2.trans hs'b)) Ω mΩ P ℱ W hW τ hτ hτa Ht gf υ (fun _ => ub)
    (hHm sa le_rfl) (fun ω => hHerm sa ω) (fun t ω _ => hform t ω) hgf measurable_const hbd
    (fun t ω hl => ?live) w hw
  case live =>
    obtain ⟨h1, h2⟩ := hl
    have htτ : t ≤ τ ω := h2.trans (min_le_left _ _)
    have htb : t ≤ sb := (h2.trans (min_le_right _ _)).trans hs'b
    have hht := hhh t h1 htb
    have hpos : 0 < heightLength (1 - (t : ℝ)) η := hapos.trans_le hht.1
    obtain ⟨hok1, hrange⟩ := hok ω t h1 htτ
    have hP := fun E (hE : E ∈ Icc a b) (hzU : (⟨E, η⟩ : ℂ) ∈ U) => hPL ν₀ hν0 hν1 J hJp ε₂ Λ n hΛ c hc hdeg M hM hMJ
      E η hE hη0 hη1 U 𝒢 hzU sJ sb t hsJ2 hJs hJb hb1 hb1η (hJa.trans h1) htb (Ht t ω) (Ht₀ ω) hok1 hrange
    have e : ∀ ζ, gf ζ t ω = selF c t ζ (Ht t ω) := fun ζ => clampSel_eq h1 htb ω
    have hZ₁ := hok1.2.2 _ hU₁
    refine ⟨upsilonCont_pos hR0 (by linarith) hpos, upsilonCont_le (by linarith) hJ0 hhJ0 (hhJa.trans hht.1) hapos hht.1,
      fun ζ hζ => ?_, fun hup => ?_, fun hne => ?_, fun hreal => ?_⟩
    · simp only [e]
      rcases hζ with rfl | rfl
      · exact hP E₁ hE₁ hU₁
      · exact hP E₂ hE₂ hU₂
    · have hl : l = false := by
        cases l
        · rfl
        · exact absurd hup (by decide)
      subst hl
      simp only [e]
      exact (hZ₁.2 _ hU₂).2
    · have hl : l = true := by
        cases l
        · exact absurd rfl hne
        · rfl
      subst hl
      simp only [e]
      have hp := (hZ₁.2 _ hU₂).1
      rw [mscLowF_eq hη0] at hp
      exact hp
    · obtain ⟨h0, hE, -, hl⟩ := hreal
      have hl' : l = true := by
        cases l
        · exact absurd hl (by decide)
        · rfl
      subst hl' hE
      simp only [e]
      obtain ⟨hrel, hrms⟩ := hZ₁.1.2.2.2.2.2.2.2 h0
      refine ⟨hrel, fun Q hQ => ?_⟩
      rw [vStarPair_conj]
      exact rmsDeviation_le (hrms Q hQ)
  obtain ⟨hcl2, h𝒮⟩ := hmain
  have eG : ∀ t ω, G₂ t ω = if (!l) = true then shiftedResolvent (Ht t ω) S t ζ₂ (gf ζ₂ t ω)
      else (shiftedResolvent (Ht t ω) S t ζ₂ (gf ζ₂ t ω))ᴴ := fun t ω =>
    sideRes_ite (hHerm t ω) S t l ζ₂ _
  refine ⟨fun ω t h1 h2 => ?_, fun 𝒮 Φ hΦ I hI A hA => ?_⟩
  · have h := hcl2 t ω ⟨h1, h2⟩
    rw [eG t ω]
    exact ⟨h.1, fun h0 hE hl => h.2 ⟨h0, hE, rfl, by rw [hl]; rfl⟩⟩
  obtain ⟨hY, hC, hR, -⟩ := h𝒮 𝒮
  rcases hΦ with rfl | ⟨hl, rfl⟩ | ⟨h0, hE, hl, rfl⟩
  · refine hY I (groupIncrement_congr (fun ι t ω _ _ => ?_) (fun t ω _ _ => ?_) hI) A hA
    · rw [linMap_noise, eG t ω]
      rfl
    · simp only [linMap_drift]
      rw [← Finset.smul_sum, eG t ω]
      rfl
  · subst hl
    refine hC (by decide) I (groupIncrement_congr (fun ι t ω _ _ => ?_) (fun t ω _ _ => ?_) hI) A hA
    · rw [eG t ω]
      rfl
    · rw [eG t ω]
      rfl
  · subst hl
    refine hR ⟨h0, hE, rfl, rfl⟩ I (groupIncrement_congr (fun ι t ω _ _ => ?_) (fun t ω _ _ => ?_) hI) A hA
    · rw [eG t ω]
      rfl
    · rw [eG t ω]
      rfl

end QD.FContinuation
