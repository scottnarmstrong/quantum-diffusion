module

public import QD.Statements.M3.Increments
public import QD.Proofs.FContinuation.APieces
public import QD.Proofs.FContinuation.Clamp
public import QD.Proofs.FContinuation.Step1
public import QD.Proofs.FContinuation.Ok

/-!
# Proposition 11.5, Step 1: the block change on one doubling interval (part (a))

proof of Proposition 11.5: "Take `w = J^{0.00005}` ... The change of a block is at most `C R^{200} ῡ (1 + √(w/M))`,
giving (a)." On one doubling interval `[s_a, s_b]`, with the stop `τ ≥ s_a` and the input `Ht` of `exists_intervalStop_ok` (the
conditions `okFC` and range one up to `τ`), Proposition 7.1 is applied with `s_in = s_a`, `s' = s_b`, `h₀ = h_a`, the trace
field
`clampSel` of the selected branch, `υ` the parameter of the base family ((8.7) through Proposition 8.8,
`fourthPowerHyp_of_orbital`) and `υ_* = ῡ` deterministic ((7.15), `upsilonCont_le`). Its block-change clause bounds the
probability, given `ℱ_{s_a}`, that a block of the selected resolvent changes by more than `C R^{200} ῡ (1 + √(w/M))`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.FContinuation

open QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The block change on one doubling interval.** -/
theorem blockChange (hInc : QD.Increments.Stmt) (hob : QD.Orbitalbounds.Stmt) (hstab : QD.Stability.Stmt)
    {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2)
    (qStar : ℕ) (hq : 1 ≤ qStar) (Cd : ℝ) (hCd : 1 ≤ Cd) (further : List (ℕ × ℝ))
    (hfur : ∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2) :
    ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 0 < ε₂₀ ∧
    ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 → ∀ J : ℝ, L₀ ≤ J → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n → IsBox Λ →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M → (M : ℝ) ≤ J ^ ν₀ →
    ∀ E η : ℝ, E ∈ Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ δ : ℝ, 0 < δ → 2 * ε₂ < δ → 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ →
    ∀ (U : List ℂ) (𝒢 : Finpartition Λ), (⟨E, η⟩ : ℂ) ∈ U →
    ∀ sJ sa sb : ℝ≥0, 1 / 2 ≤ (sJ : ℝ) → timeOf J ≤ sJ → sJ < sb → sJ ≤ sa → sa ≤ sb → (sb : ℝ) ≤ 1 →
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
    ∀ w : ℝ, 1 ≤ w → ∀ x y : Λ, ∀ A : Set Ω, MeasurableSet[ℱ sa] A →
      P (A ∩ {ω | ∃ t₁ t₂ : ℝ≥0, sa ≤ t₁ ∧ t₁ ≤ t₂ ∧ t₂ ≤ min (τ ω) sb ∧
          C * (J ^ ν₀) ^ 200 * ((J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) *
              heightLength (1 - (sa : ℝ)) η ^ (-(1 / 2 : ℝ))) * (1 + √(w / M)) <
            matOpNorm (block (selR c t₂ ⟨E, η⟩ (Ht t₂ ω) - selR c t₁ ⟨E, η⟩ (Ht t₁ ω)) x y)}) ≤
        ENNReal.ofReal (C * Real.exp (C * M - c' * w)) * P A := by
  obtain ⟨C, c', L₀, ε₂₀, hC, hc', hL₀, hε₂₀, hI⟩ := hInc cstar hc0 hc1 a b ha hab hb
  obtain ⟨L₀o, hO⟩ := fourthPowerHyp_of_orbital hob hc0 hc1 ha hab hb qStar Cd further
  obtain ⟨J₁, -, hU1⟩ := upsilonBar_le_one (Cd := Cd) (by linarith)
  refine ⟨C, c', max L₀ (max L₀o J₁), ε₂₀, hC, hc', hε₂₀, fun ν₀ hν0 hν1 J hJ ε₂ hε0 hε Λ n hΛ hbox c hc hdeg M hM hMJ E η hE hη0
    hη1 δ hδ hεδ hlam U 𝒢 hzU sJ sa sb hsJ2 hJs hJb hJa hab' hb1 hb1η hhh hhJ0 hhJa hhalf Ω mΩ P ℱ W hW τ hτ hτa
    Ht Ht₀ hHm hHc hform hok w hw x y A hA => ?_⟩
  have hJL : L₀ ≤ J := (le_max_left _ _).trans hJ
  have hJo : L₀o ≤ J := (le_max_left _ _).trans ((le_max_right _ _).trans hJ)
  have hJ₁ : J₁ ≤ J := (le_max_right _ _).trans ((le_max_right _ _).trans hJ)
  have hν1' : ν₀ ≤ 10 ^ (-16 : ℝ) := by rw [ten_rpow_neg_sixteen]; exact hν1
  have hJ1 : 1 ≤ J := by linarith
  have hJ0 : 0 < J := by linarith
  have hR0 : 0 < J ^ ν₀ := Real.rpow_pos_of_pos hJ0 _
  have hM0 : 0 < M := hM
  set ha0 : ℝ := heightLength (1 - (sa : ℝ)) η with hha0
  set ub : ℝ := (J ^ ν₀) ^ 2 * √(max Cd (J ^ M3.baseLengthExp)) * ha0 ^ (-(1 / 2 : ℝ)) with hub
  have hapos : 0 < ha0 := by linarith
  have hub0 : 0 < ub := by
    have h1 : 0 < √(max Cd (J ^ M3.baseLengthExp)) := Real.sqrt_pos.2 (lt_max_of_lt_left (by linarith))
    have h2 : 0 < ha0 ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hapos _
    positivity
  have hE2 : E ^ 2 ≤ 4 := by nlinarith [hE.1, hE.2]
  -- the parameter of the base family and the trace field
  let υ : ℝ≥0 → Ω → ℝ := fun t _ => M4.upsilonCont (J ^ ν₀)
    (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - (t : ℝ)) η) (heightLength (1 - timeOf J) η))
    (heightLength (1 - (t : ℝ)) η)
  let gf : ℂ → ℝ≥0 → Ω → Λ → ℂ := fun ζ => clampSel c sa sb ζ Ht
  have hHerm : ∀ t ω, (Ht t ω).IsHermitian := fun t ω =>
    isHermitian_of_formula (hok ω sa le_rfl (hτa ω)).1.1 (hform t ω)
  have hsel : ∀ t ω, sa ≤ t → t ≤ sb → gf ⟨E, η⟩ t ω = selF c t ⟨E, η⟩ (Ht t ω) := fun t ω h1 h2 =>
    clampSel_eq h1 h2 ω
  -- the conditions at a time of the stopped interval
  have hokZ : ∀ ω t, sa ≤ t → t ≤ τ ω →
      okZ c n J (J ^ ν₀) ε₂ η 𝒢 sJ sb qStar Cd further t ⟨E, η⟩ (Ht t ω) (Ht₀ ω) ∧
        okPair c (cellAverage 𝒢) η ε₂ t ⟨E, η⟩ ⟨E, η⟩ (Ht t ω) := fun ω t h1 h2 =>
    ⟨((hok ω t h1 h2).1.2.2 _ hzU).1, ((hok ω t h1 h2).1.2.2 _ hzU).2 _ hzU⟩
  have hmem : ∀ ζ ∈ ({(⟨E, η⟩ : ℂ), ⟨E, η⟩} : Set ℂ), ζ = ⟨E, η⟩ := by
    intro ζ hζ
    rcases hζ with h | h
    · exact h
    · exact h
  have hmain := hI ν₀ hν0 hν1 J hJL ε₂ hε0 hε n Λ hΛ c hc hdeg M hM E E η hE hE hη0 hη1 true true (fun h => h) 𝒢
    sa sb ha0 hab' hb1 hb1η hhh Ω mΩ P ℱ W hW τ hτ hτa Ht gf υ (fun _ => ub)
  have hgf : ∀ ζ ∈ ({(⟨E, η⟩ : ℂ), ⟨E, η⟩} : Set ℂ), StronglyAdapted ℱ (gf ζ) ∧
      ∀ ω, ContinuousOn (fun t => gf ζ t ω) (Icc sa (min (τ ω) sb)) := by
    intro ζ hζ
    obtain rfl := hmem ζ hζ
    refine ⟨stronglyAdapted_clampSel hstab hc0 hc1 hbox hc hdeg hM0 hab' hb1 hHm fun t ω _ => hHerm t ω, fun ω => ?_⟩
    exact continuousOn_clampSel hstab hc0 hc1 hbox hc hdeg hM0 hR0 hη0 hE2 hδ hlam hεδ (n := n) (min_le_right _ _) hb1
      hb1η (hHc ω) (fun t _ => hHerm t ω)
      (fun t ht => (hokZ ω t ht.1 (ht.2.trans (min_le_left _ _))).1.2.2.1)
      (fun t ht => (hokZ ω t ht.1 (ht.2.trans (min_le_left _ _))).1.2.2.2.2.2.1)
  have hbd : ∀ _ω : Ω, 0 < ub ∧ ub ≤ 1 := fun _ => ⟨hub0, hU1 J hJ₁ ν₀ hν0 hν1' ha0 hhalf⟩
  refine le_trans (measure_mono ?_) (((hmain (hHm sa le_rfl) (fun ω => hHerm sa ω) (fun t ω _ => hform t ω) hgf
    measurable_const hbd (fun t ω hl => ?_) w hw).2 ∅).2.2.2 ⟨E, η⟩ (Or.inl rfl) x y A hA)
  · rintro ω ⟨hωA, t₁, t₂, h1, h2, h3, h4⟩
    refine ⟨hωA, t₁, t₂, h1, h2, h3, ?_⟩
    have htb : t₂ ≤ sb := h3.trans (min_le_right _ _)
    have e1 := hsel t₁ ω h1 (h2.trans htb)
    have e2 := hsel t₂ ω (h1.trans h2) htb
    change _ < matOpNorm (block (shiftedResolvent (Ht t₂ ω) (walkMatrix c Λ) t₂ ⟨E, η⟩ (gf ⟨E, η⟩ t₂ ω) -
      shiftedResolvent (Ht t₁ ω) (walkMatrix c Λ) t₁ ⟨E, η⟩ (gf ⟨E, η⟩ t₁ ω)) x y)
    rw [e1, e2]
    exact h4
  · obtain ⟨h1, h2⟩ := hl
    have htτ : t ≤ τ ω := h2.trans (min_le_left _ _)
    have htb : t ≤ sb := h2.trans (min_le_right _ _)
    obtain ⟨⟨⟨g₀, hb₀⟩, -, ⟨g, hbt⟩, hBB, hOD, hEv, hT, -⟩, hpair⟩ := hokZ ω t h1 htτ
    have hH₀ : (Ht₀ ω).IsHermitian := (hok ω t h1 htτ).1.2.1
    have hrange : IsRangeOne (Ht t ω) := (hok ω t h1 htτ).2
    have hht := hhh t h1 htb
    have hpos : 0 < heightLength (1 - (t : ℝ)) η := hapos.trans_le hht.1
    have e := hsel t ω h1 htb
    have hsJt : (sJ : ℝ) ≤ t := NNReal.coe_le_coe.2 (hJa.trans h1)
    have hp1 := hpair.1
    rw [mscLowF_eq hη0] at hp1
    refine ⟨upsilonCont_pos hR0 (by linarith) hpos,
      upsilonCont_le (by linarith) hJ0 hhJ0 (hhJa.trans hht.1) hapos hht.1, fun ζ hζ => ?_, fun _ => ?_,
      fun h => absurd rfl h, fun h => absurd h.2.2.2 (by decide)⟩
    · obtain rfl := hmem ζ hζ
      have h4 : M3.FourthPowerHyp (υ t ω) (heightLength (1 - (t : ℝ)) η) (selR c t ⟨E, η⟩ (Ht t ω)) :=
        hO ν₀ hν0 hν1 J hJo n Λ hΛ c hc hdeg M hM hMJ E η hE hη0 hη1 sJ sb t hsJ2 hJs (NNReal.coe_lt_coe.2 hJb)
          hb1 hb1η hsJt (NNReal.coe_le_coe.2 htb) (Ht₀ ω) (Ht t ω) (selF c sJ ⟨E, η⟩ (Ht₀ ω))
          (selF c t ⟨E, η⟩ (Ht t ω)) hH₀ (hHerm t ω) (branchSel_spec ⟨g₀, hb₀⟩) (branchSel_spec ⟨g, hbt⟩) hrange hq hCd
          hfur hBB hOD hT
      have h5 : M3.DataBounds (walkMatrix c Λ) t η (mscF ⟨E, η⟩) n J (J ^ ν₀) ε₂ (selR c t ⟨E, η⟩ (Ht t ω))
          (selF c t ⟨E, η⟩ (Ht t ω)) := dataBounds_of hBB hEv
      dsimp only
      rw [e]
      exact ⟨branchSel_spec ⟨g, hbt⟩, h4, h5, hp1⟩
    · dsimp only
      rw [e]
      exact hpair.2

end QD.FContinuation
