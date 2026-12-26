module

public import QD.Lib.BranchRegularity.ClosedBounds

/-!
# Persistence: the tests of the two systems are closed to the right

Proposition 8.11, Definition 8.10 ("The test maxima are continuous between the finitely many
changes of data and tests"). Along times `s_k → s` at which the discrete data of the tests are those at `s` (the doubling interval
of the boxes for the continuation, the largest order `q_max` with jumps; both hold just after `s`,
`QD.Lib.BranchRegularity.eventually_doublingStart_eq`, `QD.Lib.BranchRegularity.eventually_qmax_eq`), the thresholds and the denominators are continuous in
the time, so the tests at the times `s_k` pass to the limit (`QD.Lib.BranchRegularity.orbitalTestsAt_of_tendsto`).
(Moved from the proof of Proposition 8.11.)
-/

public section

open Filter Topology
open scoped Matrix

namespace QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The length `h_d` of a family is continuous in `h > 0`. -/
lemma continuousAt_familyLength {C a J hJ h : ℝ} (hh : 0 < h) :
    ContinuousAt (fun u => M3.familyLength C a J u hJ) h := by
  unfold M3.familyLength
  refine continuousAt_id.mul (continuousAt_const.max (continuousAt_const.mul ?_))
  exact (continuousAt_const.div continuousAt_id hh.ne').rpow_const (Or.inr (by norm_num))

lemma familyLength_pos {C a J hJ h : ℝ} (hC : 0 < C) (hh : 0 < h) : 0 < M3.familyLength C a J h hJ :=
  mul_pos hh (hC.trans_le (le_max_left _ _))

/-- A family's denominators along `h_k → h`. -/
lemma tendsto_familyDenominators {C a J hJ h : ℝ} {hk : ℕ → ℝ} (hC : 0 < C) (hh : 0 < h) (hhk : Tendsto hk atTop (𝓝 h))
    (j : ℕ) : Tendsto (fun k => M3.familyDenominators (M3.familyLength C a J (hk k) hJ) j) atTop
      (𝓝 (M3.familyDenominators (M3.familyLength C a J h hJ) j)) ∧
      M3.familyDenominators (M3.familyLength C a J h hJ) j ≠ 0 := by
  unfold M3.familyDenominators
  exact ⟨(((continuousAt_familyLength hh).tendsto.comp hhk).pow j), pow_ne_zero _ (familyLength_pos hC hh).ne'⟩

variable {θ : ℝ} {S : Matrix Λ Λ ℝ} {g₀ : Λ → ℂ} {G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
  {Gk G₀k : ℕ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀k : ℕ → Λ → ℂ} {η s : ℝ} {sk : ℕ → ℝ}

/-- **The tests for the continuation are closed** along times at which the doubling interval of the boxes is that of the limit. -/
theorem continuationTests_of_tendsto {n : ℕ} {J sIn sFin : ℝ} {qstar : ℕ} {Cd : ℝ} {further : List (ℕ × ℝ)}
    (hCd : 0 < Cd) (hfur : ∀ F ∈ further, 0 < F.2) (hpos : 0 < 1 - s + η) (hs : Tendsto sk atTop (𝓝 s))
    (hbox : ∀ᶠ k in atTop,
      M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - sk k) η) =
        M4.doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - s) η))
    (hg₀ : Tendsto g₀k atTop (𝓝 g₀)) (hG₀ : Tendsto G₀k atTop (𝓝 G₀)) (hG : Tendsto Gk atTop (𝓝 G))
    (hT : ∀ k, M4.ContinuationTests θ S (g₀k k) (G₀k k) (Gk k) n J η (sk k) sIn sFin qstar Cd further) :
    M4.ContinuationTests θ S g₀ G₀ G n J η s sIn sFin qstar Cd further := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbox
  have hsN : Tendsto (fun k => sk (k + N)) atTop (𝓝 s) := hs.comp (tendsto_add_atTop_nat N)
  have hGN : Tendsto (fun k => Gk (k + N)) atTop (𝓝 G) := hG.comp (tendsto_add_atTop_nat N)
  have hg₀N : Tendsto (fun k => g₀k (k + N)) atTop (𝓝 g₀) := hg₀.comp (tendsto_add_atTop_nat N)
  have hG₀N : Tendsto (fun k => G₀k (k + N)) atTop (𝓝 G₀) := hG₀.comp (tendsto_add_atTop_nat N)
  set hJ := heightLength (1 - timeOf J) η
  have hh0 := heightLength_pos hpos
  have hh : Tendsto (fun k => heightLength (1 - sk (k + N)) η) atTop (𝓝 (heightLength (1 - s) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hsN
  unfold M4.ContinuationTests at hT ⊢
  refine orbitalTestsAt_of_tendsto hg₀N hG₀N (by norm_num) hGN hh (𝒯k := fun k =>
      M4.continuationTested J (heightLength (1 - sk (k + N)) η) hJ qstar Cd further)
      (bk := fun k => M4.bCont J (heightLength (1 - sk (k + N)) η))
      (fk := fun k => M4.fCont (heightLength (1 - sk (k + N)) η))
      (wk := fun k U => M4.wCont (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - sk (k + N)) η) hJ) U)
      ?_ ?_ ?_ ?_ fun k => ?_
  · unfold M4.bCont
    exact tendsto_const_nhds.mul (hh.rpow_const (Or.inl hh0.ne'))
  · unfold M4.fCont
    exact hh.rpow_const (Or.inl hh0.ne')
  · intro Uk U hU
    unfold M4.wCont
    exact ((continuousAt_familyLength hh0).tendsto.comp hh).mul (hU.pow 2)
  · rintro ⟨γ, κ⟩ (⟨rfl, hκ⟩ | ⟨F, hF, rfl, hκ⟩)
    · obtain ⟨h1, h2⟩ := tendsto_familyDenominators (a := M3.baseLengthExp) (J := J) (hJ := hJ) hCd hh0 hh
        (multiIndexAbs κ)
      exact ⟨fun k => M3.familyDenominators (M3.familyLength Cd M3.baseLengthExp J (heightLength (1 - sk (k + N)) η) hJ),
        fun k => Or.inl ⟨rfl, hκ⟩, h1, h2⟩
    · obtain ⟨h1, h2⟩ := tendsto_familyDenominators (a := M3.furtherLengthExp) (J := J) (hJ := hJ) (hfur F hF) hh0 hh
        (multiIndexAbs κ)
      exact ⟨fun k => M3.familyDenominators (M3.familyLength F.2 M3.furtherLengthExp J
        (heightLength (1 - sk (k + N)) η) hJ), fun k => Or.inr ⟨F, hF, rfl, hκ⟩, h1, h2⟩
  · have := hT (k + N)
    rwa [hN (k + N) (Nat.le_add_left N k)] at this

/-- **The tests with jumps are closed** along times at which the largest order is that of the limit. -/
theorem jumpTests_of_tendsto {L : ℝ} {qpol qstar q : ℕ} {qk : ℕ → ℕ} (hqpol : 0 < qpol) (hL : 0 < L) (hs1 : s < 1)
    (hη : 0 ≤ η) (hs : Tendsto sk atTop (𝓝 s)) (hq : ∀ᶠ k in atTop, qk k = q) (hG : Tendsto Gk atTop (𝓝 G))
    (hg₀ : Tendsto g₀k atTop (𝓝 g₀)) (hG₀ : Tendsto G₀k atTop (𝓝 G₀))
    (hT : ∀ k, M4.JumpTests θ S (g₀k k) (G₀k k) (Gk k) L η (sk k) qpol qstar (qk k)) :
    M4.JumpTests θ S g₀ G₀ G L η s qpol qstar q := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hq
  have hsN : Tendsto (fun k => sk (k + N)) atTop (𝓝 s) := hs.comp (tendsto_add_atTop_nat N)
  have hGN : Tendsto (fun k => Gk (k + N)) atTop (𝓝 G) := hG.comp (tendsto_add_atTop_nat N)
  have hg₀N : Tendsto (fun k => g₀k (k + N)) atTop (𝓝 g₀) := hg₀.comp (tendsto_add_atTop_nat N)
  have hG₀N : Tendsto (fun k => G₀k (k + N)) atTop (𝓝 G₀) := hG₀.comp (tendsto_add_atTop_nat N)
  have hpos : 0 < 1 - s + η := by linarith
  have h0 : 0 < 1 - s + 0 := by linarith
  have hh : Tendsto (fun k => heightLength (1 - sk (k + N)) η) atTop (𝓝 (heightLength (1 - s) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hsN
  have hht : Tendsto (fun k => heightLength (1 - sk (k + N)) 0) atTop (𝓝 (heightLength (1 - s) 0)) :=
    (continuousAt_heightLength h0).tendsto.comp hsN
  unfold M4.JumpTests at hT ⊢
  refine orbitalTestsAt_of_tendsto hg₀N hG₀N hqpol hGN hh (𝒯k := fun k =>
      M4.jumpTested L (heightLength (1 - sk (k + N)) 0) qstar q) (bk := fun _ => M4.bJump L)
      (fk := fun _ => M4.fJump L) (wk := fun k _ => M4.wJump L (heightLength (1 - sk (k + N)) η)) tendsto_const_nhds tendsto_const_nhds ?_ ?_
      fun k => ?_
  · intro Uk U _
    unfold M4.wJump
    exact tendsto_const_nhds.mul (hh.pow 2)
  · rintro ⟨γ, κ⟩ ⟨rfl, hκ⟩
    exact ⟨fun k => M3.jumpDenominators L (heightLength (1 - sk (k + N)) 0) qstar, fun k => ⟨rfl, hκ⟩,
      (continuousAt_jumpDenominators qstar _).tendsto.comp hht,
      (jumpDenominators_pos hL (heightLength_pos h0) qstar _).ne'⟩
  · have := hT (k + N)
    rwa [hN (k + N) (Nat.le_add_left N k)] at this

end QD.Lib.BranchRegularity
