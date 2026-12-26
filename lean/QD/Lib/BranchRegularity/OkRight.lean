module

public import QD.Lib.BranchRegularity.RightClosed

/-!
# Persistence: the bounds of the exit time are closed to the right

Proposition 8.11, Definition 8.10. `QD.Lib.BranchRegularity.okAt` is the predicate `ok` of the statement
at one path: the branch, (8.3) (with (8.4) for the continuation), the conditions of the evolution with `ε₂` (with
(8.10) for the continuation, (8.11) with jumps) and the tests with `θ = 1`. If it holds along times `u_k ↓ t` and the input is
right-continuous at `t`, it holds at `t`, except where the premise of (8.11) switches (`t` is then put in the countable set of
times where the exit is read directly, `QD.Persist.setExit`).
(Moved from the proof of Proposition 8.11.)
-/

@[expose] public section

open Filter Topology
open scoped Matrix NNReal ComplexConjugate

namespace QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The predicate `ok` of `QD.Persist.Stmt` at one path. -/
def okAt (cont : Bool) (n : ℕ) (L R ε₂ η : ℝ) (m z : ℂ) (S : Matrix Λ Λ ℝ) (J : ℝ) (sIn sFin : ℝ≥0) (qpol qstar : ℕ)
    (Cd : ℝ) (further : List (ℕ × ℝ)) (qmax : ℝ≥0 → ℕ) (g₀ : Λ → ℂ) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Λ → ℂ) (t : ℝ) : Prop :=
  M4.IsStabilityBranch (H' t.toNNReal) S t z (g t.toNNReal) ∧
    M4.BasicBounds n L R (heightLength (1 - t) η) G₀ (shiftedResolvent (H' t.toNNReal) S (t.toNNReal : ℝ) z (g t.toNNReal)) ∧
    (cont = true → M4.OffDiagonalBound R (H' t.toNNReal)) ∧
    M4.EvolutionCore S t η m n R ε₂ (shiftedResolvent (H' t.toNNReal) S (t.toNNReal : ℝ) z (g t.toNNReal)) (g t.toNNReal) ∧
    (cont = true → M4.MomentHyp S t η m (shiftedResolvent (H' t.toNNReal) S (t.toNNReal : ℝ) z (g t.toNNReal))) ∧
    (cont = false → M4.JumpWeightedHyp S L t η qstar g₀
      (shiftedResolvent (H' t.toNNReal) S (t.toNNReal : ℝ) z (g t.toNNReal))) ∧
    (if cont then M4.ContinuationTests 1 S g₀ G₀ (shiftedResolvent (H' t.toNNReal) S (t.toNNReal : ℝ) z (g t.toNNReal)) n J η
        (t.toNNReal : ℝ) sIn sFin qstar Cd further
      else M4.JumpTests 1 S g₀ G₀ (shiftedResolvent (H' t.toNNReal) S (t.toNNReal : ℝ) z (g t.toNNReal)) L η
        (t.toNNReal : ℝ) qpol qstar (qmax t.toNNReal))

/-- **`ok` is closed to the right.** -/
theorem okAt_of_tendsto (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {cont : Bool} {n : ℕ} {L R ε₂ E η δ J : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ} {g₀ : Λ → ℂ} {G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {H' : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Λ → ℂ}
    (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ)
    (hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2)
    (hjump : cont = false → 0 < L ∧ 0 < qpol ∧ sFin < 1 ∧ ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card)
    {t : ℝ≥0} (hin : sIn ≤ t) (ht1 : (t : ℝ) ≤ 1) (htη : η = 0 → (t : ℝ) < 1) (htFin : t ≤ sFin)
    (hO11 : cont = false → heightLength (1 - t) 0 ≤ heightLength (1 - t) η * L ^ (1 / 10 ^ 8 : ℝ) →
      heightLength (1 - t) 0 < heightLength (1 - t) η * L ^ (1 / 10 ^ 8 : ℝ))
    {u : ℕ → ℝ≥0} (hu : Tendsto u atTop (𝓝[>] t)) (hu1 : ∀ k, (u k : ℝ) ≤ 1)
    (hH : Tendsto H' (𝓝[>] t) (𝓝 (H' t))) (hHerm : (H' t).IsHermitian)
    (hg : (∃ g', M4.IsStabilityBranch (H' t) (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch (H' t) (walkMatrix c Λ) t ⟨E, η⟩ (g t))
    (hok : ∀ k, okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) J
      sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g (u k)) :
    okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E) ⟨E, η⟩ (walkMatrix c Λ) J
      sIn sFin qpol qstar Cd further qmax g₀ G₀ H' g t := by
  set S := walkMatrix c Λ
  set m : ℂ := if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E with hmdef
  simp only [okAt, Real.toNNReal_coe] at hok ⊢
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hu' : Tendsto (fun k => (u k : ℝ)) atTop (𝓝 (t : ℝ)) :=
    (NNReal.continuous_coe.tendsto t).comp (tendsto_nhdsWithin_iff.1 hu).1
  have hu'' : Tendsto (fun k => (u k : ℝ)) atTop (𝓝[>] (t : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨hu', ?_⟩
    filter_upwards [(tendsto_nhdsWithin_iff.1 hu).2] with k hk
    exact NNReal.coe_lt_coe.2 hk
  have hHu : Tendsto (fun k => H' (u k)) atTop (𝓝 (H' t)) := hH.comp hu
  have hpos : 0 < 1 - (t : ℝ) + η := by
    rcases hη.eq_or_lt with h0 | h0
    · rw [← h0]; linarith [htη h0.symm]
    · linarith
  have hm : η = 0 → m = mscBoundary E := fun h0 => ite_eq_right (by rw [h0]; exact lt_irrefl 0)
  have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith
  obtain ⟨hK, hK'⟩ := continuousAt_walkKernels (Λ := Λ) hc' hdeg hη hE hlam' t.2 ht1 htη
  -- the branch at `t` and a converging subsequence
  obtain ⟨hbr, φ, hφ, hgφ, hGφ⟩ := branch_limit_eq hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hm hu'
    (fun k => ⟨(u k).2, hu1 k⟩) htη hHu hHerm hg (fun k => (hok k).1) (fun k => (hok k).2.2.2.1)
  have hqφ : Tendsto (fun k => (u (φ k) : ℝ)) atTop (𝓝 (t : ℝ)) := hu'.comp hφ.tendsto_atTop
  have hqφ' : Tendsto (fun k => (u (φ k) : ℝ)) atTop (𝓝[>] (t : ℝ)) := hu''.comp hφ.tendsto_atTop
  have hh : Tendsto (fun k => heightLength (1 - (u (φ k) : ℝ)) η) atTop (𝓝 (heightLength (1 - t) η)) :=
    (continuousAt_heightLength hpos).tendsto.comp hqφ
  refine ⟨hbr, basicBounds_of_tendsto hh tendsto_const_nhds hGφ fun k => (hok (φ k)).2.1, fun hct =>
    offDiagonalBound_of_tendsto (hHu.comp hφ.tendsto_atTop) fun k => (hok (φ k)).2.2.1 hct,
    evolutionCore_of_tendsto hqφ hGφ hgφ hpos hK hK' fun k => (hok (φ k)).2.2.2.1, fun hct =>
    momentHyp_of_tendsto hqφ hGφ hpos hK' fun k => (hok (φ k)).2.2.2.2.1 hct, fun hcf => ?_, ?_⟩
  · obtain ⟨hL, -, hsFin, -⟩ := hjump hcf
    have ht1' : (t : ℝ) < 1 := lt_of_le_of_lt (NNReal.coe_le_coe.2 htFin) hsFin
    refine jumpWeightedHyp_of_tendsto tendsto_const_nhds hL ht1' hη hqφ hGφ (fun hp => ?_) fun k => (hok (φ k)).2.2.2.2.2.1 hcf
    exact (eventually_premise_of_lt ht1' hpos hqφ (hO11 hcf hp)).mono fun k hk => hk
  · cases cont with
    | true =>
      obtain ⟨hCd, hfur⟩ := hcont rfl
      have hT := fun k => (hok (φ k)).2.2.2.2.2.2
      simp only [ite_true] at hT ⊢
      refine continuationTests_of_tendsto hCd hfur hpos hqφ ?_ tendsto_const_nhds tendsto_const_nhds hGφ hT
      exact hqφ'.eventually (eventually_doublingStart_eq (NNReal.coe_le_coe.2 hin) hpos)
    | false =>
      obtain ⟨hL, hqpol, hsFin, hqmax⟩ := hjump rfl
      have ht1' : (t : ℝ) < 1 := lt_of_le_of_lt (NNReal.coe_le_coe.2 htFin) hsFin
      have hT := fun k => (hok (φ k)).2.2.2.2.2.2
      simp only [Bool.false_eq_true, ite_false] at hT ⊢
      refine jumpTests_of_tendsto hqpol hL ht1' hη hqφ ?_ hGφ tendsto_const_nhds tendsto_const_nhds hT
      exact (hu.comp hφ.tendsto_atTop).eventually (eventually_qmax_eq hqmax t)

end QD.Lib.BranchRegularity
