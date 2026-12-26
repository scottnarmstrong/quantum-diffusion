module

public import QD.Lib.BranchMeasurable
public import QD.Lib.BranchRegularity.PathRight
public import QD.Proofs.Persist.Stopping

/-!
# Persistence: the exit time is almost surely a stopping time of the right-continuous filtration

Proposition 8.11, Definition 8.10 ("Testing for strict violations at rational times on these
intervals and separately at their endpoints gives a stopping time in the right-continuous filtration"). The exit time read on
the countable set `D` of the rational times, `s_in`, `s_fin` and the time where the premise of (8.11) is an equality is a
stopping time of `ℱ.rightCont` (`QD.Persist.isStoppingTime_setExit`, the failure sets being measurable,
`QD.Lib.BranchMeasurable.measurableSet_not_okAt`); on the paths where the Brownian motions are continuous the input is right-continuous
(`QD.Persist.tendsto_input_right`), the bounds are closed to the right off `D` (`QD.Persist.okAt_of_tendsto`), and it is the
exit time (`QD.Persist.setExit_eq`).
-/

@[expose] public section

open Filter Topology MeasureTheory
open scoped Matrix NNReal

namespace QD.Persist

open QD.Lib.BranchRegularity QD.Lib.BranchMeasurable

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The times at which the exit is read: the rationals, `s_in`, `s_fin`, and the time where the premise of (8.11) is an
equality. -/
def exitTimes (sIn sFin : ℝ≥0) (L η : ℝ) : Set ℝ≥0 :=
  {q | ∃ r : ℚ, (q : ℝ) = r} ∪ {sIn, sFin} ∪
    {q | (q : ℝ) < 1 ∧ heightLength (1 - q) 0 = heightLength (1 - q) η * L ^ (1 / 10 ^ 8 : ℝ)}

lemma exitTimes_countable {sIn sFin : ℝ≥0} {L η : ℝ} (hη : 0 ≤ η) (hL : 1 < L) : (exitTimes sIn sFin L η).Countable := by
  refine ((((Set.countable_range fun r : ℚ => (r : ℝ).toNNReal).mono ?_).union ((Set.countable_singleton _).insert _))).union ?_
  · rintro q ⟨r, hr⟩
    exact ⟨r, show ((r : ℝ)).toNNReal = q by rw [← hr, Real.toNNReal_coe]⟩
  · refine Set.Subsingleton.countable fun a ha b hb => ?_
    exact NNReal.coe_injective (subsingleton_premise_eq hη hL ha hb)

lemma exists_rat_seq {t : ℝ≥0} {ub : ℝ} (ht : (t : ℝ) < ub) :
    ∃ u : ℕ → ℝ≥0, (∀ k, ∃ r : ℚ, (u k : ℝ) = r) ∧ (∀ k, t < u k ∧ (u k : ℝ) < ub) ∧
      Tendsto u atTop (𝓝[>] t) := by
  have hk : ∀ k : ℕ, ∃ r : ℚ, (t : ℝ) < r ∧ (r : ℝ) < t + (ub - t) * (1 / ((k : ℝ) + 1)) := fun k =>
    exists_rat_btwn (lt_add_of_pos_right _ (mul_pos (sub_pos.2 ht) (by positivity)))
  choose r hr using hk
  have hr0 : ∀ k, 0 ≤ (r k : ℝ) := fun k => t.2.trans (hr k).1.le
  have hlt : ∀ k, t < (r k : ℝ).toNNReal := fun k => by
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (hr0 k)]; exact (hr k).1
  refine ⟨fun k => (r k : ℝ).toNNReal, fun k => ⟨r k, Real.coe_toNNReal _ (hr0 k)⟩, fun k => ⟨hlt k, ?_⟩, ?_⟩
  · rw [Real.coe_toNNReal _ (hr0 k)]
    have h1 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [k.cast_nonneg (α := ℝ)]
    have : (ub - t) * (1 / ((k : ℝ) + 1)) ≤ ub - t := mul_le_of_le_one_right (sub_pos.2 ht).le h1
    linarith [(hr k).2]
  · refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩
    refine NNReal.tendsto_coe.1 ?_
    have hup : Tendsto (fun k : ℕ => (t : ℝ) + (ub - t) * (1 / ((k : ℝ) + 1))) atTop (𝓝 (t : ℝ)) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ub - t)).const_add (t : ℝ)
      rwa [mul_zero, add_zero] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup (fun k => ?_) fun k => ?_
    · simp only [Real.coe_toNNReal _ (hr0 k)]; exact (hr k).1.le
    · simp only [Real.coe_toNNReal _ (hr0 k)]; exact (hr k).2.le

/-- **The exit time is almost surely a stopping time of `ℱ.rightCont`.** -/
theorem exists_isStoppingTime_exit (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M)
    {cont : Bool} {n : ℕ} {L R ε₂ E η δ J s₀ : ℝ} {sIn sFin : ℝ≥0} {qpol qstar qmaxIn : ℕ} {Cd : ℝ}
    {further : List (ℕ × ℝ)} {T : Finset ℝ≥0} {qmax : ℝ≥0 → ℕ}
    (hR : 0 < R) (hη : 0 ≤ η) (hE : E ^ 2 ≤ 4) (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖) (hε : 2 * ε₂ < δ) (hL : 1 < L)
    (hcont : cont = true → 0 < Cd ∧ ∀ F ∈ further, 0 < F.2)
    (hjump : cont = false → 0 < L ∧ 0 < qpol ∧ sFin < 1 ∧ ∀ u, qmax u = qmaxIn - 3 * (T.filter fun v => v ≤ u).card)
    (hsIF : sIn ≤ sFin) (hsF1 : (sFin : ℝ) ≤ 1) (hsFη : η = 0 → (sFin : ℝ) < 1) (hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 1)
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} {H₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → Λ → ℂ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g : ℝ≥0 → Ω → Λ → ℂ}
    (hH₀m : Measurable[ℱ sIn] H₀) (hH₀ : ∀ ω, (H₀ ω).IsHermitian)
    (hg₀ : ∀ ω, M4.IsStabilityBranch (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω))
    (hpath : M4.IsInputPath ℱ (walkMatrix c Λ) W H' sIn sFin T)
    (hW : ∀ᵐ ω ∂P, ∀ ι : CubeDirection Λ M, Continuous fun t => W ι.toLattice t ω)
    (hg : ∀ (t : ℝ≥0) ω, (∃ g', M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ g') →
      M4.IsStabilityBranch (H' t ω) (walkMatrix c Λ) t ⟨E, η⟩ (g t ω)) :
    let ok : Ω → ℝ → Prop := fun ω t => okAt cont n L R ε₂ η (if 0 < η then scStieltjes ⟨E, η⟩ else mscBoundary E)
      ⟨E, η⟩ (walkMatrix c Λ) J sIn sFin qpol qstar Cd further qmax (g₀ ω)
      (shiftedResolvent (H₀ ω) (walkMatrix c Λ) s₀ ⟨E, η⟩ (g₀ ω)) (fun t => H' t ω) (fun t => g t ω) t
    ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime ℱ.rightCont σ ∧
      ∀ᵐ ω ∂P, σ ω = ((M4.exitTime sIn sFin (ok ω)).toNNReal : WithTop ℝ≥0) := by
  intro ok
  set D := exitTimes sIn sFin L η
  have hlam' : 1 / 2 < ‖(mscBoundary E * mscBoundary E)⁻¹ - 1 / 2‖ := by linarith
  refine ⟨fun ω => setExit D sIn sFin (ok ω), isStoppingTime_setExit (exitTimes_countable hη hL) ?_, ?_⟩
  · intro q _ h1 h2
    have hq : (q : ℝ) ≤ sFin := NNReal.coe_le_coe.2 h2
    exact measurableSet_not_okAt hstab hc0 hc1 hbox hc hdeg hM hη hE hlam' hcont
      (fun h => ⟨(hjump h).1, (hjump h).2.1⟩) (hq.trans hsF1) (fun h => hq.trans_lt (hsFη h))
      (fun h => hq.trans_lt (NNReal.coe_lt_coe.2 (hjump h).2.2.1)) hs₀ (hH₀m.mono (ℱ.mono h1) le_rfl)
      hH₀ hg₀ ((hpath.2.1 q h1 h2).1) (hpath.2.1 q h1 h2).2 (hg q)
  · filter_upwards [hW] with ω hWω
    refine setExit_eq hsIF (Or.inl (Or.inr (Or.inr rfl))) fun t h1 h2 htD hnot ε hε0 => ?_
    by_contra hcon
    push Not at hcon
    have ht : (t : ℝ) < min ((t : ℝ) + ε) sFin := lt_min (by linarith) (NNReal.coe_lt_coe.2 h2)
    obtain ⟨u, huD, hut, hu⟩ := exists_rat_seq ht
    have hu1 : ∀ k, (u k : ℝ) ≤ 1 := fun k => ((hut k).2.trans_le (min_le_right _ _)).le.trans hsF1
    have hok : ∀ k, ok ω (u k) := fun k =>
      hcon (u k) (Or.inl (Or.inl (huD k))) (hut k).1 ((hut k).2.trans_le (min_le_left _ _))
    have htF : (t : ℝ) < sFin := NNReal.coe_lt_coe.2 h2
    refine hnot ?_
    refine okAt_of_tendsto hstab hc0 hc1 hbox hc hdeg hM hR hη hE hδ hlam hε hcont hjump h1 (htF.le.trans hsF1)
      (fun h => htF.trans_le (hsFη h).le) h2.le ?_ hu hu1
      (tendsto_input_right (fun s t h1 h2 h3 h4 => hpath.2.2 s t h1 h2 h3 h4 ω) hWω h1 h2) ((hpath.2.1 t h1 h2.le).2 ω) (hg t ω) hok
    intro _ hle
    refine lt_of_le_of_ne hle fun heq => htD (Or.inr ⟨?_, heq⟩)
    exact htF.trans_le hsF1

end QD.Persist
