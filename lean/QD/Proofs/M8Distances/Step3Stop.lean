module

public import QD.Proofs.M8Distances.Step3StopQ
public import QD.Lib.M8Stretch.Stop

/-!
# Lemma 13.8, Step 3: the stop of Step 3 and the setting of `cont_tail` (§13.2)

"On each continuous interval … Use Proposition 7.1 and Proposition 6.10", on the interval stopped by the
rule. `QD.Lib.M8Stretch.exists_stretchStop` (with `QD.AugmentBrownian.Stmt`, `QD.BrownianRightCont.Stmt`,
`QD.ExitStopping.Stmt`) gives, for the closed set `F = goodSet c s_a s_b E' η n R μ (stopQ c 𝒬 E' η ℓ_in q_* μ)`
(`isClosed_goodSet`, `qClosed_stopQ`), an input `H'`, a frozen matrix `D'` and a stopping time `σ ∈ [s_a, s_b]` of
`(ℱ'ᴺ)₊` with the state in `F` up to `σ` for every `ω`.

* `stop_live`: from these outputs, the branch process `g = branchProc c s_a s_b z H'` is adapted and continuous on `[s_a, σ]`,
  and at every `t ∈ [s_a, σ]` it is the upper solution of `H'_t`, `1 - (1 - t)X⁺⁺S` is invertible and `LiveAt` holds at
  `ε₂ = μ` (`liveAt_of_goodSet`): these are the per-time hypotheses of `cont_tail`, `circ_tail` and `increments_of_live`;
  and the band clause `BandClause ℓ_in q_* t G_t`.
* `reachedRight_of_lt`: a reached left side at `t` makes the right side of every earlier time of `[s₀, t)` reached.
* `le_stop_of_reachedLeft`: off the null set of `exists_stretchStop`, at a sample whose left side of `t ∈ (s_a, s_b)` is
  reached, `σ ≥ t`, `D' = Ĥ_{s₀}` and `H'` is the comparison path on `[s_a, s_b)` (`le_stop_of_reached` at every earlier time;
  its hypothesis `hF` is `hF_goodSet` with `stopQ_of_clauses`).
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace QD.M8Distances

open QD.Lib.M8GoodSet QD.Lib.M8Stretch QD.Lib.BranchSel

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The setting of Step 3 from the stop.** See the module docstring. -/
theorem stop_live (hstab : QD.Stability.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) {𝒬 : Matrix Λ Λ ℂ}
    {A' E' η δ ℓin R μ : ℝ} {n n' : ℕ} {qs : ℕ} (hA : A' < 2) (hre : |E'| ≤ A') (hη : 0 < η) (hη1 : η ≤ 1) (hR : 0 < R)
    (hδ : 0 < δ) (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) (hμδ : 2 * μ < δ)
    (hLℓ : 1024 / (4 - A' ^ 2) ≤ ℓin) (hμ : μ ≤ 1 / 4) (hL : 0 < ℓin) (hlog : Real.log ((n' : ℝ) + M) ≤ R)
    {sa sb : ℝ≥0} (hs0 : M8.startTime ℓin ≤ sa) (hb1 : (sb : ℝ) ≤ 1)
    (hLh : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) η)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {σ : Ω → ℝ≥0}
    (hσb : ∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H' t))
    (hHerm : ∀ t ω, (H' t ω).IsHermitian) (hHc : ∀ ω, Continuous fun t => H' t ω)
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ goodSet c sa sb E' η n R μ (stopQ c 𝒬 E' η ℓin qs μ)) :
    let S := walkMatrix c Λ
    let g := branchProc c sa sb ⟨E', η⟩ H'
    StronglyAdapted ℱ g ∧ (∀ ω, ContinuousOn (fun t => g t ω) (Icc sa (σ ω))) ∧
    ∀ t ω, sa ≤ t → t ≤ σ ω →
      IsUpperSolution (H' t ω) S t ⟨E', η⟩ (g t ω) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H' t ω) S t ⟨E', η⟩ (g t ω))
        (shiftedResolvent (H' t ω) S t ⟨E', η⟩ (g t ω)) * cplx S)) ∧
      LiveAt S 𝒬 n' ℓin R μ E' η t (H' t ω) (g t ω) ∧
      BandClause ℓin qs t (shiftedResolvent (H' t ω) S t ⟨E', η⟩ (g t ω)) := by
  intro S g
  have hE4 : E' ^ 2 ≤ 4 := by
    have h1 : |E'| ≤ 2 := by linarith
    nlinarith [abs_nonneg E', sq_abs E']
  obtain ⟨hadapt, hcont⟩ := branchProc_facts hstab hc0 hc1 hbox hc hdeg hM hR hη.le hE4 hδ hlam hμδ
    (m := scStieltjes ⟨E', η⟩) (fun h => absurd h hη.ne') hb1 (fun h => absurd h hη.ne') (fun ω => (hσb ω).2) hHm hHerm
    hHc hlive (fev_of_mem hstab hc0 hc1 hbox hc hdeg hM hb1)
  refine ⟨hadapt, hcont, fun t ω h1 h2 => ?_⟩
  have hp := hlive ω t h1 h2
  have htb : t ≤ sb := h2.trans (hσb ω).2
  have e : g t ω = branchSel S t ⟨E', η⟩ (H' t ω) := branchProc_eq h1 htb ω
  rw [e]
  obtain ⟨h1', h2', h3'⟩ := liveAt_of_goodSet hstab hc0 hc1 hbox hc hdeg hM hA hre hη hη1 hLℓ hμ hL hlog hs0 hb1 hp
    (hLh t (NNReal.coe_le_coe.2 h1) (NNReal.coe_le_coe.2 htb))
  exact ⟨h1', h2', h3', (liveAt_branchSel hstab hc0 hc1 hbox hc hdeg hM hb1 hp).2.2.2.2.2.2⟩

variable {S : Matrix Λ Λ ℝ} {𝒬 : Matrix Λ Λ ℂ} {Cpr qin μ₀ μ E ℓ ℓin : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar : ℕ}

/-- A reached left side at `t` makes the right side of every time of `[s₀, t)` reached. -/
lemma reachedRight_of_lt {Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : ℕ → Λ → ℂ} {t u : ℝ}
    (hR : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ t) (hu0 : M8.startTime ℓin ≤ u)
    (hut : u < t) : M8.IsReachedRight S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar Hhat Ytilde g₀ u :=
  ⟨⟨hR.1, hR.2.1, fun v hv hvu => hR.2.2 v hv (hvu.trans hut)⟩, (hR.2.2 u hu0 hut).1⟩

/-- **The stop is not before a reached left side.** Off `N` (`hoffω` from `exists_stretchStop`), at a sample whose left side of
`t ∈ (s_a, s_b)` is reached, for `F` containing the states at which the clauses of the stop hold: `σ ≥ t`, `D' = Ĥ_{s₀}` and the
input is the comparison path on `[s_a, s_b)`. -/
theorem le_stop_of_reachedLeft {Ω : Type} {What : LatticeDirection M → ℝ≥0 → Ω → ℝ}
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {g₀ : Ω → ℕ → Λ → ℂ} (hL : 1 ≤ ℓin)
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) {sa sb : ℝ≥0}
    (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb)) (hs0 : M8.startTime ℓin ≤ sa)
    {F : Set (StateSpace Λ M)}
    (hF : ∀ (u : ℝ≥0) (A A₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g0 : ℕ → Λ → ℂ), sa ≤ u → (u : ℝ) < sb →
      A.IsHermitian → A₀.IsHermitian → M8.InitialEstimate S 𝒬 Cpr qin μ₀ E ℓ ℓin Λobs A₀ →
      (∀ j ≤ M8.jFin ℓ ℓin, IsUpperSolution A₀ S (M8.startTime ℓin) (M8.param E ℓ j) (g0 j)) →
      M8.StopClausesAt S 𝒬 E ℓ ℓin μ qpol qstar A₀ g0 u A (M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa)) →
      ((u : ℝ), (A : Λ × Fin M → Λ × Fin M → ℂ), (A₀ : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F)
    {ω : Ω} {σω : ℝ≥0} {Dω : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {Hω : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hoffω : ∀ s, sa ≤ s → s ≤ sb →
      (∀ t, sa ≤ t → t ≤ s → ((t : ℝ), (freePath S ℓ ℓin What Ytilde sa t ω : Λ × Fin M → Λ × Fin M → ℂ),
        (hatPath S What ω (M8.startTime ℓin) : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) →
      s ≤ σω ∧ Dω = hatPath S What ω (M8.startTime ℓin) ∧ ∀ t, Hω t = freePath S ℓ ℓin What Ytilde sa t ω)
    {t : ℝ} (hsat : (sa : ℝ) < t) (htb : t < sb)
    (hR : M8.IsReachedLeft S 𝒬 Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar (hatPath S What ω) (Ytilde ω) (g₀ ω) t) :
    t ≤ σω ∧ Dω = hatPath S What ω (M8.startTime ℓin) ∧
      ∀ u : ℝ≥0, sa ≤ u → (u : ℝ) < sb → Hω u = M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) u := by
  have key : ∀ u : ℝ, (sa : ℝ) < u → u < t → u ≤ σω ∧ Dω = hatPath S What ω (M8.startTime ℓin) ∧
      ∀ v : ℝ≥0, sa ≤ v → (v : ℝ) < sb → Hω v = M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) v :=
    fun u hu hut => le_stop_of_reached hL hYH hcons hs0 hF hoffω hu (hut.trans htb)
      (reachedRight_of_lt hR (hs0.trans hu.le) hut)
  obtain ⟨u₀, hu₀, hu₀t⟩ := exists_between hsat
  obtain ⟨-, hD, hH⟩ := key u₀ hu₀ hu₀t
  refine ⟨le_of_not_gt fun hlt => ?_, hD, hH⟩
  obtain ⟨u, hu, hut⟩ := exists_between (max_lt hsat hlt)
  exact absurd (key u ((le_max_left _ _).trans_lt hu) hut).1 (not_le.2 ((le_max_right _ _).trans_lt hu))

end QD.M8Distances
