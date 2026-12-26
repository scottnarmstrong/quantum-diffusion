module

public import QD.Proofs.M8Distances.Step3Tails
public import QD.Proofs.M8Distances.Step3SampleStop

/-!
# Lemma 13.8, Step 3, Step 3: the stop of Step 3 at a regular sample, as a `StopSet`

`exists_stopSet`: on one stretch `[s_a, s_b)` between consecutive correction times, for the closed set
`F = goodSet c s_a s_b E' η n R μ (stopQ c 𝒬 E' η ℓ_in q_* μ)` (`R = M8.radius ℓ_in`; closed by `isClosed_goodSet`,
`qClosed_stopQ`; its `hF` from `hF_goodSet` with `stopQ_of_clauses`), `exists_stretchStop` gives a null set `N` such that at
every sample `ω_p ∉ N` whose left side of some `t_p > s_a` is reached (`start_mem_of_reachedLeft`: the start lies in `F`), there
are a Brownian family `W'` of `filt₂ P' ℱ'`, a stop `σ ≤ s_b`, an input `H'` and the branch process `g` (`stop_live`) forming a
`StopSet`, and, off `N`, at every sample whose left side of `t ∈ (s_a, s_b)` is reached, `t ≤ σ` and `H'` is the comparison
path on `[s_a, s_b)` (`le_stop_of_reachedLeft`). The numerical side conditions (`hRb`, `hRi`, `hhn`, `hLh`, `hlog`, `hLA`) are
hypotheses, supplied by the assembly.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal

namespace QD.M8Distances

open QD.Lib.M8GoodSet QD.Lib.M8Stretch QD.Lib.BranchSel QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The stop at a regular sample**. See the module docstring. -/
theorem exists_stopSet (hstab : QD.Stability.Stmt) (haug : QD.AugmentBrownian.Stmt) (hrc : QD.BrownianRightCont.Stmt)
    (hex : QD.ExitStopping.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ) {c : Cond}
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 0 < M) (𝒢 : Finpartition Λ)
    {ℓ ℓin E Cpr qin μ₀ μ E' η A' δ : ℝ} {Λobs : Finset (Fin 3 → ℤ)} {qpol qstar n n' j : ℕ}
    (hL : 1 ≤ ℓin) (hLℓ : ℓin ≤ ℓ) (hj : j ≤ M8.jFin ℓ ℓin) (hz : M8.param E ℓ j = ⟨E', η⟩) (hη : 0 < η)
    (hη1 : η ≤ 1) (hA : A' < 2) (hre : |E'| ≤ A') (hδ : 0 < δ)
    (hlam : 1 / 2 + δ ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) (hμδ : 2 * μ < δ) (hμ : μ ≤ 1 / 4)
    (hLA : 1024 / (4 - A' ^ 2) ≤ ℓin) (hCq : 0 ≤ Cpr * qin * ℓin) (hq : 0 ≤ qin)
    (hRb : M8.radius ℓin + ℓin ^ (-0.01 : ℝ) ≤ M8.radius ℓin ^ 2)
    (hRi : (M8.radius ℓin ^ 2)⁻¹ ≤ (M8.radius ℓin)⁻¹ - ℓin ^ (-0.01 : ℝ))
    (hlog : Real.log ((n' : ℝ) + M) ≤ M8.radius ℓin) {sa sb : ℝ≥0} (hsab : sa < sb) (hs0 : M8.startTime ℓin ≤ sa)
    (hb1 : (sb : ℝ) ≤ 1) (hcons : ∀ s', M8.IsCorrectionTime ℓ ℓin s' → ¬ ((sa : ℝ) < s' ∧ s' < sb))
    (hhn : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → heightLength (1 - u) η ≤ n)
    (hLh : ∀ u : ℝ, (sa : ℝ) ≤ u → u ≤ sb → ℓin / 2 ≤ heightLength (1 - u) η)
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P' : Measure Ω} {ℱ' : Filtration ℝ≥0 mΩ}
    {What : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hW : IsBrownianFamily P' ℱ' What)
    {Ytilde : Ω → ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hY : ∀ s' : ℝ≥0, Measurable[ℱ' s'] fun ω => Ytilde ω (s' : ℝ))
    (hYH : ∀ ω s, M8.IsCorrectionTime ℓ ℓin s → (Ytilde ω s).IsHermitian) (g₀ : Ω → ℕ → Λ → ℂ) :
    let S := walkMatrix c Λ
    let RL : Ω → ℝ → Prop := fun ω t => M8.IsReachedLeft S (cellAverage 𝒢) Cpr qin μ₀ μ E ℓ ℓin Λobs qpol qstar
      (hatPath S What ω) (Ytilde ω) (g₀ ω) t
    ∃ N : Set Ω, P' N = 0 ∧ ∀ ωp, ωp ∉ N → ∀ tp : ℝ, (sa : ℝ) < tp → RL ωp tp →
      ∃ (W' : LatticeDirection M → ℝ≥0 → Ω → ℝ) (σ : Ω → ℝ≥0) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
        (g : ℝ≥0 → Ω → Λ → ℂ), StopSet P' (filt₂ P' ℱ') W' c 𝒢 n' qstar ℓin μ E' η sa σ H' g ∧ (∀ ω, σ ω ≤ sb) ∧
        ∀ ω, ω ∉ N → ∀ t : ℝ, (sa : ℝ) < t → t < sb → RL ω t →
          t ≤ σ ω ∧ ∀ u : ℝ≥0, sa ≤ u → (u : ℝ) < sb → H' u ω = M8.comparisonPath ℓ ℓin (hatPath S What ω) (Ytilde ω) u := by
  intro S RL
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hL0 : 0 < ℓin := by linarith
  have hR : 0 < M8.radius ℓin := Real.rpow_pos_of_pos hL0 _
  have hE2 : |E'| < 2 := hre.trans_lt hA
  have hE4 : E' ^ 2 ≤ 4 := by nlinarith [abs_nonneg E', sq_abs E']
  set F := goodSet c sa sb E' η n (M8.radius ℓin) μ (stopQ c (cellAverage 𝒢) E' η ℓin qstar μ) with hFdef
  have hFc : IsClosed F := isClosed_goodSet hc0 hc hdeg hM hR hη hE4 hδ hlam hb1 (qClosed_stopQ hc' hdeg _ hη hE2)
  have hF := hF_goodSet (μ := μ) (E := E) (ℓ := ℓ) (𝒬 := cellAverage 𝒢)
    (Q := stopQ c (cellAverage 𝒢) E' η ℓin qstar μ) (Cpr := Cpr) (qin := qin) (μ₀ := μ₀) (Λobs := Λobs) (qpol := qpol)
    (qmax := M8.qMax qstar (M8.correctionsAfter ℓ ℓin sa)) hstab hc0 hc1 hbox hc hdeg hM hL hCq hq hj hz hη hη1 hre hA
    (by linarith) hRb hRi hb1 hhn (stopQ_of_clauses (𝒬 := cellAverage 𝒢) (qpol := qpol) hstab hc0 hc1 hbox hc hdeg hM hj hz le_rfl (Nat.le_add_right _ _) hL)
  obtain ⟨N, W', -, hN0, hBr, -, -, hstop⟩ := exists_stretchStop haug hrc hex S hL hLℓ hW hY hYH hsab.le hs0
  refine ⟨N, hN0, fun ωp hωp tp hsat hRp => ?_⟩
  have hstart := start_mem_of_reachedLeft (F := F) hL hYH hs0 hF hsat hsab hRp
  obtain ⟨H', D', σ, hσ, hσb, -, hHm, -, hHerm, -, hHc, hform, hlive, hoff⟩ := hstop F hFc ωp hωp hstart
  obtain ⟨hadapt, hgc, hl⟩ := stop_live hstab hc0 hc1 hbox hc hdeg hM hA hre hη hη1 hR hδ hlam hμδ hLA hμ hL0 hlog hs0
    hb1 hLh hσb hHm hHerm hHc hlive
  refine ⟨W', σ, H', branchProc c sa sb ⟨E', η⟩ H', ⟨hBr, hσ, fun ω => (hσb ω).1, hHm, hHerm,
    fun t ω _ => hform t ω, hHc, hadapt, hgc, fun t ω h1 h2 => hl t ω h1 h2⟩, fun ω => (hσb ω).2,
    fun ω hω t hst htb hRL => ?_⟩
  obtain ⟨h1, -, h2⟩ := le_stop_of_reachedLeft hL hYH hcons hs0 hF (hoff ω hω) hst htb hRL
  exact ⟨h1, h2⟩

end QD.M8Distances
