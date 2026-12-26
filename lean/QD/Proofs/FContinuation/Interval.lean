module

public import QD.Proofs.FContinuation.StopEvent
public import QD.Defs.M2.Directions

/-!
# Proposition 11.5: the stop of one doubling interval for the input of the statement

The input `H'` of the statement follows the Brownian formula along `W` on
`[s_J, s_fin]`; `W'` is the regularized family (`QD.Lib.RegularStop.exists_regular`), equal to `W` off the null set `N`. For a
closed condition `F` on (time, input, start input) that holds on the event `B` off `N` at the times of `[s_a, σ ∧ s_b]` before
`s_b` (or at all of them if `s_b = s_fin`), either the event meets no path with `σ ≥ s_a` off `N`, or there is an `ℱ₂`-stop
`τ ∈ [s_a, s_b]` with patched data in `F` up to `τ` for every `ω`, equal to `σ ∧ s_b` with the data of `H'` on the event off `N`
(`exists_intervalStop`).
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal

namespace QD.FContinuation

open QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The stop of one doubling interval.** -/
theorem exists_intervalStop (hex : QD.ExitStopping.Stmt) {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {S : Matrix Λ Λ ℝ} {W W' : LatticeDirection M → ℝ≥0 → Ω → ℝ} {N : Set Ω}
    (hN : MeasurableSet N) (hN0 : P N = 0) (hW' : ∀ i t, Measurable[filt₂ P ℱ t] (W' i t))
    (hWc : ∀ ω i, Continuous fun t => W' i t ω) (hoff : ∀ ω, ω ∉ N → ∀ i t, W' i t ω = W i t ω)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {sJ sa sb sF : ℝ≥0}
    (hBI : IsBrownianInterval ℱ S W H' sJ sF) (hJa : sJ ≤ sa) (hab : sa ≤ sb) (hlt : sa < sb ∨ sb = sF)
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hσF : ∀ ω, σ ω ≤ sF)
    {F : Set (ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ))} (hF : IsClosed F) {B : Set Ω}
    (hok : ∀ ω ∈ B, ω ∉ N → sa ≤ σ ω → ∀ t, sa ≤ t → t ≤ min (σ ω) sb → (t < sb ∨ sb = sF) →
      ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ), (H' sJ ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) :
    (∀ ω ∈ B, ω ∉ N → σ ω < sa) ∨
    ∃ (Ht : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ht₀ : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (τ : Ω → ℝ≥0),
      IsStoppingTime (filt₂ P ℱ) (fun ω => (τ ω : WithTop ℝ≥0)) ∧ (∀ ω, sa ≤ τ ω ∧ τ ω ≤ sb) ∧
      (∀ t, sa ≤ t → Measurable[filt₂ P ℱ t] (Ht t)) ∧ Measurable[filt₂ P ℱ sa] Ht₀ ∧
      (∀ ω, Continuous fun t => Ht t ω) ∧
      (∀ t ω, Ht t ω = Ht sa ω +
        ∑ ι : CubeDirection Λ M, ((W' ι.toLattice t ω - W' ι.toLattice sa ω : ℝ) : ℂ) • direction S ι) ∧
      (∀ ω t, sa ≤ t → t ≤ τ ω →
        ((t : ℝ), (Ht t ω : Λ × Fin M → Λ × Fin M → ℂ), (Ht₀ ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F) ∧
      (∀ ω ∈ B, ω ∉ N → sa ≤ σ ω →
        τ ω = min (σ ω) sb ∧ Ht₀ ω = H' sJ ω ∧ ∀ t, sJ ≤ t → t ≤ sF → Ht t ω = H' t ω) := by
  let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W' ι.toLattice
  let V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := direction S
  have hH₀ : Measurable[filt₂ P ℱ sJ] (H' sJ) := hBI.1.mono (le_filt₂ P ℱ sJ) le_rfl
  have hσ₂ : IsStoppingTime (filt₂ P ℱ) (fun ω => (σ ω : WithTop ℝ≥0)) :=
    QD.Lib.ItoTransfer.isStoppingTime_of_le (le_filt₂ P ℱ) hσ
  -- the continued input is the input off `N` on `[s_J, s_fin]`
  have hcont : ∀ ω, ω ∉ N → ∀ t, sJ ≤ t → t ≤ sF → contInput (fun ω => H' sJ ω) sJ Wc V t ω = H' t ω :=
    fun ω hω t h1 h2 => contInput_eq_of_formula (fun ι u => hoff ω hω ι.toLattice u) (hBI.2.2 t h1 h2 ω)
  -- on the event the unpatched process stays in `F` up to `σ ∧ s_b`
  have hY : ∀ ω ∈ B, ω ∉ N → sa ≤ σ ω → ∀ t, sa ≤ t → t ≤ min (σ ω) sb →
      ((t : ℝ), (contInput (fun ω => H' sJ ω) sJ Wc V t ω : Λ × Fin M → Λ × Fin M → ℂ),
        (H' sJ ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ F := by
    intro ω hωB hωN hσω
    have hc : Continuous fun t : ℝ≥0 => (((t : ℝ), (contInput (fun ω => H' sJ ω) sJ Wc V t ω :
        Λ × Fin M → Λ × Fin M → ℂ), (H' sJ ω : Λ × Fin M → Λ × Fin M → ℂ)) :
          ℝ × (Λ × Fin M → Λ × Fin M → ℂ) × (Λ × Fin M → Λ × Fin M → ℂ)) :=
      NNReal.continuous_coe.prodMk ((continuous_contInput _ sJ V fun ι => hWc ω ι.toLattice).prodMk continuous_const)
    refine forall_mem_of_lt hF hc.continuousOn (min_le_right _ _) hlt fun t hst hts hor => ?_
    have htF : t ≤ sF := hts.trans ((min_le_left _ _).trans (hσF ω))
    rw [hcont ω hωN t (hJa.trans hst) htF]
    exact hok ω hωB hωN hσω t hst hts hor
  by_cases hp : ∃ ω ∈ B, ω ∉ N ∧ sa ≤ σ ω
  · obtain ⟨ωp, hpB, hpN, hpσ⟩ := hp
    obtain ⟨Ht, Ht₀, τ, hτ, hτab, hHm, hH₀m, hHc, hfor, hmem, hev⟩ := exists_stop hex (P := P) (ℱ := ℱ) (W := Wc)
      (fun ι t => hW' ι.toLattice t) (fun ω ι => hWc ω ι.toLattice) V hJa hab hH₀ hσ₂ hN hN0 hF hpN hpσ
      (hY ωp hpB hpN hpσ sa le_rfl (le_min hpσ hab))
    refine Or.inr ⟨Ht, Ht₀, τ, hτ, hτab, hHm, hH₀m, hHc, hfor, hmem, fun ω hωB hωN hσω => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hev ω hωN hσω (hY ω hωB hωN hσω)
    exact ⟨h1, h2, fun t ht1 ht2 => (h3 t).trans (hcont ω hωN t ht1 ht2)⟩
  · push Not at hp
    exact Or.inl hp

end QD.FContinuation
