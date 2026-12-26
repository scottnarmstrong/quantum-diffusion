module

public import QD.Lib.Ito
public import QD.Lib.BlockRunTimeInt

/-!
# Library: Itô's formula for a time-dependent function `φ(t, Z_t)` that is `C²` before a time `e`

`ItoFormula` applied to the state `X_t = (t, Z_t)` in `ℝ × V`, with the martingale part `(0, N)`, the drift `(1, D)`,
from a deterministic starting time `s₀`, for any `φ : ℝ × V → G` that is `C²` on the open set `{p | p.1 < e}`, up to a stopping
time before `e` (`time_ito`). The general form of the argument of `QD.M6Moment.far_ito`; shared with Lemma 10.10.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.Lib.TimeIto

open QD.Lib.BlockRun

variable {V G : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
  {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- The time integral of the pair `(1, D)` from `s₀` to `t` is `(t - s₀, ∫ D)`. -/
lemma timeIntegral_pair_one {D : ℝ≥0 → V} {s₀ t : ℝ≥0}
    (hD : IntervalIntegrable (fun s : ℝ => D s.toNNReal) volume (s₀ : ℝ) t) :
    timeIntegral (fun s => ((1 : ℝ), D s)) s₀ t = ((t : ℝ) - s₀, timeIntegral D s₀ t) := by
  unfold timeIntegral
  exact integral_pair_one hD

/-- **Itô's formula for `φ(t, Z_t)`** from a deterministic time `s₀` up to a stopping time before the time `e` up to which
`φ` is `C²`. -/
theorem time_ito (hItoF : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W) {φ : ℝ × V → G} {e : ℝ}
    (hφ : ContDiffOn ℝ 2 φ {p : ℝ × V | p.1 < e}) {s₀ : ℝ≥0} {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Z NZ DZ : ℝ≥0 → Ω → V} {B : κ → ℝ≥0 → Ω → V} (hZ : IsStronglyProgressive ℱ Z)
    (hN : IsItoIntegral P ℱ W B NZ)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume (s₀ : ℝ) t)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z s₀ ω + (NZ t ω - NZ s₀ ω) + timeIntegral (fun s => DZ s ω) s₀ t ∧ (t : ℝ) < e) :
    ∃ Nφ : ℝ≥0 → Ω → G,
      IsItoIntegral P ℱ W (fun i s ω => {ω' | s₀ ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
        (fun ω' => fderiv ℝ φ ((s : ℝ), Z s ω') ((0 : ℝ), B i s ω')) ω) Nφ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
        φ ((t : ℝ), Z t ω) = φ ((s₀ : ℝ), Z s₀ ω) + Nφ t ω +
          timeIntegral (fun s => fderiv ℝ φ ((s : ℝ), Z s ω) ((1 : ℝ), DZ s ω) +
            (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ φ) ((s : ℝ), Z s ω) ((0 : ℝ), B i s ω)
              ((0 : ℝ), B i s ω)) s₀ t := by
  set X : ℝ≥0 → Ω → ℝ × V := fun t ω => ((t : ℝ), Z t ω) with hXdef
  have hX : IsStronglyProgressive ℱ X := fun i =>
    ((measurable_subtype_coe.comp measurable_fst).coe_nnreal_real.stronglyMeasurable).prodMk (hZ i)
  have hN' : IsItoIntegral P ℱ W (fun i s ω => ((0 : ℝ), B i s ω)) (fun t ω => ((0 : ℝ), NZ t ω)) :=
    QD.Lib.Ito.isItoIntegral_linearMap hN (LinearMap.inr ℝ ℝ V)
  have hU : IsOpen {p : ℝ × V | p.1 < e} := isOpen_lt continuous_fst continuous_const
  have hDint : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      IntervalIntegrable (fun s : ℝ => ((1 : ℝ), DZ s.toNNReal ω)) volume (s₀ : ℝ) t := by
    filter_upwards [hD] with ω hω t
    exact intervalIntegrable_pair (hω t)
  have hdec' : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, s₀ ≤ t → (t : WithTop ℝ≥0) ≤ τ ω →
      X t ω = X s₀ ω + (((0 : ℝ), NZ t ω) - ((0 : ℝ), NZ s₀ ω)) +
        timeIntegral (fun s => ((1 : ℝ), DZ s ω)) s₀ t ∧ X t ω ∈ {p : ℝ × V | p.1 < e} := by
    filter_upwards [hD, hdec] with ω hω hde t hs ht
    obtain ⟨h1, h2⟩ := hde t hs ht
    refine ⟨?_, h2⟩
    rw [timeIntegral_pair_one (hω t)]
    refine Prod.ext ?_ ?_
    · simp [hXdef]
    · simp only [hXdef, Prod.snd_add, Prod.snd_sub]
      exact h1
  exact hItoF Ω mΩ P ℱ κ W hW (ℝ × V) G _ _ hU hφ s₀ τ hτ X _ _ (fun s ω => ((1 : ℝ), DZ s ω)) hX hN' hDint hdec'

end QD.Lib.TimeIto
