module

public import QD.Proofs.M6Moment.Smooth
public import QD.Lib.Ito
public import QD.Lib.BlockRunTimeInt
public import QD.Lib.TimeIto

/-!
# Lemma 10.9: Itô's formula for `ψ(R(t, Z_t))` on the far interval

`ItoFormula` applied to `X_t = (t, Z_t)` in `ℝ × V`, with the martingale part `(0, N)`, the drift `(1, D)` and the
function `φ = ψ ∘ R`, `R(t, Z) = c(t) F(Z)`, which is `C²` on the open set `{t < e}` where `c` is (`contDiffOn_trans_ratio`)
(`far_ito`). An integrated drift is bounded by an integrated nonnegative bound if it is bounded at the times before the end, also
when the drift is not integrable (then its integral is zero) (`timeIntegral_le_of_lt`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M6Moment

open QD.Lib.BlockRun

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

variable {Ω κ : Type} {mΩ : MeasurableSpace Ω} [Fintype κ] {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : κ → ℝ≥0 → Ω → ℝ}

/-- Itô's formula for `ψ(R(t, Z_t))` up to a stopping time before the time `e` up to which `c` is `C²`. -/
theorem far_ito (hItoF : QD.ItoFormula.Stmt) (hW : IsBrownianFamily P ℱ W) {c : ℝ → ℝ} {F : V → ℝ} {e : ℝ}
    (hc : ∀ t, t < e → ContDiffAt ℝ 2 c t) (hFc : Continuous F) (hF0 : F 0 = 0)
    (hF2 : ∀ Z : V, Z ≠ 0 → ContDiffAt ℝ 2 F Z) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {Z NZ DZ : ℝ≥0 → Ω → V} {B : κ → ℝ≥0 → Ω → V} (hZ : IsStronglyProgressive ℱ Z)
    (hN : IsItoIntegral P ℱ W B NZ)
    (hD : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, IntervalIntegrable (fun s : ℝ => DZ s.toNNReal ω) volume ((0 : ℝ≥0) : ℝ) t)
    (hdec : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
      Z t ω = Z 0 ω + (NZ t ω - NZ 0 ω) + timeIntegral (fun s => DZ s ω) 0 t ∧ (t : ℝ) < e) :
    ∃ Nφ : ℝ≥0 → Ω → ℝ,
      IsItoIntegral P ℱ W (fun i s ω => {ω' | 0 ≤ s ∧ (s : WithTop ℝ≥0) ≤ τ ω'}.indicator
        (fun ω' => fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) ((s : ℝ), Z s ω') ((0 : ℝ), B i s ω')) ω) Nφ ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ τ ω →
        trans (ratio c F ((t : ℝ), Z t ω)) = trans (ratio c F ((0 : ℝ), Z 0 ω)) + Nφ t ω +
          timeIntegral (fun s => fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F) ((s : ℝ), Z s ω) ((1 : ℝ), DZ s ω) +
            (1 / 2 : ℝ) • ∑ i, fderiv ℝ (fderiv ℝ (Lib.BlockRun.trans ∘ ratio c F)) ((s : ℝ), Z s ω) ((0 : ℝ), B i s ω)
              ((0 : ℝ), B i s ω)) 0 t := by
  obtain ⟨Nφ, hNφ, hform⟩ := QD.Lib.TimeIto.time_ito hItoF hW
    (contDiffOn_trans_ratio (fun p hp => hc p.1 hp) hFc hF0 hF2) hτ hZ hN hD
    (by filter_upwards [hdec] with ω hde t _ ht using hde t ht)
  refine ⟨Nφ, hNφ, ?_⟩
  filter_upwards [hform] with ω hf t ht
  exact hf t zero_le ht

end QD.M6Moment
