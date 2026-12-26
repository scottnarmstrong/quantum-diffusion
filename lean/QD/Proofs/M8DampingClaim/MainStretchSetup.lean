module

public import QD.Proofs.M8DampingClaim.MainStretchLive
public import QD.Lib.M8Stretch.Ito

/-!
# Main part of (13.21): the Itô setting of the stretch stop

From the outputs of `exists_stretchStop` (part (B)) for the closed good set `stretchSet` (the regularized family `W'`, the input
`H'`, the frozen matrix `D'`, the stop `σ`, the states in the good set up to `σ` for every `ω`) and the branch process
`g = branchProc c s_a s_b z H'` (`branchProc_facts`), the hypotheses of part (C) hold: `ItoSetup` (`itoSetup_of_stop`) and
`ItoParams` (`itoParams_of_num`). At every live time the branch process is the selected branch (`branchProc_eq`), so the live
facts of `live_facts` hold for it.

**Names.** `itoSetup_of_stop`, `itoParams_of_num`, `sq_le_four_of_num`.
-/

@[expose] public section

open MeasureTheory Set
open scoped Matrix NNReal ComplexConjugate

namespace QD.M8DampingClaim

open QD.Lib.M8GoodSet

open QD.Lib.M8Stretch

open QD.Lib.BranchSel QD.Lib.RegularStop

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

variable {cstar : ℝ} {c : Cond} {n : ℕ} {ℓin E' η A' μ R K d Fc n' bT : ℝ} {χ : (Fin 3 → ℝ) → ℝ} {qstar : ℕ}
  {sa sb : ℝ≥0}

lemma sq_le_four_of_num (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT χ qstar sa sb) : E' ^ 2 ≤ 4 := by
  have h1 := hn.re_le
  have h2 := hn.A_lt
  have h0 : 0 ≤ |E'| := abs_nonneg _
  nlinarith [sq_abs E']

/-- The constants of Lemma 6.1 at `z = E' + iη` from the numeric data. -/
lemma itoParams_of_num (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hc : ∀ x j, cstar ≤ c x j)
    (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hcube : IsCubeOfSide Λ n)
    (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT χ qstar sa sb) : ItoSetup.ItoParams Λ M c ⟨E', η⟩ := by
  have hA0 : 0 ≤ A' := (abs_nonneg _).trans hn.re_le
  refine ⟨cstar, -A', A', hc0, hc1, by linarith [hn.A_lt], by linarith, hn.A_lt, ⟨n, hcube⟩, hc, hdeg, hn.one_le_M,
    ?_, hn.eta_pos.le, hn.eta_le⟩
  exact ⟨by linarith [neg_abs_le E', hn.re_le], (le_abs_self E').trans hn.re_le⟩

/-- **The Itô setting of the stretch stop.** -/
theorem itoSetup_of_stop (hstab : QD.Stability.Stmt) (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12) (hbox : IsBox Λ)
    (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (hn : StretchNum c Λ M n ℓin E' η A' μ R K d Fc n' bT χ qstar sa sb) {δI : ℝ} (hδ : 0 < δI)
    (hlam : 1 / 2 + δI ≤ ‖(mscBoundary E' * mscBoundary E')⁻¹ - 1 / 2‖) (hμδ : 2 * μ < δI) {v : ℝ}
    {Ω : Type} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : LatticeDirection M → ℝ≥0 → Ω → ℝ} (hBr : IsBrownianFamily P ℱ W) (hWc : ∀ ω i, Continuous fun t => W i t ω)
    {H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {D' : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    {σ : Ω → ℝ≥0} (hσ : IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0))) (hσb : ∀ ω, sa ≤ σ ω ∧ σ ω ≤ sb)
    (hH0 : Measurable[ℱ sa] (H' sa)) (hHm : ∀ t, sa ≤ t → Measurable[ℱ t] (H' t))
    (hHerm : ∀ t ω, (H' t ω).IsHermitian) (hHc : ∀ ω, Continuous fun t => H' t ω)
    (hform : ∀ t ω, H' t ω = H' sa ω +
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice sa ω : ℝ) : ℂ) • direction (walkMatrix c Λ) ι)
    (hlive : ∀ ω t, sa ≤ t → t ≤ σ ω → ((t : ℝ), (H' t ω : Λ × Fin M → Λ × Fin M → ℂ),
      (D' ω : Λ × Fin M → Λ × Fin M → ℂ)) ∈ stretchSet c sa sb E' η n R μ ℓin d qstar v) :
    ItoSetup P ℱ W (walkMatrix c Λ) ⟨E', η⟩ sa sb σ H' (branchProc c sa sb ⟨E', η⟩ H') :=
  itoSetup_of_goodSet hstab hc0 hc1 hbox hc hdeg hn.one_le_M hn.R_pos hn.eta_pos (sq_le_four_of_num hn) hδ hlam hμδ
    hn.sa_le hn.sb_lt.le (fun _ _ _ hp => (live_facts hstab hc0 hc1 hbox hc hdeg hn hp).2.2.2.2.1) hBr hWc hσ hσb hH0 hHm
    hHerm hHc hform hlive

end QD.M8DampingClaim
