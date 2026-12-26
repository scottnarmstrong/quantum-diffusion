module

public import QD.Statements.M9.M9SelectionremarkClaim

/-!
# Proof of `QD.M9SelectionremarkClaim.Stmt` (`M9SelectionremarkClaim`)

Paper §14.4. With no inserted corrections the three clauses of `QD.M4.IsInputPath` for `s ↦ H^Λ_s - V` are: the
empty set of corrections lies in `(s_in, 1]`; `H^Λ_s - V` is `ℱ_s`-measurable (as `V` is `ℱ_{s_in}`-measurable and
`ℱ_{s_in} ≤ ℱ_s`) and Hermitian (a difference of Hermitian matrices); and `(H^Λ_t - V) - H^Λ_t = -V = (H^Λ_s - V) - H^Λ_s`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace QD.M9SelectionremarkClaim

/-- Entrywise: a difference of measurable matrix-valued maps is measurable, for any σ-algebra on the domain. -/
theorem measurable_matrix_sub {β ι : Type*} {mβ : MeasurableSpace β} {A B : β → Matrix ι ι ℂ} (hA : Measurable A)
    (hB : Measurable B) : Measurable fun x => A x - B x :=
  Measurable.of_eval_matrix _ fun _ _ => hA.eval_matrix.sub hB.eval_matrix

theorem proof : Stmt := by
  intro Λ M S Ω mΩ P ℱ W _ hHerm sIn V _ hMeas hV hVherm
  refine ⟨fun t ht => absurd ht (Finset.notMem_empty t), fun s hs _ => ⟨?_, fun ω => (hHerm s ω).sub (hVherm ω)⟩, ?_⟩
  · have hV' : Measurable[ℱ s] V := hV.mono (ℱ.mono hs) le_rfl
    exact measurable_matrix_sub (hMeas s hs) hV'
  · intro s t _ _ _ _ ω
    simp only [sub_sub_cancel_left]

end QD.M9SelectionremarkClaim
