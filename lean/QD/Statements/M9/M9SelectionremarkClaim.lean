module

public import QD.Defs.M4.Setting

/-!
# Claim `M9SelectionremarkClaim` (the corrected matrix is an input path): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9SelectionremarkClaim

/-- **Claim `M9SelectionremarkClaim`**, §14.4: "The correction depends only on the matrix at `s_{J_-}`. We may
therefore run the corrected and the original matrices with the same subsequent Gaussian increments. Only the corrected input has to
satisfy the hypotheses for continuation."

Clause map: a correction `V` known at time `s_{J_-}` (measurable for `ℱ_{s_{J_-}}`) and Hermitian; then `s ↦ H^Λ_s - V`,
`s ∈ [s_{J_-}, 1]`, is an input path in the sense of Definition 8.1 (`QD.M4.IsInputPath` with no inserted corrections), i.e. it is
adapted, Hermitian, and has the same increments as `H^Λ`. Not vacuous: `V = 0`. Uses: Lemma 14.16, Lemma 14.7. -/
def Stmt : Prop :=
  ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (S : Matrix Λ Λ ℝ) (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω)
    (ℱ : Filtration ℝ≥0 mΩ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    (∀ s ω, (hermitianBM S W s ω).IsHermitian) →
  ∀ (sIn : ℝ≥0) (V : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ), sIn ≤ 1 →
    (∀ s, sIn ≤ s → Measurable[ℱ s] (hermitianBM S W s)) →
    Measurable[ℱ sIn] V → (∀ ω, (V ω).IsHermitian) →
    M4.IsInputPath ℱ S W (fun s ω => hermitianBM S W s ω - V ω) sIn 1 ∅

end QD.M9SelectionremarkClaim
