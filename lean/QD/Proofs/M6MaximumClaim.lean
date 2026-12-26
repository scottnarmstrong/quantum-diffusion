module

public import QD.Statements.M6.M6MaximumClaim
public import QD.Statements.M2.M2Maximal

/-!
# Proof of `QD.M6MaximumClaim.Stmt` (`M6MaximumClaim`)

§10.4: Lemma 6.6 with the deterministic `b = a`, `v₀ = ∫ a` and `u` replaced by `u v₀^{1/2}`,
on the whole probability space.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Matrix Matrix.Norms.L2Operator NNReal ENNReal

namespace QD.M6MaximumClaim

theorem proof : QD.M2Maximal.Stmt → QD.M6MaximumClaim.Stmt := by
  intro hmax Ω mΩ P ℱ κ _ W hW m n _ _ _ _ B I hI s₀ s₁ a hs ha hpos hvar u hu
  have : IsProbabilityMeasure P := hW.1
  set v : ℝ := timeIntegral a s₀ s₁ with hv
  have h := hmax Ω mΩ P ℱ κ W hW m n B I hI s₀ s₁ (fun s _ => a s) (fun _ => v) hs
    (fun _ => measurable_const) measurable_const (fun _ => hpos)
    (hvar.mono fun ω hω => ⟨ha, le_rfl, hω⟩) (fun _ => u * √v) measurable_const
    (fun _ => mul_pos hu (Real.sqrt_pos.2 hpos)) Set.univ MeasurableSet.univ
  have hexp : -((u * √v) ^ 2) / (2 * v) = -(u ^ 2) / 2 := by
    rw [mul_pow, Real.sq_sqrt hpos.le]
    field_simp
  rw [Set.univ_inter, Measure.restrict_univ, lintegral_const, measure_univ, mul_one, hexp] at h
  exact h

end QD.M6MaximumClaim
