module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band

/-!
# Corollary 12.2 (Two imaginary parts): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Twoheights

/-- **Corollary 12.2** (proof §12.2).

Clause map (paper clause; Lean form; difference and reason):

* "assume separately the hypotheses of Proposition 11.1 at length `J` on the same input path": the constants and their
  order, the cube, the field, `M6.IsInitialSetup ν₀ J n M`, the grids, the Brownian family and the input path from `s_J` to time
  one, all as in `QD.Propagation.Stmt`; the two parameters `zᵢ = E + iηᵢ` each with its adjoint and repetition (`Uᵢ = [zᵢ]`,
  `M6.IsInitialParams J n [zᵢ]`), each with its own grid `𝒢ᵢ` and error `μᵢ ≤ μ₀`, and the initial events
  `Initᵢ = M6.InitialEstimateUpper ... [zᵢ] (H'_{s_J})`.
* "Let `2J² ≤ h_* ≤ n`", "the same bulk real part" `E ∈ I`, "imaginary parts in `[n^{-2}, h_*^{-10}]`".
* "On the intersection of the two events of that proposition": the events are not definitions; the proof ends with "The two
  applications ... have joint conditional failure at most `2exp(-J^{0.00003})`". The conclusion is the conditional failure bound:
  for `A ∈ ℱ_{s_J}`, `P(A ∩ Init₁ ∩ Init₂ ∩ ¬Good) ≤ 2exp(-J^{0.00003}) P(A)`.
* "every block of the two resolvents at time one differs by at most `3h_*^{-1/4}`": `Good` asserts upper solutions at time one
  for both parameters and, for every choice of them, `‖(G_1(z₁) - G_1(z₂))_{xy}‖ ≤ 3h_*^{-1/4}` at all sites.

Uses: Lemma 14.19 (proof of Lemma 14.7), `l.M9.*`, `l.M10.*` (blocks at two heights).

Not vacuous: as Proposition 11.1.

Words of the proof: lengths at `s = 1 - h_*^{-2}`; item (i) and Proposition 11.6 (blocks, inverses `≤ 2R`); (11.13);
Proposition 12.1; Proposition 11.6 from `s` to one; union of two failures. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ Cgrid : ℝ, 0 < Cgrid → ∀ Cemp : ℝ, 0 < Cemp →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∃ Cd₀ : ℝ, ∀ Cd : ℝ, Cd₀ ≤ Cd → 100 ≤ Cd →
  ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧
  ∃ Cfam₀ : ℕ → ℝ,
  ∀ further : List (ℕ × ℝ), (∀ F ∈ further, qStar ≤ F.1 ∧ Cd ≤ F.2 ∧ Cfam₀ F.1 ≤ F.2) →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ hstar : ℝ, 2 * J ^ 2 ≤ hstar → hstar ≤ n →
  ∀ (E η₁ η₂ : ℝ), E ∈ Set.Icc a b →
    (n : ℝ) ^ (-2 : ℝ) ≤ η₁ → η₁ ≤ hstar ^ (-10 : ℝ) → (n : ℝ) ^ (-2 : ℝ) ≤ η₂ → η₂ ≤ hstar ^ (-10 : ℝ) →
    M6.IsInitialParams J n [(⟨E, η₁⟩ : ℂ)] → M6.IsInitialParams J n [(⟨E, η₂⟩ : ℂ)] →
  ∀ 𝒢₁ 𝒢₂ : Finpartition Λ, (M3.gridDiameter 𝒢₁ : ℝ) ≤ Cgrid * J → (M3.gridDiameter 𝒢₂ : ℝ) ≤ Cgrid * J →
  ∀ μ₁ μ₂ : ℝ, 0 < μ₁ → μ₁ ≤ μ₀ → 0 < μ₂ → μ₂ ≤ μ₀ →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sJ : ℝ≥0), (sJ : ℝ) = timeOf J →
  ∀ H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
    IsBrownianInterval ℱ (walkMatrix c Λ) W H' sJ 1 → (∀ ω, IsRangeOne (H' sJ ω)) →
    let S := walkMatrix c Λ
    let z₁ : ℂ := ⟨E, η₁⟩
    let z₂ : ℂ := ⟨E, η₂⟩
    let Init : Ω → Prop := fun ω =>
      M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ₁ 𝒢₁ [z₁] (H' sJ ω) ∧
      M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ₂ 𝒢₂ [z₂] (H' sJ ω)
    let Good : Ω → Prop := fun ω =>
      (∃ g₁ g₂ : Λ → ℂ, IsUpperSolution (H' 1 ω) S 1 z₁ g₁ ∧ IsUpperSolution (H' 1 ω) S 1 z₂ g₂) ∧
      ∀ g₁ g₂ : Λ → ℂ, IsUpperSolution (H' 1 ω) S 1 z₁ g₁ → IsUpperSolution (H' 1 ω) S 1 z₂ g₂ →
        ∀ x y : Λ, matOpNorm (block (shiftedResolvent (H' 1 ω) S 1 z₁ g₁ - shiftedResolvent (H' 1 ω) S 1 z₂ g₂) x y) ≤
          3 * hstar ^ (-(1 / 4 : ℝ))
    ∀ A : Set Ω, MeasurableSet[ℱ sJ] A →
      P (A ∩ {ω | Init ω ∧ ¬ Good ω}) ≤ ENNReal.ofReal (2 * Real.exp (-(J ^ (0.00003 : ℝ)))) * P A

end QD.Twoheights
