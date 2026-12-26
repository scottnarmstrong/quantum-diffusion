module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Claim `M2UncenteredClaim` (sums of the uncentered comparison matrix; no same-sign cancellation): the exact
statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M2UncenteredClaim

/-- **Claim `M2UncenteredClaim`**, §6.2 to §6.3.

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field, a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`, `M ≥ 1`; the
  bulk interval `I = [a, b] ⊂ (-2, 2)`; constants are not involved.
* (a) "For the uncentered `C_{τ'}`, the two sums of a difference at fixed spectral parameters and horizon are therefore both
  `α_{τ'}τ'𝒬(v₂ - v₁)/(Δ + τ'v_*)`, where `v₁, v₂` are the initial and final trace data": the opposite-sign pair of
  §6.2 written as in `QD.M1Sums.Stmt` (`z₁ = E₁ + iη`, `z₂ = E₂ - iη`, `η ∈ [0, 1]`, `msc` by `scStieltjes` or the
  boundary values at `η = 0`); a horizon `s' ≤ 1`, `τ' = 1 - s'`, `|Δ| + τ' > 0`; two data `(vᵢ, Xᵢ)` at times
  `sᵢ ∈ [0, s']` satisfying the Ward pair (`QD.WardPair S (1 - sᵢ) Δ vᵢ Xᵢ`, the hypothesis of the continuation lemma's data,
  (5.19)) whose continuations to `s'` exist (`IsUnit (1 - (s' - sᵢ)XᵢS)`), `𝒴ᵢ = QD.continuation S (s' - sᵢ) Xᵢ`,
  `Tᵢ = QD.transformT 𝒬 τ' Δ v_* vᵢ`; conclusion: `D = C_{τ'}(v₂, 𝒴₂) - C_{τ'}(v₁, 𝒴₁)` (`QD.centredC`) has
  `D𝟙 = Dᵗ𝟙 = α_{τ'}τ'/(Δ + τ'v_*) · 𝒬(v₂ - v₁)`.
* (b) "There is no corresponding cancellation for two parameters of the same sign. For example, take `s' = s < 1`, a repeated
  upper parameter with `η > 0` and zero input": `s ∈ [0, 1)`, `Im z > 0` (the example needs no bulk condition; more general),
  inputs `r P_x` along the direction `P_x` (`QD.siteProj M x`), `r ∈ ℝ`, and `g r` the upper solution
  (`QD.IsUpperSolution (r P_x) S s z (g r)` for all `r`, unique and existing by Proposition 5.1; the hypothesis is
  satisfiable),
  `G r = QD.shiftedResolvent (r P_x) S s z (g r)`, `X r = 𝒳(G r, G r)` (`QD.twoRes`, `s' = s`, so `𝒴 = X`).
  - "The resolvent is scalar, with `g_y = τ^{-1/2} msc(z/√τ)` at every `y`": `g 0 = const γ`, `γ = τ^{-1/2} msc(z/√τ)`.
  - "On varying the input in the direction `P_x` it stays diagonal with scalar blocks": `G r = QD.orbDiag f` for some `f`.
  - "At zero input (6.6) gives `ġ = -g_x²(Id - τg_x²S)^{-1}e_x`, `Ẋ𝟙 = Ẋᵗ𝟙 = 2g_xġ`": the inverse exists (asserted,
    so no junk), `g` and `X` (entrywise) are differentiable at `r = 0` with these derivatives.
  - "On a cube with more than one site `ġ` is nonconstant": `2 ≤ |Λ| → ∃ y y', ġ y ≠ ġ y'`.
* Not written: "For a same-sign pair the distance of (5.28) measures an increment of `𝒴` by `(τ' + η)‖δ𝒴‖`" (§6.3) is
  the definition `QD.distSame` (§5), not a claim.

Satisfiable and not vacuous: (a) `X₁ = X₂ = 0`, `v₁ = v₂ = 0`; (b) the upper solution exists for every Hermitian input
(Proposition 5.1), and every derivative is asserted to exist.

Uses: Used in the paper's discussion of Lemma 10.7
(§10, differences of uncentered matrices).

Words of the paper's justification: (a) from Lemma 6.3 (`C°_{τ'}` has zero sums) and `Tᵗ𝟙 = 𝟙 + τ'/(Δ + τ'v_*) 𝒬(v -
v_*𝟙)`;
(b) `S𝟙 = 𝟙`; (6.6); `Id - τg_x²S` maps constants to constants. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    let S := walkMatrix c Λ
    -- (a)
    (∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
      ∀ (𝒢 : Finpartition Λ) (E₁ E₂ η : ℝ), E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
      ∀ s' : ℝ, s' ≤ 1 →
        let 𝒬 := cellAverage 𝒢
        let z₁ : ℂ := ⟨E₁, η⟩
        let z₂ : ℂ := ⟨E₂, -η⟩
        let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
        let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
        let Δ : ℂ := specGap z₁ z₂
        let vs : ℂ := vStarPair m₁ m₂
        let τ' : ℝ := 1 - s'
        0 < ‖Δ‖ + τ' →
        ∀ (s₁ s₂ : ℝ) (v₁ v₂ : Λ → ℂ) (X₁ X₂ : Matrix Λ Λ ℂ),
          0 ≤ s₁ → s₁ ≤ s' → 0 ≤ s₂ → s₂ ≤ s' →
          WardPair S (1 - s₁) Δ v₁ X₁ → WardPair S (1 - s₂) Δ v₂ X₂ →
          IsUnit (1 - ((s' - s₁ : ℝ) : ℂ) • (X₁ * cplx S)) → IsUnit (1 - ((s' - s₂ : ℝ) : ℂ) • (X₂ * cplx S)) →
          let D := centredC S τ' (continuation S (s' - s₂) X₂) (transformT 𝒬 τ' Δ vs v₂) -
            centredC S τ' (continuation S (s' - s₁) X₁) (transformT 𝒬 τ' Δ vs v₁)
          let w : Λ → ℂ := (alphaTau τ' Δ vs * τ' / (Δ + τ' * vs)) • (𝒬 *ᵥ (v₂ - v₁))
          D *ᵥ (fun _ => 1) = w ∧ Dᵀ *ᵥ (fun _ => 1) = w) ∧
    -- (b)
    ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (z : ℂ) (x : Λ), 0 ≤ s → s < 1 → 0 < z.im →
    ∀ g : ℝ → Λ → ℂ, (∀ r : ℝ, IsUpperSolution ((r : ℂ) • siteProj M x) S s z (g r)) →
      let τ : ℝ := 1 - s
      let G : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun r => shiftedResolvent ((r : ℂ) • siteProj M x) S s z (g r)
      let γ : ℂ := ((τ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * scStieltjes (z / ((√τ : ℝ) : ℂ))
      let K : Matrix Λ Λ ℂ := 1 - ((τ : ℂ) * γ ^ 2) • cplx S
      let gdot : Λ → ℂ := -(γ ^ 2) • (K⁻¹ *ᵥ Pi.single x 1)
      (g 0 = fun _ => γ) ∧ (∀ r, ∃ f : Λ → ℂ, G r = orbDiag f) ∧ IsUnit K ∧
      HasDerivAt g gdot 0 ∧
      (∃ Xdot : Matrix Λ Λ ℂ, HasDerivAt (fun r => (twoRes (G r) (G r) : Λ → Λ → ℂ)) (Xdot : Λ → Λ → ℂ) 0 ∧
        Xdot *ᵥ (fun _ => 1) = (2 * γ) • gdot ∧ Xdotᵀ *ᵥ (fun _ => 1) = (2 * γ) • gdot) ∧
      (2 ≤ Fintype.card Λ → ∃ y y' : Λ, gdot y ≠ gdot y')

end QD.M2UncenteredClaim
