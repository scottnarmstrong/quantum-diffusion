module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Defs.Model.Semicircle

/-!
# Claim `M7aInversesClaim` (bounds on the inverses on a doubling interval): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M7aInversesClaim

/-- **Claim `M7aInversesClaim`**, proof of Lemma 11.3 (Step 2 of the proof of Lemma 11.3; with
(11.8) §11.2 and (11.9); reused in Proposition 11.5).

Clause map (paper clause; Lean form; difference and reason):

* Setting: `0 < c_* ≤ 1/12`, `I = [a, b] ⊂ (-2, 2)`, a cube with a field satisfying (C3), `S = walkMatrix c Λ`; upper parameters
  `z₁, z₂` with real parts in `I` and common imaginary part `0 ≤ η ≤ 1` (the section has `η ≤ J^{-10}`, §11; clause (f) is
  false for large `η`); `m(z) = msc(z)` (`mscBoundary` at `η = 0`); the opposite-sign
  reference `K⁺_s = walkKernel S s m(z₁) conj(m(z₂))` and the equal-sign reference `K⁺⁺_s = walkKernel S s m(z₁) m(z₂)`;
  `h(s) = (1 - s + η)^{-1/2}`. A doubling interval beginning at `s₀`: `s₀ ≤ s ≤ s'` with `h(s') ≤ 2 h(s₀)`, `s' ≤ 1`,
  `1 - s' + η > 0`.
* (a) "`s' - s ≤ 3(τ+η)/4`".
* (b) "`‖K_s‖ ≤ h²`, by `|msc(z)|^{-2} = 1 + η/Im msc(z)`": `K⁺_s` exists (`IsUnit` of `λ - sS`) and `‖K⁺_s‖ ≤ h(s)²`.
  Stated for the pair `(z₁, z̄₂)` of two upper parameters with a common imaginary part (the paper writes it for one upper parameter;
  the users take all pairs, §11).
* (c) "The small distance threshold therefore bounds both inverses in (11.1), with `S` on either side": if
  `h(s)^{-2}‖X - K_s‖ ≤ ε₂` ((11.8)) for `K_s ∈ {K⁺_s, K⁺⁺_s}`, then `1 - (s'-s)XS`, `1 - (s'-s)SX` are invertible
  with inverses of norm at most `C`.
* (d) "At a real parameter ... `τ'‖𝒴 - K⁺_{s'}‖ ≤ Cε₂`. Since `‖τ'K⁺_{s'}(1-S)‖ ≤ τ'`, both inverses with `τ'𝒴(1-S)` or
  `τ'(1-S)𝒴` added to `1` are bounded": `η = 0`, `z₁ = z₂ = E`, `𝒴 = continuation S (s'-s) X`, `τ' = 1 - s'`; the bounds as
  stated, with invertibility added.
* (e) "inverse Jacobian `(1 - τX⁺⁺S)⁻¹` of norm at most two by (11.9)": with `‖K⁺⁺_s‖ ≤ C` (bulk bound, stated)
  and `τ = 1 - s ≤ τ₀` (`CJ^{-2}` there), `h^{-2}‖X - K⁺⁺_s‖ ≤ ε₂` gives `1 - τXS` invertible with inverse of norm at most `2`.
* (f) "`|Δ + τ'v_*| ≥ c(|Δ| + τ')`, since `Re Δ ≥ 0`, `Re v_* ≥ c` and `|v_*| ≤ C` in the bulk": for `Δ = specGap z₁ z̄₂`,
  `v_* = vStarPair m(z₁) conj(m(z₂))` and every `τ' ≥ 0`.
* Constants: `c, C, ε₂⁰, τ₀` depend only on `c_*` and `I`; "`ε₂` sufficiently small": `∀ ε₂ ≤ ε₂⁰`.

Uses: Lemma 11.3 steps 2-4, Proposition 11.5 (the bounded inverses of the coefficients).

Not vacuous: `X = K_s`.

Words of the proof: spectral theorem for `S` with spectrum in `[0, 1]`; Neumann series; inverse difference formula;
triangle inequality. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ c C ε₂₀ τ₀ : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε₂₀ ∧ 0 < τ₀ ∧
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (η : ℝ) (z₁ z₂ : ℂ), 0 ≤ η → η ≤ 1 → z₁.im = η → z₂.im = η → z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b →
    let S := walkMatrix cf Λ
    let msc : ℂ → ℂ := fun z => if 0 < z.im then scStieltjes z else mscBoundary z.re
    let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
    let Kp : ℝ → Matrix Λ Λ ℂ := fun t => walkKernel S t (msc z₁) (conj (msc z₂))
    let Kpp : ℝ → Matrix Λ Λ ℂ := fun t => walkKernel S t (msc z₁) (msc z₂)
    -- (f) the trace multipliers
    (∀ τ' : ℝ, 0 ≤ τ' →
      c * (‖specGap z₁ (conj z₂)‖ + τ') ≤ ‖specGap z₁ (conj z₂) + τ' * vStarPair (msc z₁) (conj (msc z₂))‖) ∧
    ∀ s₀ s s' : ℝ, 0 ≤ s₀ → s₀ ≤ s → s ≤ s' → s' ≤ 1 → 0 < 1 - s' + η → hgt s' ≤ 2 * hgt s₀ →
      -- (a)
      s' - s ≤ 3 * (1 - s + η) / 4 ∧
      -- (b) and the bulk bound for equal signs
      IsUnit (walkLambda (msc z₁) (conj (msc z₂)) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
      matOpNorm (Kp s) ≤ hgt s ^ 2 ∧
      IsUnit (walkLambda (msc z₁) (msc z₂) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
      matOpNorm (Kpp s) ≤ C ∧
      -- (c) both inverses of the continuation
      (∀ X : Matrix Λ Λ ℂ, (hgt s ^ 2)⁻¹ * matOpNorm (X - Kp s) ≤ ε₂ ∨ (hgt s ^ 2)⁻¹ * matOpNorm (X - Kpp s) ≤ ε₂ →
        IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S)) ∧ IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx S * X)) ∧
        matOpNorm (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))⁻¹ ≤ C ∧
        matOpNorm (1 - ((s' - s : ℝ) : ℂ) • (cplx S * X))⁻¹ ≤ C) ∧
      -- (e) the inverse Jacobian of the repeated trace equation
      (1 - s ≤ τ₀ → ∀ X : Matrix Λ Λ ℂ, (hgt s ^ 2)⁻¹ * matOpNorm (X - Kpp s) ≤ ε₂ →
        IsUnit (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S)) ∧ matOpNorm (1 - ((1 - s : ℝ) : ℂ) • (X * cplx S))⁻¹ ≤ 2) ∧
      -- (d) at a real parameter
      (η = 0 → z₁ = z₂ → ∀ X : Matrix Λ Λ ℂ, (hgt s ^ 2)⁻¹ * matOpNorm (X - Kp s) ≤ ε₂ →
        let τ' : ℝ := 1 - s'
        let 𝒴 := continuation S (s' - s) X
        τ' * matOpNorm (𝒴 - Kp s') ≤ C * ε₂ ∧
        matOpNorm ((τ' : ℂ) • (Kp s' * (1 - cplx S))) ≤ τ' ∧
        IsUnit (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S))) ∧ IsUnit (1 + (τ' : ℂ) • ((1 - cplx S) * 𝒴)) ∧
        matOpNorm (1 + (τ' : ℂ) • (𝒴 * (1 - cplx S)))⁻¹ ≤ C ∧
        matOpNorm (1 + (τ' : ℂ) • ((1 - cplx S) * 𝒴))⁻¹ ≤ C)

end QD.M7aInversesClaim
