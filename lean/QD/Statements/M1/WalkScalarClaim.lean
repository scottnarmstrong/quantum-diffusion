module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `WalkScalarClaim`: scalar bounds of the walk resolvent: the exact statement

Source: §5.2
(the setting, the claims ).
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.WalkScalarClaim

/-- **Text claim `WalkScalarClaim`** (scalar bounds which distinguish the two choices of signs), §5.2.

Setting: a compact interval `I = [a, b] ⊂ (-2, 2)`; parameters `z = E ± iη` with `E ∈ I`, `η ∈ [0, 1]`, upper
(`up = true`) or lower; at `η = 0` the boundary value. The semicircle value `m = msc(z)` is `scStieltjes z` for `η > 0` (Stieltjes
transform, read only off the real axis) and `mscBoundary E = msc(E + i0)`, resp. its conjugate `msc(E - i0)`, for `η = 0`.
`λ = (msc(z₁) msc(z₂))⁻¹` (`walkLambda`), `h = (τ + η)^{-1/2}` (`heightLength`), `K_s = (λ - sS)⁻¹` (`walkKernel`),
`Δ = (z₁ - z₂)/(2i)` and `v_* = (msc(z₁) - msc(z₂))/(2i)` (upper first). Constants `c, C > 0` depend only on `I` (the convention of
§5.2; nothing here depends on `c_*`): `∀ a b, ∃ c C`, before everything else.

Clause map (paper clause; Lean form):
* "`|Im msc(z)| ≍ 1`": `c ≤ |Im m| ≤ C`.
* "`|msc(z)|^{-2} = 1 + η/|Im msc(z)|`": `(‖m‖²)⁻¹ = 1 + η/|Im m|`.
* "Thus `|msc(z)| ≤ 1`, `|λ| ≥ 1 + η` and `|s/λ| ≤ exp(-c/h²)`": for every pair, `s ∈ [0,1]`, `τ + η > 0`.
* "Since `2S - Id` is symmetric and stochastic by (C3), `0 ⪯ S ⪯ Id` and `‖K_s‖ ≤ h²`": for the walk of a box under (C3):
  `S ⪰ 0`, `1 - S ⪰ 0` (as complex matrices), and for every pair with `τ + η > 0`: `λ - sS` invertible (added: `K_s` is a genuine
  inverse, not Lean's junk) and `‖K_s‖ ≤ h²`.
* "For opposite signs … `λ = 1 + Δ/v_*`, with `Re v_* ≥ c`": `v_* ≠ 0`, `λ = 1 + Δ/v_*`, `c ≤ Re v_*`; added `|v_*| ≤ C`
  (used with `Re v_* ≥ c` at §6.2: "`Re v_* ≥ c` and `|v_*| ≤ C`").
* (5.8) (Lemma 6.2, §6.1): `∀ u ∈ [0,1], c(|Δ| + τ + 1 - u) ≤ |λ - su| ≤ C(|Δ| + τ + 1 - u)` (`≍`), for every `s ∈ [0,1]`.
* "if `η = 0` and `Δ ≠ 0`, the same inverse defines `K_1` for opposite signs" (proof of Lemma 6.2): `λ - S` invertible.
* (5.9), "uniformly in `0 ≤ s ≤ 1`", for equal signs: `|((Id - (s/λ)S)⁻¹)ₓᵧ| ≤ C exp(-c|x - y|_∞)`, with the
  inverse asserted to exist; also "`Re(s/λ) ≤ 1 - c`".

Uses: Lemma 5.5, Lemma 5.10, Lemma 5.8, Lemma 5.17, Proposition 5.9 (symbol comparisons and (5.9)),
Lemma 7.2 (`‖K_s^{++}‖ ≤ C` by (5.9)), §7.3.

Not vacuous: the hypotheses are a choice of `E ∈ I`, `η ∈ [0, 1]`, signs and `s`; the matrix clauses are read at genuine inverses
(asserted). -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    -- one parameter
    (∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ up : Bool,
      let z : ℂ := ⟨E, if up then η else -η⟩
      let m : ℂ := if 0 < η then scStieltjes z else if up then mscBoundary E else conj (mscBoundary E)
      c ≤ |m.im| ∧ |m.im| ≤ C ∧ (‖m‖ ^ 2)⁻¹ = 1 + η / |m.im| ∧ ‖m‖ ≤ 1) ∧
    -- two parameters at a common height
    (∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ up₁ up₂ : Bool,
      let z₁ : ℂ := ⟨E₁, if up₁ then η else -η⟩
      let z₂ : ℂ := ⟨E₂, if up₂ then η else -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else if up₁ then mscBoundary E₁ else conj (mscBoundary E₁)
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else if up₂ then mscBoundary E₂ else conj (mscBoundary E₂)
      let lam : ℂ := walkLambda m₁ m₂
      ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        let τ : ℝ := 1 - s
        let h : ℝ := heightLength τ η
        (0 < τ + η → 1 + η ≤ ‖lam‖ ∧ ‖(s : ℂ) / lam‖ ≤ Real.exp (-c / h ^ 2)) ∧
        -- the walk matrix of a box under (C3)
        (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
          ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
          ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
            let S := walkMatrix cf Λ
            (cplx S).PosSemidef ∧ (1 - cplx S).PosSemidef ∧
            (0 < τ + η → IsUnit (lam • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
              matOpNorm (walkKernel S s m₁ m₂) ≤ h ^ 2) ∧
            -- opposite signs: `K_1` exists at `η = 0`, `Δ ≠ 0`
            (up₁ = true → up₂ = false → η = 0 → specGap z₁ z₂ ≠ 0 →
              IsUnit (lam • (1 : Matrix Λ Λ ℂ) - cplx S)) ∧
            -- equal signs: (5.9)
            (up₁ = up₂ → IsUnit (1 - ((s : ℂ) / lam) • cplx S) ∧
              ∀ x y : Λ, ‖(1 - ((s : ℂ) / lam) • cplx S)⁻¹ x y‖ ≤ C * Real.exp (-c * (supDist x.1 y.1 : ℝ)))) ∧
        -- opposite signs: `λ = 1 + Δ/v_*`, `Re v_* ≥ c`, (5.8)
        (up₁ = true → up₂ = false →
          let Δ : ℂ := specGap z₁ z₂
          let vs : ℂ := vStarPair m₁ m₂
          vs ≠ 0 ∧ lam = 1 + Δ / vs ∧ c ≤ vs.re ∧ ‖vs‖ ≤ C ∧
            ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
              c * (‖Δ‖ + τ + 1 - u) ≤ ‖lam - s * u‖ ∧ ‖lam - s * u‖ ≤ C * (‖Δ‖ + τ + 1 - u)) ∧
        -- equal signs: `Re(s/λ) ≤ 1 - c`
        (up₁ = up₂ → ((s : ℂ) / lam).re ≤ 1 - c))

end QD.WalkScalarClaim
