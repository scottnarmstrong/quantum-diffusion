module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Lemma 5.5: the exact statement

  
(Step 1 proves (5.13) and the spectral gap, Step 2 (5.14)).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M1Walk

/-- **Lemma 5.5**.

Setting (§5, §5.2). `Λ` is a cube of side `n` or a coordinate box of bounded aspect ratio, `n` its largest side: Lean
takes an aspect bound `A ≥ 1` and a box `Λ = box lo hi` with every side `≤ n` and `n ≤ A ·` every side (a cube of side `n` is the
case `A = 1`; `n` may be any number between the largest side and `A` times the smallest, which contains the paper's choice).
`c` satisfies (C3) with `c_* ∈ (0, 1/12]`, `S = walkMatrix c Λ`. The parameters `z₁, z₂` have real parts in `I = [a, b] ⊂ (-2, 2)`,
`|Im z₁| = |Im z₂| = η ∈ [0, 1]`, either signs (`up₁`, `up₂`), boundary values at `η = 0`; the semicircle values `m₁, m₂` are as in
`QD.WalkScalarClaim.Stmt`; `K_s = walkKernel S s m₁ m₂`, `h = (τ + η)^{-1/2}` with `τ + η > 0`. "In estimates requiring `h ≤ Cn`,
the fixed factor in this restriction" (§5.2): `C₀ > 0`, quantified before the constants.
Constants: `∀ c_* I A C₀, ∃ C c > 0` (depending only on these), and `C_m` as a function
of `m` (`∃ Cm : ℝ → ℝ`, i.e. `∀ m ∃ C_m`), all before `Λ, n, c`, the parameters, the time and the sites: uniform in the
conductances, `n`, `M` and the times.

Clause map (paper clause; Lean form; difference and reason):
* (5.10) (Lemma 5.5), "for every integer `k ≥ 1` and `x, y ∈ Λ`": `(S^k)ₓᵧ ≤ C((1+k)^{-3/2} + n^{-3}) exp(-c|x-y|²_∞/k)`.
* (5.11), "for `K_s` with `h ≤ Cn` and either choice of signs": `|(K_s)ₓᵧ| ≤ C/(1+|x-y|_∞) exp(-c|x-y|_∞/h)`.
  Added conclusion: `λ - sS` is invertible (`K_s` is a genuine inverse; `WalkScalarClaim`).
* (5.12): `‖K_s‖_{1→2} + ‖K_s‖_{2→∞} ≤ C√h`, written for every column `y` and row `x` (the largest column and
  row Euclidean norms).
* "For every fixed `m ≥ 0`, the absolute row and column sums of `((|x-y|_∞/h)^m (K_s)ₓᵧ)` are at most `C_m h²`": real
  `m ≥ 0` (real power), `C_m = Cm m`.
* Added conclusions (proved in the proof and reused):
  - (5.13) (Step 1, proof of Lemma 5.5), for every coordinate box `Q = box lo' hi' ⊆ Λ` with sides `≤ R` and every complex `f`:
    `∑_{x∈Q} |fₓ - f_Q|² ≤ C R² ∑_{x,y∈Q} Sₓᵧ |fₓ - f_y|²`. Used by Lemma 5.15, Lemma 5.6,
    `M1NormsClaim` (§5.5).
  - The spectral gap, "`Id - S` … is bounded below by `c n^{-2} Id` on `𝟙^⊥`": `c n^{-2} ‖f‖² ≤ Re⟨f, (1 - S) f⟩` for
    `∑ f = 0`. (The kernel being the constants follows.) Used by `M1NormsClaim`, `EnergyFormClaim`.
  - (5.14) (Step 2 ): `‖S^k eₓ‖₂ ≤ C((1+k)^{-3/4} + n^{-3/2})` for every `k ≥ 0`. Used by Lemma 5.6.

Uses: Lemma 5.6, Lemma 5.15 ((5.13)), Lemma 5.16, Lemma 9.13, Lemma 16.5
(kernel summed over shells, `J ≤ n`), Lemma 7.11 (moments `0 ≤ j ≤ 200` and Schur),
Lemma 8.17 and §8.3, §13.2, §7.4 ((5.12) with `h ≤ n`), §10.1, §18.1
((5.11) with `h ≤ Cn`, `h ≤ n`), §14.13, Lemma 13.10, Lemma 13.9, Proposition 13.2, Proposition 10.3, Proposition 10.1, Lemma 18.4.

Not vacuous: the hypotheses are satisfiable (a cube, any (C3) field, `E ∈ I`, `η = 1`, `s = 0`, `h = 1 ≤ C₀ n` for `n ≥ 1/C₀`); no
junk value (`λ - sS` invertible is a conclusion; the means `f_Q` are over nonempty boxes). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ A : ℝ, 1 ≤ A →
  ∀ C₀ : ℝ, 0 < C₀ →
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ Cm : ℝ → ℝ,
  ∀ Λ : Finset (Fin 3 → ℤ), ∀ lo hi : Fin 3 → ℤ, ∀ n : ℕ,
    lo ≤ hi → Λ = box lo hi → (∀ i, boxSide lo hi i ≤ n) → (∀ i, (n : ℝ) ≤ A * boxSide lo hi i) →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    let S := walkMatrix cf Λ
    -- (5.10)
    (∀ k : ℕ, 1 ≤ k → ∀ x y : Λ,
      (S ^ k) x y ≤ C * ((1 + (k : ℝ)) ^ (-(3 / 2 : ℝ)) + (n : ℝ) ^ (-(3 : ℝ))) *
        Real.exp (-c * (supDist x.1 y.1 : ℝ) ^ 2 / k)) ∧
    -- (5.14)
    (∀ k : ℕ, ∀ x : Λ,
      √(∑ y, ((S ^ k) y x) ^ 2) ≤ C * ((1 + (k : ℝ)) ^ (-(3 / 4 : ℝ)) + (n : ℝ) ^ (-(3 / 2 : ℝ)))) ∧
    -- (5.13) on coordinate boxes `Q ⊆ Λ`
    (∀ Q : Finset (Fin 3 → ℤ), ∀ lo' hi' : Fin 3 → ℤ, lo' ≤ hi' → Q = box lo' hi' → Q ⊆ Λ →
      ∀ R : ℝ, (∀ i, (boxSide lo' hi' i : ℝ) ≤ R) → ∀ f : Λ → ℂ,
        let fQ : ℂ := (∑ y : Λ with y.1 ∈ Q, f y) / (Q.card : ℂ)
        ∑ x : Λ with x.1 ∈ Q, ‖f x - fQ‖ ^ 2 ≤
          C * R ^ 2 * ∑ x : Λ with x.1 ∈ Q, ∑ y : Λ with y.1 ∈ Q, S x y * ‖f x - f y‖ ^ 2) ∧
    -- the spectral gap on `𝟙^⊥`
    (∀ f : Λ → ℂ, ∑ x, f x = 0 →
      c * (n : ℝ) ^ (-(2 : ℝ)) * ∑ x, ‖f x‖ ^ 2 ≤ (star f ⬝ᵥ ((1 - cplx S) *ᵥ f)).re) ∧
    -- the resolvent of the walk, either choice of signs
    ∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ up₁ up₂ : Bool,
    ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 < (1 - s) + η →
      let z₁ : ℂ := ⟨E₁, if up₁ then η else -η⟩
      let z₂ : ℂ := ⟨E₂, if up₂ then η else -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else if up₁ then mscBoundary E₁ else conj (mscBoundary E₁)
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else if up₂ then mscBoundary E₂ else conj (mscBoundary E₂)
      let K := walkKernel S s m₁ m₂
      let h : ℝ := heightLength (1 - s) η
      h ≤ C₀ * n →
      IsUnit (walkLambda m₁ m₂ • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
      -- (5.11)
      (∀ x y : Λ, ‖K x y‖ ≤ C / (1 + (supDist x.1 y.1 : ℝ)) * Real.exp (-c * (supDist x.1 y.1 : ℝ) / h)) ∧
      -- (5.12)
      (∀ x y : Λ, √(∑ w, ‖K w y‖ ^ 2) + √(∑ w, ‖K x w‖ ^ 2) ≤ C * √h) ∧
      -- the moments
      (∀ m : ℝ, 0 ≤ m →
        (∀ x : Λ, ∑ y, ((supDist x.1 y.1 : ℝ) / h) ^ m * ‖K x y‖ ≤ Cm m * h ^ 2) ∧
        (∀ y : Λ, ∑ x, ((supDist x.1 y.1 : ℝ) / h) ^ m * ‖K x y‖ ≤ Cm m * h ^ 2))

end QD.M1Walk
