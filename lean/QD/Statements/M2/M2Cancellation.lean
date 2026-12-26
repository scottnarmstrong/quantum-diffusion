module

public import QD.Defs.M2.Ito
public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Lemma 6.3 (Cancellation at each root): the exact statement

The transforms are differentiated as functions of the pair `(v, 𝒴)` in the real normed space `(Λ → ℂ) × (Λ → Λ → ℂ)` (matrices
read in the Pi type with `Matrix.of.symm`, back with `Matrix.of`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M2Cancellation

/-- **Lemma 6.3** (setting §6.1 to §6.2; proof Lemma 6.3).

Clause map (paper clause; Lean form; difference and reason):

* Reading: every assertion is about the coefficients at a fixed time (zero sums of a matrix, of a martingale coefficient, of a
  root drift), so the statement is deterministic: a time `t ∈ [0, s']`, a Hermitian input `H` (the value of the Brownian input at
  that time; every Hermitian matrix occurs), and the coefficients given by Lemma 6.1/Lemma 6.2 as functions of
  `(H, t)` (the Defs `QD.traceCoeff`, `QD.rootTraceDrift`, `QD.pairNoise`, `QD.pairRootDrift`, `QD.inputTraceDrift`,
  `QD.inputDrift`). No stochastic hypothesis is needed and none is written (more general).
* "Under the hypotheses of Lemma 6.2": standing assumptions ((C3), cube, `S = QD.walkMatrix c Λ`, `M ≥ 1`, bulk
  `I = [a, b]`, `η ∈ [0, 1]`); "an opposite-sign pair, upper first" (§6.2): `z₁` with `Im z₁ = η` and `z₂ = w̄₂` with
  `Im w₂ = η`; the branches `g₁` at `z₁` and `h₂` at `w₂` (`QD.IsUpperSolution` for `η > 0`, `QD.IsPositiveBranch` at `η = 0`),
  `IsUnit (1 - τX⁺⁺S)` for each (`τ = 1 - t`); `G₁ = QD.shiftedResolvent H S t z₁ g₁` and the lower resolvent
  `G₂ = QD.shiftedResolvent H S t w̄₂ h̄₂` (`= G(w₂)^*`); a deterministic horizon `s' ∈ [t, 1]`, `τ' = 1 - s'`;
  the continuation exists:
  `IsUnit (1 - (s' - t)XS)`; `𝓡, 𝓡', 𝒴` ((6.7)).
* Data of §6.2: `Δ = QD.specGap z₁ z₂`, `v = QD.traceGap g₁ ḡ₂` (`g(z₂) = h̄₂`), `msc(z₁)`, `msc(z₂)` (the
  boundary values at `η = 0`), `v_* = QD.vStarPair`; "Suppose `|Δ| + τ' > 0`": hypothesis; `𝒬 = QD.cellAverage 𝒢` for a
  partition `𝒢` of `Λ`; `T = QD.transformT 𝒬 τ' Δ v_* v`, `α_{τ'} = QD.alphaTau`.
* The three matrices, as functions `Φ` of `(v, 𝒴)`: `Φ₁ = C°_{τ'}` (`QD.centredCirc`), `Φ₂ = 𝒞_{τ'} - α_{τ'}diag(Tᵗ𝟙)`
  (`QD.comparisonC T (QD.transfer S τ' 𝒴)`), "wherever defined": if `IsUnit (Id + τ'𝒴(Id - S))`; `Φ₃ = 𝒰_{τ'}` (`QD.formU`)
  "at a real conjugate pair" (`η = 0`, `Re z₁ = Re w₂`), "for invertible `T`": if `IsUnit T` and `τ' > 0` (then
  `Id - S + τ'TᵗT` is invertible: asserted as a conclusion, so `formU` is not read through a junk inverse).
* Conclusions for each applicable `Φ` at `p₀ = (v, 𝒴)`: "has zero row and column sums" (`QD.HasZeroSums`); `Φ` is `C²` near `p₀`
  (asserted, the Itô terms read `fderiv`); "So do each martingale coefficient": for every direction `ι`,
  `DΦ(p₀)[q_ι]` with `q_ι = ((f_ι(G₁) - f_ι(G₂))/(2i), 𝓡N_ι𝓡')`; "and the drift of each root, including all terms of the Itô
  formula
  in `(v, 𝒴)`": for every root `b`, `DΦ(p₀)[d_b] + ½∑_{ι∈b} D²Φ(p₀)[q_ι, q_ι]` with
  `d_b = ((f^dr_b(G₁) - f^dr_b(G₂))/(2i), 𝓡(Ψ_b + (s'-t)∑_{ι∈b}N_ιS𝓡N_ι)𝓡')`; "The same holds for derivatives in Hermitian input
  directions": for every Hermitian `H₁`, `DΦ(p₀)[e_{H₁}]` with `e_{H₁} = ((f_dr(G₁) - f_dr(G₂))/(2i), 𝓡(𝒳(Ġ₁, G₂) + 𝒳(G₁,
  Ġ₂))𝓡')`,
  `f_dr`, `Ġᵢ` of (6.6) with `H'_dr = H₁`.
* "and differences at fixed spectral parameters and horizon": not written separately: the difference of two values of the same
  map at the same parameters and horizon has zero sums because each has (`QD.HasZeroSums` is closed under subtraction), and the
  statement is for every datum.

Satisfiable and not vacuous: the branch exists (Proposition 5.1); at `t = s'` the continuation is `X`; all hypotheses are
invertibilities the paper presupposes.

Uses: Lemma 10.7 (Step 2: noise coefficients and group drifts of `C°_{τ'}` and `𝒞_{τ'}`), §7.1 (centered
increments of a group of roots have `Y𝟙 = Yᵗ𝟙 = 0`).

Words of the paper's proof: replace `τS`, `(s'-s)S` by `𝒮₀`, `𝒮₁` with `𝒮₀ - 𝒮₁ = τ'S`; Lemma 5.8 and (5.34);
`u = f = 𝟙` in (6.12); the family `𝒮₀ = τS - rS_b`, `𝒮₁ = (s'-s)S - rS_b`; the generator `∂_r + ½∑_{ι∈b}∂²_{V_ι}`
applied to identically vanishing sums; `∑_b S_b = S`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M → ∀ (𝒢 : Finpartition Λ) (z₁ w₂ : ℂ),
    z₁.re ∈ Set.Icc a b → w₂.re ∈ Set.Icc a b → 0 ≤ z₁.im → z₁.im ≤ 1 → w₂.im = z₁.im →
  ∀ (t s' : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁ h₂ : Λ → ℂ),
    0 ≤ t → t ≤ s' → s' ≤ 1 → H.IsHermitian →
    let S := walkMatrix c Λ
    let η := z₁.im
    let Gup : ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z g => shiftedResolvent H S t z g
    (∀ zg ∈ [(z₁, g₁), (w₂, h₂)],
      (if 0 < η then IsUpperSolution H S t zg.1 zg.2 else IsPositiveBranch H S t zg.1.re zg.2) ∧
      IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (Gup zg.1 zg.2) (Gup zg.1 zg.2) * cplx S))) →
    let z₂ := conj w₂
    let G₁ := Gup z₁ g₁
    let G₂ := shiftedResolvent H S t z₂ (fun x => conj (h₂ x))
    let X := twoRes G₁ G₂
    IsUnit (1 - ((s' - t : ℝ) : ℂ) • (X * cplx S)) →
    let R := contFactorLeft S (s' - t) X
    let R' := contFactorRight S (s' - t) X
    let Y := continuation S (s' - t) X
    let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary z₁.re
    let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary w₂.re)
    let Δ := specGap z₁ z₂
    let vs := vStarPair m₁ m₂
    let v := traceGap g₁ (fun x => conj (h₂ x))
    let τ' : ℝ := 1 - s'
    let 𝒬 := cellAverage 𝒢
    0 < ‖Δ‖ + τ' →
    let Tf : (Λ → ℂ) → Matrix Λ Λ ℂ := fun u => transformT 𝒬 τ' Δ vs u
    let p₀ : (Λ → ℂ) × (Λ → Λ → ℂ) := (v, Matrix.of.symm Y)
    let i2 : ℂ := (2 * Complex.I)⁻¹
    let qv : CubeDirection Λ M → Λ → ℂ := fun ι =>
      i2 • (traceCoeff S t G₁ (direction S ι) - traceCoeff S t G₂ (direction S ι))
    let qY : CubeDirection Λ M → Matrix Λ Λ ℂ := fun ι => R * pairNoise S t G₁ G₂ ι * R'
    let q : CubeDirection Λ M → (Λ → ℂ) × (Λ → Λ → ℂ) := fun ι => (qv ι, Matrix.of.symm (qY ι))
    let d : Root Λ → (Λ → ℂ) × (Λ → Λ → ℂ) := fun r =>
      (i2 • (rootTraceDrift S t G₁ r - rootTraceDrift S t G₂ r),
        Matrix.of.symm (R * (pairRootDrift S t G₁ G₂ r + ((s' - t : ℝ) : ℂ) •
          ∑ ι : CubeDirection Λ M with ι.root = r, pairNoise S t G₁ G₂ ι * cplx S * R * pairNoise S t G₁ G₂ ι) * R'))
    let e : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) × (Λ → Λ → ℂ) := fun H₁ =>
      (i2 • (inputTraceDrift S t G₁ H₁ - inputTraceDrift S t G₂ H₁),
        Matrix.of.symm (R * (twoRes (inputDrift S t G₁ H₁) G₂ + twoRes G₁ (inputDrift S t G₂ H₁)) * R'))
    let Good : ((Λ → ℂ) × (Λ → Λ → ℂ) → Λ → Λ → ℂ) → Prop := fun Φ =>
      HasZeroSums (Matrix.of (Φ p₀)) ∧ ContDiffAt ℝ 2 Φ p₀ ∧
      (∀ ι, HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ (q ι)))) ∧
      (∀ r : Root Λ, HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ (d r) +
        (1 / 2 : ℝ) • ∑ ι : CubeDirection Λ M with ι.root = r, fderiv ℝ (fderiv ℝ Φ) p₀ (q ι) (q ι)))) ∧
      ∀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H₁.IsHermitian → HasZeroSums (Matrix.of (fderiv ℝ Φ p₀ (e H₁)))
    -- `C°_{τ'}`
    Good (fun p => Matrix.of.symm (centredCirc S τ' Δ vs (Matrix.of p.2) (Tf p.1))) ∧
    -- `𝒞_{τ'} - α_{τ'} diag(Tᵗ𝟙)`, wherever defined
    (IsUnit (1 + (τ' : ℂ) • (Y * (1 - cplx S))) →
      Good (fun p => Matrix.of.symm (comparisonC (Tf p.1) (transfer S τ' (Matrix.of p.2)) -
        alphaTau τ' Δ vs • Matrix.diagonal ((Tf p.1)ᵀ *ᵥ fun _ => 1)))) ∧
    -- `𝒰_{τ'}` at a real conjugate pair, for invertible `T`
    (η = 0 → z₁.re = w₂.re → 0 < τ' → IsUnit (Tf v) →
      IsUnit (1 - cplx S + (τ' : ℂ) • ((Tf v)ᵀ * Tf v)) ∧
      Good (fun p => Matrix.of.symm (formU S τ' (Tf p.1))))

end QD.M2Cancellation
