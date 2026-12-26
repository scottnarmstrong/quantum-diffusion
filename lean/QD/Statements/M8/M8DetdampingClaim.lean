module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Shifted
public import QD.Defs.Model.Semicircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Claim `M8DetdampingClaim` (damping of the displacement errors along the deterministic continuation): the exact
statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M8DetdampingClaim

/-- **Claim `M8DetdampingClaim`**, §13.4 (with (13.21), proof of Lemma 13.8).

"We will also apply (13.21) to the deterministic continuation of data with normalized pure errors at most one. Proposition 5.9
keeps the normalized operator error at most `Cμ`. There is no stochastic or other error term in (13.21) for
this continuation. It follows by iteration that the three errors remain at most one, without a restriction on `h̃/h` at the later
time." (13.21): "For one normalized error with entering value `u₀` and supremum `u_*` up to the time in question, the bound
at that time, with `b = ∫h² ds` from the beginning of the interval, is `e^{-101b}u₀ + (1 - e^{-101b})/101 · (10u_* + 1) + o(1)`.
Here the lower displacement terms are bounded by one in the forcing since `C₂₀₀((Cμ)^{1/200} + h_in^{-1}) ≤ 1`."

Clause map (paper clause; Lean form; difference and reason):

* Setting (§13): a cube with a field satisfying (C3), `S = walkMatrix c Λ`; an upper parameter `z` with `η = Im z > 0` and real
  part in a compact bulk interval `[a, b] ⊂ (-2, 2)`; `m = msc(z)`, the opposite-sign reference `K⁺_t = walkKernel S t m m̄`,
  `h(t) = (1 - t + η)^{-1/2}`, the three normalized pure displacement errors `eᵢ(t, Y) = displacementError (1-t) η i Y K⁺_t`.
* "data with normalized pure errors at most one": a matrix `X` at time `s₁ < 1` with `eᵢ(s₁, X) ≤ 1` and normalized operator error
  `h(s₁)^{-2}‖X - K⁺_{s₁}‖ ≤ μ`; "the deterministic continuation": `X̄_t = continuation S (t - s₁) X` for `s₁ ≤ t ≤ 1`.
  The data are those of Proposition 5.9 (the stopped data of §13 lie in its neighbourhood, stopping clause (i), §13.2): for
  some `v`, `WardPair S (1 - s₁) Δ v X` with `Δ = specGap z z̄`, and for some grid `𝒢` the opposite-sign distance
  `distOpp S 𝒬 (1 - s₁) Δ v_* v X (v_*𝟙) K⁺_{s₁} ≤ μ` (`v_* = vStarPair m m̄`). The Ward identity fixes the constant mode; without
  it the claim is false (one-site counterexample: the continuation has a pole before time one).
  The thresholds read off the forcing condition: `μ ≤ μ₀` and `h(s₁) ≥ h₀` (`∃ μ₀ h₀ C`, depending on `c_*, I`).
* "Proposition 5.9 keeps the normalized operator error at most `Cμ`": the continuation inverse exists and
  `h(t)^{-2}‖X̄_t - K⁺_t‖ ≤ Cμ`.
* (13.21) without error term: with `b = ∫_{s₁}^t h²`, for every `u_* ≥ eⱼ(t', X̄_{t'})` (`j = 1,2,3`, `t' ∈ [s₁, t]`),
  `eᵢ(t, X̄_t) ≤ e^{-101b} eᵢ(s₁, X) + (1 - e^{-101b})/101 · (10u_* + 1)`.
* "the three errors remain at most one": `eᵢ(t, X̄_t) ≤ 1` for all `t ∈ [s₁, 1]`.

Uses: Lemma 13.9 step 2 (the deterministic continuation satisfies (8.10)), Lemma 13.8.

Not vacuous: `X = K⁺_{s₁}`, `v = v_*𝟙` (a Ward pair by `WardPairClaim`, distance `0`; then `X̄_t = K⁺_t`).

Words of the proof: Lemma 7.12 for the deterministic continuation (no noise or residual drift: (7.47) with both terms in
parentheses omitted); Grönwall; iteration. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ μ₀ h₀ C : ℝ, 0 < μ₀ ∧ 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (z : ℂ), 0 < z.im → z.re ∈ Set.Icc a b →
  ∀ μ : ℝ, 0 ≤ μ → μ ≤ μ₀ →
  ∀ (s₁ : ℝ), 0 ≤ s₁ → s₁ < 1 → h₀ ≤ heightLength (1 - s₁) z.im →
  ∀ (𝒢 : Finpartition Λ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ),
    let S := walkMatrix c Λ
    let η := z.im
    let m := scStieltjes z
    let K : ℝ → Matrix Λ Λ ℂ := fun t => walkKernel S t m (conj m)
    let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
    let err : ℝ → Fin 3 → Matrix Λ Λ ℂ → ℝ := fun t i Y => displacementError (1 - t) η i Y (K t)
    let Xbar : ℝ → Matrix Λ Λ ℂ := fun t => continuation S (t - s₁) X
    let Δ := specGap z (conj z)
    let vs := vStarPair m (conj m)
    WardPair S (1 - s₁) Δ v X →
    distOpp S (cellAverage 𝒢) (1 - s₁) Δ vs v X (fun _ => vs) (K s₁) ≤ ENNReal.ofReal μ →
    (hgt s₁ ^ 2)⁻¹ * matOpNorm (X - K s₁) ≤ μ → (∀ i, err s₁ i X ≤ 1) →
    ∀ t : ℝ, s₁ ≤ t → t ≤ 1 →
      IsUnit (1 - ((t - s₁ : ℝ) : ℂ) • (X * cplx S)) ∧
      (hgt t ^ 2)⁻¹ * matOpNorm (Xbar t - K t) ≤ C * μ ∧
      (∀ i, err t i (Xbar t) ≤ 1) ∧
      ∀ ustar : ℝ, (∀ t' : ℝ, s₁ ≤ t' → t' ≤ t → ∀ j, err t' j (Xbar t') ≤ ustar) →
        let bb := ∫ t' in s₁..t, hgt t' ^ 2
        ∀ i, err t i (Xbar t) ≤ Real.exp (-(101 * bb)) * err s₁ i X + (1 - Real.exp (-(101 * bb))) / 101 * (10 * ustar + 1)

end QD.M8DetdampingClaim
