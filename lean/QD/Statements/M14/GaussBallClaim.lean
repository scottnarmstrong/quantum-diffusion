module

public import QD.Defs.M14.Shells
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Claim `GaussBallClaim` (small-ball bound for circular Gaussian vectors, (19.3)): the exact statement
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped Matrix ComplexOrder

namespace QD.GaussBallClaim

/-- **Claim `GaussBallClaim`**, proof of Lemma 19.6 (19.3), inside the proof of Lemma 19.6: "For a
circular Gaussian vector with `k` covariance eigenvalues at least `v > 0`, the probability of a ball of radius `u` is at most
`(πv)^{-k} π^k u^{2k}/k! ≤ (eu²/(kv))^k`, by projection onto those directions and the density bound."

Clause map (paper clause; Lean form; difference and reason):

* "a circular Gaussian vector" in `ℂⁿ` with covariance `Σ = E ZZ^*`: `Z = R g` for any `R` with `RR^* = Σ` and `g` a vector of
  independent standard circular Gaussians, `g_i = (X_i + iY_i)`, `X_i, Y_i` independent `N(0, 1/2)` (so `E|g_i|² = 1`); its law
  is `(Measure.pi (N(0,1/2) ⊗ N(0,1/2) mapped to ℂ)).map (R *ᵥ ·)`. Every circular Gaussian law arises so (no `Σ^{1/2}` needed).
* "with `k` covariance eigenvalues at least `v > 0`": `1 ≤ k`, `0 < v`, and an isometry `V : ℂᵏ → ℂⁿ` (`VᴴV = 1`) with
  `VᴴΣV ⪰ v·Id` (equivalent to "at least `k` eigenvalues `≥ v`", by Courant–Fischer).
* "the probability of a ball of radius `u`": any centre `w`, radius `u ≥ 0`, the Euclidean ball `{z : |z - w| ≤ u}` (`vecNorm2`).
* "is at most `(πv)^{-k} π^k u^{2k}/k! ≤ (eu²/(kv))^k`": both inequalities (`(πv)^{-k}π^k = v^{-k}`, kept as in the paper).

Lean name: `Cov` for `Σ` (a token).

Not vacuous: `n = k = 1`, `Σ = R = 1`, `v = 1`.

Uses: Lemma 19.6 (Step 4, with `k = M/2`), Lemma 19.7 ((19.5), proof of Lemma 19.7).

Words of the paper's proof: "by projection onto those directions and the density bound". -/
def Stmt : Prop :=
  ∀ (n k : ℕ) (Cov : Matrix (Fin n) (Fin n) ℂ) (R : Matrix (Fin n) (Fin n) ℂ) (v : ℝ),
    R * Rᴴ = Cov → 1 ≤ k → 0 < v →
    (∃ V : Matrix (Fin n) (Fin k) ℂ, Vᴴ * V = 1 ∧ (Vᴴ * Cov * V - ((v : ℂ) • 1)).PosSemidef) →
  ∀ (w : Fin n → ℂ) (u : ℝ), 0 ≤ u →
    let g₁ : Measure ℂ :=
      ((gaussianReal 0 (1 / 2)).prod (gaussianReal 0 (1 / 2))).map fun q : ℝ × ℝ => (q.1 : ℂ) + (q.2 : ℂ) * I
    let law : Measure (Fin n → ℂ) := (Measure.pi fun _ : Fin n => g₁).map fun g => R *ᵥ g
    let pr : ℝ := (law {z | vecNorm2 (z - w) ≤ u}).toReal
    pr ≤ (Real.pi * v) ^ (-(k : ℤ)) * (Real.pi ^ k * u ^ (2 * k) / (k.factorial : ℝ)) ∧
      (Real.pi * v) ^ (-(k : ℤ)) * (Real.pi ^ k * u ^ (2 * k) / (k.factorial : ℝ)) ≤
        (Real.exp 1 * u ^ 2 / (k * v)) ^ k

end QD.GaussBallClaim
