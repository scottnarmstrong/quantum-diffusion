module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle

/-!
# Lemma 5.13: the exact statement

  .
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.M1Recover

/-- **Lemma 5.13**.

Setting (§5.6, §5.8): `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, a grid `𝒢`, `𝒬 = cellAverage 𝒢`;
a real conjugate pair at a real energy `E`, `|E| < 2`, and time `s ∈ [0, 1)`, `τ = 1 - s > 0`: `v > 0` real, `X` real with
nonnegative entries, `WardPair S τ 0 v X`; `v_* = vStarReal E`, `T = transformT 𝒬 τ 0 v_* v`, `ε = relError S τ T X`,
`ℰ_τ = energyForm S τ 0`, `K_s^+ = walkKernel S s m m̄` with `m = mscBoundary E` (the conjugate pair at `E ± i0`). Constants:
`∀ c_*, ∃ c₀ C`.

Clause map (paper clause; Lean form; difference and reason):
* "If the relative error is defined": `IsUnit (1 + τX(1 - S))` (`relError` is defined when the transfer is defined and `T`
  is invertible; invertibility of `T` follows from `‖T - Id‖ ≤ c₀ < 1` and is added as a conclusion).
* "and `ε(τ) + ‖T - Id‖ ≤ c`": `ε + ofReal ‖T - 1‖ ≤ ofReal c₀`.
* "`τ‖X - K_s^+‖ + ‖𝒞_τ - ℰ_τ‖_τ ≤ C(ε(τ) + ‖T - Id‖)`" ((5.50)): `𝒞_τ = comparisonC T 𝓕_τ`, `‖·‖_τ = relNorm ℰ_τ`.
  Added conclusions: `IsUnit T`; `λ - sS` invertible (`K_s^+` genuine); and (the proof's intermediate, proof of Lemma 5.13)
  `‖𝓕_τ - ℰ_τ‖ ≤ C(ε + ‖T - Id‖)` in operator norm (used by Lemma 5.14, and Proposition 11.1, §11.2).

Uses: Lemma 5.17, Lemma 5.14 (§11.4, smallness for Lemma 5.10), Lemma 16.5, Lemma 17.3, Lemma 14.21,
Lemma 14.16, Proposition 7.1, Proposition 12.3 ("Lemma 5.13 at the initial …"), Proposition 11.1
.

Not vacuous: the reference pair `(v_*𝟙, K_s^+)` has `T = Id`, `ε = 0`, a defined transfer (`TransferExistsClaim`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ E : ℝ, -2 < E → E < 2 →
  ∀ s : ℝ, 0 ≤ s → s < 1 →
  ∀ (v : Λ → ℝ) (X : Matrix Λ Λ ℝ), (∀ x, 0 < v x) → (∀ x y, 0 ≤ X x y) →
    let S := walkMatrix c Λ
    let τ : ℝ := 1 - s
    let vc : Λ → ℂ := fun x => (v x : ℂ)
    let Xc : Matrix Λ Λ ℂ := cplx X
    WardPair S τ 0 vc Xc →
    IsUnit (1 + (τ : ℂ) • (Xc * (1 - cplx S))) →
    let T := transformT (cellAverage 𝒢) τ 0 (vStarReal E : ℂ) vc
    let ε := relError S τ T Xc
    let ℰ := energyForm S τ 0
    let F := transfer S τ Xc
    let m : ℂ := mscBoundary E
    ε + ENNReal.ofReal (matOpNorm (T - 1)) ≤ ENNReal.ofReal c₀ →
    IsUnit T ∧ IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
      ENNReal.ofReal (τ * matOpNorm (Xc - walkKernel S s m (conj m))) + relNorm ℰ (comparisonC T F - ℰ) ≤
        ENNReal.ofReal C * (ε + ENNReal.ofReal (matOpNorm (T - 1))) ∧
      ENNReal.ofReal (matOpNorm (F - ℰ)) ≤ ENNReal.ofReal C * (ε + ENNReal.ofReal (matOpNorm (T - 1)))

end QD.M1Recover
