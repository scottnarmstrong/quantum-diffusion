module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `TransferExistsClaim` (existence of the transfer): the exact statement

Source: §5.8.
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.TransferExistsClaim

/-- **Text claim `TransferExistsClaim`**, §5.8.

Setting as in `QD.M1Recover.Stmt`: `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`; a real energy `E`, `|E| < 2`,
`m = mscBoundary E`, `K_s^+ = walkKernel S s m m̄`, `τ = 1 - s > 0`.

Clause map (paper clause; Lean form; difference and reason):
* (a) "At the real reference, `Id + τK_s^+(Id - S) = K_s^+(Id - S + τId) ⪰ Id`": `λ - sS` invertible (added: `K_s^+` is a
  genuine inverse), the identity, and `PosSemidef (Id + τK_s^+(Id - S) - Id)`.
* (b) "Thus `τ‖X - K_s^+‖ < 1` suffices for existence of `𝓕_τ`": for every complex site matrix `X`,
  `τ‖X - K_s^+‖ < 1 → IsUnit (1 + τX(1 - S))`.
* (c) "Along a continuous path starting with a defined transfer, the inverse cannot become singular while the smallness condition
  of Lemma 5.13 holds. Indeed, for `c` sufficiently small, `τ‖X - K_s^+‖ ≤ 1/4` would persist at the first singularity by
  continuity": `∀ c_*, ∃ c₀ > 0` such that for every continuous path `t ↦ (s t, v t, X t)`, `t ∈ [0, 1]`, of real
  conjugate pairs at `E` on a grid `𝒢` (`s t ∈ [0, 1)`, `v t > 0`, `X t ≥ 0` entrywise, `WardPair S τ(t) 0 v(t) X(t)`) whose transfer
  is defined at `t = 0`, and which satisfies `ε + ‖T - Id‖ ≤ c₀` at every `t` where the transfer is defined, the transfer is
  defined at every `t ∈ [0, 1]`. (A path on an arbitrary interval reduces to `[0, 1]`; "while" is read as: on every initial segment
  on which the condition holds where it makes sense.)

Uses: none; the claim is used by Lemma 14.23, Proposition 12.3 ("we first check the
extra inverse … on the entire segment. Since `‖τK^+(Id - S)‖ ≤ τ`, Lemma 5.13 …") and Proposition 11.1.

Not vacuous: the constant path at the reference pair `(v_*𝟙, K_s^+)` satisfies the hypotheses of (c); (b) holds at `X = K_s^+`. -/
def Stmt : Prop :=
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ E : ℝ, -2 < E → E < 2 →
  ∀ s : ℝ, 0 ≤ s → s < 1 →
    let S := walkMatrix c Λ
    let τ : ℝ := 1 - s
    let m : ℂ := mscBoundary E
    let K := walkKernel S s m (conj m)
    IsUnit (walkLambda m (conj m) • (1 : Matrix Λ Λ ℂ) - (s : ℂ) • cplx S) ∧
      1 + (τ : ℂ) • (K * (1 - cplx S)) = K * (1 - cplx S + (τ : ℂ) • 1) ∧
      (1 + (τ : ℂ) • (K * (1 - cplx S)) - 1).PosSemidef ∧
      ∀ X : Matrix Λ Λ ℂ, τ * matOpNorm (X - K) < 1 → IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) ∧
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ c₀ : ℝ, 0 < c₀ ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ E : ℝ, -2 < E → E < 2 →
  ∀ (sp : ℝ → ℝ) (vp : ℝ → Λ → ℝ) (Xp : ℝ → Matrix Λ Λ ℝ),
    ContinuousOn sp (Set.Icc 0 1) → ContinuousOn vp (Set.Icc 0 1) → ContinuousOn Xp (Set.Icc 0 1) →
    let S := walkMatrix c Λ
    let vs : ℂ := (vStarReal E : ℂ)
    let Defined : ℝ → Prop := fun t => IsUnit (1 + ((1 - sp t : ℝ) : ℂ) • (cplx (Xp t) * (1 - cplx S)))
    let T : ℝ → Matrix Λ Λ ℂ := fun t => transformT (cellAverage 𝒢) (1 - sp t) 0 vs fun x => (vp t x : ℂ)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ sp t ∧ sp t < 1 ∧ (∀ x, 0 < vp t x) ∧ (∀ x y, 0 ≤ Xp t x y) ∧
      WardPair S (1 - sp t) 0 (fun x => (vp t x : ℂ)) (cplx (Xp t))) →
    Defined 0 →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Defined t →
      relError S (1 - sp t) (T t) (cplx (Xp t)) + ENNReal.ofReal (matOpNorm (T t - 1)) ≤ ENNReal.ofReal c₀) →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, Defined t)

end QD.TransferExistsClaim
