module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle

/-!
# Lemma 5.14: the exact statement

  .
-/

@[expose] public section

open scoped Matrix

namespace QD.M1Two

/-- **Lemma 5.14**.

Setting as in `QD.M1Recover.Stmt` (real conjugate pairs at a real energy `E`, `|E| < 2`, on a grid `𝒢`, time `s ∈ [0, 1)`,
`τ = 1 - s`). Constants: `∀ c_*, ∃ c₀ C`.

Clause map (paper clause; Lean form; difference and reason):
* "two real conjugate pairs on the same grid at the same energy": `(v, X)`, `(v', X')` at the same `s`, `E`, `𝒢`.
* "both satisfying `ε(τ) + ‖T - Id‖ ≤ c`": with the relative error defined (`IsUnit (1 + τX(1 - S))`; `relError` needs it).
* "For their continuations to `0 < τ' ≤ τ`": `s ≤ s' < 1`, `τ' = 1 - s'`, `Y = continuation S (s' - s) X`, `v` kept. Added
  conclusions: both continuations exist and their transfers at `τ'` are defined (the paper's `𝒞_τ'`, `𝓕_τ'` presuppose them; by
  Proposition 5.9 (E) in the proof).
* "`‖[𝒞_τ']‖_τ' + ‖[𝓕_τ']‖ + ‖[𝒞_τ' - 𝒰_τ']‖_τ' ≤ C(‖[𝒞_τ]‖_τ + ‖[T]‖)`" ((5.52)): `𝒞_τ' = comparisonC T' 𝓕_τ'(Y)` with
  `T' = transformT 𝒬 τ' 0 v_* v` (equal to `T` at `τ`, §5.6), `𝒰_τ' = refU S τ' T'`, `‖·‖_τ' = relNorm (energyForm S τ' 0)`,
  `[·]` the difference of the two pairs; `‖[T]‖` at time `τ`.

Uses: Proposition 12.3, Proposition 11.1 (§11.1, 81: "two conjugate pairs at a later starting time are
compared by Lemma 5.14").

Not vacuous: two copies of the reference pair `(v_*𝟙, K_s^+)` satisfy the hypotheses (`ε = 0`, `T = Id`). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ E : ℝ, -2 < E → E < 2 →
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' < 1 →
  ∀ (v v' : Λ → ℝ) (X X' : Matrix Λ Λ ℝ),
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let vs : ℂ := (vStarReal E : ℂ)
    let τ : ℝ := 1 - s
    let τ' : ℝ := 1 - s'
    let RealPair : (Λ → ℝ) → Matrix Λ Λ ℝ → Prop := fun w Z =>
      (∀ x, 0 < w x) ∧ (∀ x y, 0 ≤ Z x y) ∧ WardPair S τ 0 (fun x => (w x : ℂ)) (cplx Z) ∧
        IsUnit (1 + (τ : ℂ) • (cplx Z * (1 - cplx S))) ∧
        relError S τ (transformT 𝒬 τ 0 vs fun x => (w x : ℂ)) (cplx Z) +
            ENNReal.ofReal (matOpNorm (transformT 𝒬 τ 0 vs (fun x => (w x : ℂ)) - 1)) ≤ ENNReal.ofReal c₀
    RealPair v X → RealPair v' X' →
    let vc : Λ → ℂ := fun x => (v x : ℂ)
    let vc' : Λ → ℂ := fun x => (v' x : ℂ)
    let T := transformT 𝒬 τ 0 vs vc
    let Tt := transformT 𝒬 τ 0 vs vc'
    let Tn := transformT 𝒬 τ' 0 vs vc
    let Tn' := transformT 𝒬 τ' 0 vs vc'
    let Y := continuation S (s' - s) (cplx X)
    let Y' := continuation S (s' - s) (cplx X')
    let F := transfer S τ' Y
    let F' := transfer S τ' Y'
    IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx X * cplx S)) ∧ IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx X' * cplx S)) ∧
      IsUnit (1 + (τ' : ℂ) • (Y * (1 - cplx S))) ∧ IsUnit (1 + (τ' : ℂ) • (Y' * (1 - cplx S))) ∧
      relNorm (energyForm S τ' 0) (comparisonC Tn F - comparisonC Tn' F') + ENNReal.ofReal (matOpNorm (F - F')) +
          relNorm (energyForm S τ' 0)
            ((comparisonC Tn F - refU S τ' Tn) - (comparisonC Tn' F' - refU S τ' Tn')) ≤
        ENNReal.ofReal C *
          (relNorm (energyForm S τ 0)
              (comparisonC T (transfer S τ (cplx X)) - comparisonC Tt (transfer S τ (cplx X'))) +
            ENNReal.ofReal (matOpNorm (T - Tt)))

end QD.M1Two
