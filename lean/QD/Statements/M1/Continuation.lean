module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle

/-!
# Proposition 5.9 (Continuation): the exact statement

Source: proofs (relative error, with (5.37)) and (stability and summation); the objects
§5.4 to §5.5, §5.6.
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Continuation

/-- **Proposition 5.9 (Continuation)**.

Setting (§5.2, §5.4 to §5.5): `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, a grid `𝒢` with average
`𝒬 = cellAverage 𝒢`. Opposite signs, upper first: `z₁ = E₁ + iη`, `z₂ = E₂ - iη`, `Eᵢ ∈ I = [a, b] ⊂ (-2, 2)`, `η ∈ [0, 1]`,
semicircle values `m₁, m₂` (boundary values at `η = 0`), `Δ = specGap z₁ z₂`, `v_* = vStarPair m₁ m₂`; data `(v, X)` with
`WardPair S τ Δ v X` (the continuation is defined for such data ); reference `(v_*𝟙, K_s)`, `K_s = walkKernel S s m₁ m₂`;
`dist_τ = distOpp S 𝒬 τ Δ v_* …` (value in `[0, ∞]`). Equal signs: `z₁ = E₁ ± iη`, `z₂ = E₂ ± iη` with the same sign, data `X`,
`dist_τ = distSame τ η …`, reference `K_s`. Continuation from `s` to `s' ≥ s`: `continuation S (s' - s) X`, `v` kept; admissible
`s'`: `|Δ| + τ' > 0` (opposite signs), `η + τ' > 0` (equal signs).

Reading of the constants. "Fix the spectral parameters and grid. There exist `R₀ > 0` and `C < ∞`": by the convention of
§5.2 ("constants … depend only on `c_*`, `I`, the bound on the aspect ratio … uniform in the conductances, `M`, `n` and
the times") `R₀, C` depend only on `c_*` and `I`: `∀ c_* I, ∃ R₀ C`, before `Λ`, `c`, the grid, the parameters and the times. This
is what the users need (§13.2: "Choose `μ` so small depending only on `I, c_*` that also `Cμ` after Proposition 5.9 lies within the
stability radius"; §11.2; §10.4) and it implies the literal reading
(`∀ parameters ∃ R₀ C`), which would be too weak for them. "Fix the spectral parameters and grid"
says that the compared data share them.

Clause map (paper clause; Lean form; difference and reason):
* (A) "within distance `R₀` of the reference, the continuation (5.20) exists at every admissible `s'`": opposite signs:
  `dist_τ((v, X), (v_*𝟙, K_s)) ≤ R₀ → IsUnit (1 - (s'-s)XS)` for `s ≤ s' ≤ 1` with `|Δ| + τ' > 0`.
* (A) "and is `C`-Lipschitz from `dist_τ` to `dist_τ'`": for two data within `R₀`,
  `dist_τ'(continued data) ≤ C · dist_τ(data)`.
* (B) "For equal signs the Lipschitz bound is `C(τ' + η)/(τ + η)`": equal signs, `η + τ' > 0`: existence for `X` with
  `dist_τ(X, K_s) ≤ R₀`, and `dist_τ'(𝒴, 𝒴') ≤ C(τ' + η)/(τ + η) · dist_τ(X, X')`.
* (C), (D) "Consider a chain of admissible continuations. At the end of each step, including the last, suppose that the
  continued data and the new data are both within `R₀` of the reference at that time. The distance between the last data and the
  direct continuation of the initial data is at most `C` times the sum of the distances between continued and new data at the ends
  of the steps": times `s₀ ≤ s₁ ≤ … ≤ s_k ≤ 1` (`ss`), data `(vⱼ, Xⱼ)` at `sⱼ` with `WardPair` at `τⱼ` (opposite signs) resp. `Xⱼ`
  (equal signs), the final time admissible; for `1 ≤ j ≤ k` the continuation of `(v_{j-1}, X_{j-1})` to `sⱼ` exists ("a chain of
  admissible continuations") and it and `(vⱼ, Xⱼ)` are within `R₀` of `(v_*𝟙, K_{sⱼ})`. Conclusion: the direct continuation of
  `(v₀, X₀)` to `s_k` exists (added: the paper's "direct continuation" presupposes it; Step 5 proves it by (5.21)) and
  `dist_{τ_k}((v_k, X_k), (v₀, 𝒴₀)) ≤ C ∑_{j=1}^k dist_{τⱼ}((v_{j-1}, 𝒴ⱼ), (vⱼ, Xⱼ))`. Stated for both sign cases.
* (E) "For a real conjugate pair with `ε(τ) ≤ 1` and `0 < τ' ≤ τ`, the continuation has `ε(τ') ≤ ε(τ)`": a real conjugate pair
  (§5.6): `Δ = 0`, `v > 0` (real), `X` with nonnegative (real) entries, `WardPair S τ 0 v X`, at a real energy `E`,
  `|E| < 2`, `v_* = v_*(E)`; the relative error is defined: `IsUnit (1 + τX(1 - S))`; `ε(τ) = relError S τ T X ≤ 1`,
  `T = transformT 𝒬 τ 0 v_* v`; `0 ≤ s ≤ s' < 1`. Conclusions: the continuation exists, its transfer at `τ'` is defined (added:
  `ε(τ')` presupposes it; the proof shows it via (5.37)), and `relError S τ' T' 𝒴 ≤ relError S τ T X` with
  `T' = transformT 𝒬 τ' 0 v_* v` (the same matrix ). Added conclusion ((5.37), proof of Proposition 5.9, used by
  Lemma 5.14 ): `ι Id + (1 - ι)𝓕_τ` is invertible and `𝓕_τ' = 𝓕_τ(ι Id + (1 - ι)𝓕_τ)⁻¹`, `ι = τ'/τ`. Clause (E)
  has no constant; it is stated for every `c_*` (outside the `∃ R₀ C`).

Uses: Corollary 5.12 (E), Lemma 5.14 (E and (5.37)), Lemma 10.11, Lemma 13.8,
Lemma 13.9 (proof of Lemma 13.8, §13.4, 474: `‖X̄_{s'}‖ ≤ 4h(s')²` from (A)/(B) with the reference), Lemma 14.16 and Lemma 14.6
(§14, 594: the exact non-increase (E)), Lemma 18.6, Proposition 13.2, Proposition 10.3, Proposition 10.1
(§10.4, 428: the chain (C) at doubling times), Proposition 11.1 (§11.1, §11.2, 361: chains and comparison with the
continuation of the reference), Proposition 17.1 (existence of the inverse from (A)).

Not vacuous: the reference itself is within `R₀` (distance `0`) and satisfies `WardPair` (`WardPairClaim`); its continuation is
`K_{s'}` (`M1ContinuationClaim`). For (E): the reference at a real energy, `X = K_s^+`, has `ε(τ) = 0` (`𝓕_τ = ℰ_τ`, §5.6). -/
def Stmt : Prop :=
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ R₀ C : ℝ, 0 < R₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    -- opposite signs
    (∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
      let z₁ : ℂ := ⟨E₁, η⟩
      let z₂ : ℂ := ⟨E₂, -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else mscBoundary E₁
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else conj (mscBoundary E₂)
      let Δ : ℂ := specGap z₁ z₂
      let vs : ℂ := vStarPair m₁ m₂
      let ref : ℝ → Matrix Λ Λ ℂ := fun t => walkKernel S t m₁ m₂
      let d : ℝ → (Λ → ℂ) → Matrix Λ Λ ℂ → (Λ → ℂ) → Matrix Λ Λ ℂ → ENNReal :=
        fun t v X v' X' => distOpp S 𝒬 (1 - t) Δ vs v X v' X'
      -- (A) existence and Lipschitz bound
      (∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < ‖Δ‖ + (1 - s') →
        (∀ (v : Λ → ℂ) (X : Matrix Λ Λ ℂ), WardPair S (1 - s) Δ v X →
          d s v X (fun _ => vs) (ref s) ≤ ENNReal.ofReal R₀ →
          IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
        (∀ (v v' : Λ → ℂ) (X X' : Matrix Λ Λ ℂ), WardPair S (1 - s) Δ v X → WardPair S (1 - s) Δ v' X' →
          d s v X (fun _ => vs) (ref s) ≤ ENNReal.ofReal R₀ → d s v' X' (fun _ => vs) (ref s) ≤ ENNReal.ofReal R₀ →
          d s' v (continuation S (s' - s) X) v' (continuation S (s' - s) X') ≤ ENNReal.ofReal C * d s v X v' X')) ∧
      -- (C) chains
      (∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℂ) (X : ℕ → Matrix Λ Λ ℂ),
        0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < ‖Δ‖ + (1 - ss k) →
        (∀ j ≤ k, WardPair S (1 - ss j) Δ (v j) (X j)) →
        (∀ j, 1 ≤ j → j ≤ k →
          IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
          d (ss j) (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (fun _ => vs) (ref (ss j)) ≤
            ENNReal.ofReal R₀ ∧
          d (ss j) (v j) (X j) (fun _ => vs) (ref (ss j)) ≤ ENNReal.ofReal R₀) →
        IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
          d (ss k) (v k) (X k) (v 0) (continuation S (ss k - ss 0) (X 0)) ≤
            ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
              d (ss j) (v (j - 1)) (continuation S (ss j - ss (j - 1)) (X (j - 1))) (v j) (X j))) ∧
    -- equal signs
    (∀ E₁ E₂ η : ℝ, E₁ ∈ Set.Icc a b → E₂ ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 → ∀ up : Bool,
      let z₁ : ℂ := ⟨E₁, if up then η else -η⟩
      let z₂ : ℂ := ⟨E₂, if up then η else -η⟩
      let m₁ : ℂ := if 0 < η then scStieltjes z₁ else if up then mscBoundary E₁ else conj (mscBoundary E₁)
      let m₂ : ℂ := if 0 < η then scStieltjes z₂ else if up then mscBoundary E₂ else conj (mscBoundary E₂)
      let ref : ℝ → Matrix Λ Λ ℂ := fun t => walkKernel S t m₁ m₂
      -- (B) existence and Lipschitz bound
      (∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → 0 < η + (1 - s') →
        (∀ X : Matrix Λ Λ ℂ, distSame (1 - s) η X (ref s) ≤ R₀ →
          IsUnit (1 - ((s' - s : ℝ) : ℂ) • (X * cplx S))) ∧
        (∀ X X' : Matrix Λ Λ ℂ, distSame (1 - s) η X (ref s) ≤ R₀ → distSame (1 - s) η X' (ref s) ≤ R₀ →
          distSame (1 - s') η (continuation S (s' - s) X) (continuation S (s' - s) X') ≤
            C * (((1 - s') + η) / ((1 - s) + η)) * distSame (1 - s) η X X')) ∧
      -- (D) chains
      (∀ (k : ℕ) (ss : ℕ → ℝ) (X : ℕ → Matrix Λ Λ ℂ),
        0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k ≤ 1 → 0 < η + (1 - ss k) →
        (∀ j, 1 ≤ j → j ≤ k →
          IsUnit (1 - ((ss j - ss (j - 1) : ℝ) : ℂ) • (X (j - 1) * cplx S)) ∧
          distSame (1 - ss j) η (continuation S (ss j - ss (j - 1)) (X (j - 1))) (ref (ss j)) ≤ R₀ ∧
          distSame (1 - ss j) η (X j) (ref (ss j)) ≤ R₀) →
        IsUnit (1 - ((ss k - ss 0 : ℝ) : ℂ) • (X 0 * cplx S)) ∧
          distSame (1 - ss k) η (X k) (continuation S (ss k - ss 0) (X 0)) ≤
            C * ∑ j ∈ Finset.Icc 1 k,
              distSame (1 - ss j) η (continuation S (ss j - ss (j - 1)) (X (j - 1))) (X j)))) ∧
  -- (E) non-increase of the relative error at a real conjugate pair, and (5.37)
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ E : ℝ, -2 < E → E < 2 →
  ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' < 1 →
  ∀ (v : Λ → ℝ) (X : Matrix Λ Λ ℝ), (∀ x, 0 < v x) → (∀ x y, 0 ≤ X x y) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let vs : ℂ := (vStarReal E : ℂ)
    let τ : ℝ := 1 - s
    let τ' : ℝ := 1 - s'
    let vc : Λ → ℂ := fun x => (v x : ℂ)
    let Xc : Matrix Λ Λ ℂ := cplx X
    WardPair S τ 0 vc Xc →
    IsUnit (1 + (τ : ℂ) • (Xc * (1 - cplx S))) →
    relError S τ (transformT 𝒬 τ 0 vs vc) Xc ≤ 1 →
    let Y := continuation S (s' - s) Xc
    let F := transfer S τ Xc
    let ι : ℝ := τ' / τ
    IsUnit (1 - ((s' - s : ℝ) : ℂ) • (Xc * cplx S)) ∧ IsUnit (1 + (τ' : ℂ) • (Y * (1 - cplx S))) ∧
      IsUnit ((ι : ℂ) • (1 : Matrix Λ Λ ℂ) + ((1 - ι : ℝ) : ℂ) • F) ∧
      transfer S τ' Y = F * ((ι : ℂ) • (1 : Matrix Λ Λ ℂ) + ((1 - ι : ℝ) : ℂ) • F)⁻¹ ∧
      relError S τ' (transformT 𝒬 τ' 0 vs vc) Y ≤ relError S τ (transformT 𝒬 τ 0 vs vc) Xc)

end QD.Continuation
