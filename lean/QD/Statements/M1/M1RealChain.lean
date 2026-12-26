module

public import QD.Defs.M1.Transforms
public import QD.Defs.M1.Walk
public import QD.Defs.M1.Semicircle

/-!
# Corollary 5.12: the exact statement

  .
-/

@[expose] public section

open scoped Matrix

namespace QD.M1RealChain

/-- **Corollary 5.12**.

Setting (§5.6): `0 < c_* ≤ 1/12`, `Λ` a box, (C3), `S = walkMatrix c Λ`, a grid `𝒢` with `𝒬 = cellAverage 𝒢`. A real
conjugate pair at a real energy `E` (`|E| < 2`, `v_* = vStarReal E`) and time `s < 1` (`τ = 1 - s`): `v : Λ → ℝ` positive,
`X : Matrix Λ Λ ℝ` with nonnegative entries, `WardPair S τ 0 v X` (complex casts); transform `T = transformT 𝒬 τ 0 v_* v`
(`= Id + diag(v/v_* - 𝟙)𝒬` for `τ > 0`); "have a transfer": `IsUnit (1 + τX(1 - S))`; `ε = relError S τ T X`. Constants:
`∀ c_*, ∃ c₀ C`, before everything else; the energy is any `|E| < 2`.

Clause map (paper clause; Lean form; difference and reason):
* "Let `s₀ ≤ ⋯ ≤ s_k < 1`, `τⱼ = 1 - sⱼ`": `k : ℕ`, `ss : ℕ → ℝ` with `0 ≤ ss 0`, `ss j ≤ ss (j+1)` for `j < k`, `ss k < 1`.
* "let `(vⱼ, Xⱼ)` be real conjugate pairs at `sⱼ`, at the same energy and on the same grid": `v j`, `X j` for `j ≤ k`, each a real
  conjugate pair at `ss j`, same `E`, same `𝒢`.
* "Suppose that `(v₀, X₀)`, and for `j ≥ 1` both `(vⱼ, Xⱼ)` and the continuation of `(v_{j-1}, X_{j-1})` to `sⱼ`, have a transfer and
  satisfy `ε + ‖T - Id‖ ≤ c`": `Good j v Y` = transfer defined and `ε + ‖T - 1‖ ≤ c₀`, for `(v 0, X 0)`, `(v j, X j)` and
  `(v (j-1), Yⱼ)`, `Yⱼ = continuation S (sⱼ - s_{j-1}) X_{j-1}` (the continuation keeps `v`). That the continuation exists is not a
  hypothesis: it follows from the hypotheses at `j - 1` by Proposition 5.9 (E) (and is implicit in "the continuation … has a
  transfer"); stated so, the statement has no hypothesis that is the conclusion of another statement.
* "`δⱼ = ‖[𝒞_{τⱼ}]‖_{τⱼ} + ‖[T]‖` for these two data at `sⱼ`": `‖·‖_{τⱼ} = relNorm (energyForm S τⱼ 0)`, `[𝒞] = 𝒞(vⱼ, Xⱼ) -
  𝒞(v_{j-1}, Yⱼ)`, `[T] = T(vⱼ) - T(v_{j-1})` (at `τⱼ`).
* "`ε_k ≤ ε₀ + C∑_{j=1}^k δⱼ`" ((5.49)): in `[0, ∞]`.

Uses: Proposition 10.3, Proposition 10.1 (§10.4, "At `η = 0` apply Corollary 5.12 at the same times"),
Proposition 11.1.

Not vacuous: `k = 0` gives `ε₀ ≤ ε₀`; the reference pair `(v_*𝟙, K_s^+)` at a real energy has `ε = 0`, `T = Id`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ c₀ C : ℝ, 0 < c₀ ∧ 0 < C ∧
  ∀ Λ : Finset (Fin 3 → ℤ), IsBox Λ →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ,
  ∀ E : ℝ, -2 < E → E < 2 →
  ∀ (k : ℕ) (ss : ℕ → ℝ) (v : ℕ → Λ → ℝ) (X : ℕ → Matrix Λ Λ ℝ),
    0 ≤ ss 0 → (∀ j < k, ss j ≤ ss (j + 1)) → ss k < 1 →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let vs : ℂ := (vStarReal E : ℂ)
    let vc : ℕ → Λ → ℂ := fun j x => (v j x : ℂ)
    let τ : ℕ → ℝ := fun j => 1 - ss j
    let T : ℕ → (Λ → ℂ) → Matrix Λ Λ ℂ := fun j w => transformT 𝒬 (τ j) 0 vs w
    let Y : ℕ → Matrix Λ Λ ℂ := fun j => continuation S (ss j - ss (j - 1)) (cplx (X (j - 1)))
    let Good : ℕ → (Λ → ℂ) → Matrix Λ Λ ℂ → Prop := fun j w Z =>
      IsUnit (1 + (τ j : ℂ) • (Z * (1 - cplx S))) ∧
        relError S (τ j) (T j w) Z + ENNReal.ofReal (matOpNorm (T j w - 1)) ≤ ENNReal.ofReal c₀
    (∀ j ≤ k, (∀ x, 0 < v j x) ∧ (∀ x y, 0 ≤ X j x y) ∧ WardPair S (τ j) 0 (vc j) (cplx (X j))) →
    Good 0 (vc 0) (cplx (X 0)) →
    (∀ j, 1 ≤ j → j ≤ k → Good j (vc j) (cplx (X j)) ∧ Good j (vc (j - 1)) (Y j)) →
    relError S (τ k) (T k (vc k)) (cplx (X k)) ≤
      relError S (τ 0) (T 0 (vc 0)) (cplx (X 0)) +
        ENNReal.ofReal C * ∑ j ∈ Finset.Icc 1 k,
          (relNorm (energyForm S (τ j) 0)
              (comparisonC (T j (vc j)) (transfer S (τ j) (cplx (X j))) -
                comparisonC (T j (vc (j - 1))) (transfer S (τ j) (Y j))) +
            ENNReal.ofReal (matOpNorm (T j (vc j) - T j (vc (j - 1)))))

end QD.M1RealChain
