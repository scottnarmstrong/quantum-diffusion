module

public import QD.Defs.M6.Stopping
public import QD.Defs.M2.Ito
public import QD.Defs.M1.Walk

/-!
# Lemma 10.8 (brackets of a block): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate ComplexOrder

namespace QD.M6Bracket

/-- **Lemma 10.8**.

Setting of §10 "up to the stopping time" (§10.2; `QD/Defs/M6/Stopping.lean`): conductances `cd` with (C3), the cube `Λ`
of side `n` with `log(n+1) ≤ M^{0.95}`, `S = walkMatrix cd Λ`, `E ∈ I = [a, b']`, `η = 0` or `n^{-2} ≤ η ≤ 1`, `z = E + iη`,
`m = msc(z)` (`QD.scStieltjes`, resp. `QD.mscBoundary E` at `η = 0`), the range `h(s) = heightLength (1 - s) η ≤ min(M^b, An)` of
Proposition 10.1 (`s < 1` at `η = 0`). The constants: `C_pr ≥ C_pr⁰` (walk estimate), the stopping constants `C_H > 0`,
`C_pos, C_mom > 4`,
`C_op > 16`, the working order `q ≥ 10003`; every admissible value is allowed (the paper's choice is one of them).

**Deterministic form.** "Up to the stopping time" is a statement at each time `s` at which the bounds (10.10) hold
(`QD.M6.StoppingBounds`, non-strict): for every Hermitian `H'` of range one (the path `H^Λ_s` at that time), every
`g` that is the upper solution (`η > 0`) or the positive branch (`η = 0`) of (2.2) with `H'` at `s`, and `G = G_s`. No
probability enters.

`Φ_ι = QD.resolventNoise S s G ι` ((10.14)), `(Φ_ι)_{xy} = QD.block`, `𝒲_𝒜 = QD.rootDrift S s G b` for the groups `b : Root Λ`,
`X⁺ = 𝒳(G, G^*)`; far interval: `QD.M6.IsFarTime C_pr q η x y s`, near interval its complement (§10.2).

Constants: the constant `C` of the lemma is "independent of `q, C_mom, C_op`" (proof, proof of Lemma 10.8, by (10.13)), chosen after
the
first constants `C_H, C_pos` of the order on (the bound `X⁺ ≤ C_pos f` enters the brackets) and before `q, C_mom, C_op, b`;
the constant `C_q` of (10.36) after all.

Clause map (paper clause; Lean form; difference and reason):

* "the brackets `∑_ι (Φ_ι)_{xy}(Φ_ι)_{xy}^*` and `∑_ι (Φ_ι)_{xy}^*(Φ_ι)_{xy}` are bounded in the positive semidefinite order by a
  constant times `∑_{a,a'} S_{aa'}(X⁺_s)_{a'y} G_{xa}G_{xa}^*`, `∑_{a,a'} S_{aa'}(X⁺_s)_{xa} G_{a'y}^*G_{a'y}`" ((10.33)):
  `C • RHS - bracket ⪰ 0`.
* "In operator norm and in the normalized Schatten norm `M^{-1/8}‖·‖₈`, respectively, both brackets are bounded on the far interval by
  `CC_op²h²f(x,y)`, `CC_mom h²f(x,y)`" ((10.34)) "and on the near interval by `CC_op^{3/2}h`, `CC_mom^{3/4}h`"
  ((10.35)): `QD.matOpNorm` and `M^{-1/8} QD.schattenNorm 8`.
* ((10.36)) "For every pair of unit vectors `ψ, ψ' ∈ ℂ^M`, at all times up to the stopping time,
  `∑_ι |ψ^*(Φ_ι)_{xy}ψ'|² ≤ (CC_op⁴/M)(f*f)(x,y)`, `‖∑_𝒜 (𝒲_𝒜)_{xy}‖ ≤ (C_q/M²) min(h^{3/2}, h²p(x,y))`":
  `(f*f)(x,y) = ∑_{u ∈ Λ} f(x,u)f(u,y)`.

Satisfiable and not vacuous: as `QD.M6Group.Stmt`.

Uses: Lemma 10.9 (the Schatten bounds and (10.36)), Lemma 10.10 (operator norm bounds and (10.36)).

Words of the paper's proof: (10.13), the positive and rank-one bracket estimates of Lemma 6.5 at order zero applied to
`GP_yG^*`, `G^*P_xG`; moving an endpoint by one step; summing the last line of (10.17); (10.7);
`M^{-1/8}‖G_{xa}G_{xa}^*‖₈ = Y_{xa}`;
(10.11), `∑_{|a-y| ≤ r} f(x,a) ≤ C(1+r)²`, Hölder, dyadic shells about `y`, geometric series. -/
def Stmt : Prop :=
  ∀ a b' : ℝ, -2 < a → a ≤ b' → b' < 2 → ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 → ∀ A : ℝ, 0 < A →
  ∃ Cpr₀ : ℝ, 1 ≤ Cpr₀ ∧ ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∀ CH Cpos : ℝ, 0 < CH → 4 < Cpos → ∃ C : ℝ, 0 < C ∧
  ∀ Cmom Cop : ℝ, 4 < Cmom → 16 < Cop → ∀ q : ℝ, 10003 ≤ q → ∀ b : ℝ, 0 < b →
  ∃ Cq : ℝ, 0 < Cq ∧ ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ n : ℕ, Real.log ((n : ℝ) + 1) ≤ (M : ℝ) ^ (0.95 : ℝ) →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ cd : Cond, (∀ x j, cstar ≤ cd x j) → (∀ x, cd.degree x ≤ 1 / 2) →
  ∀ E : ℝ, a ≤ E → E ≤ b' → ∀ η : ℝ, (η = 0 ∨ ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ 1)) →
  ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (η = 0 → s < 1) → heightLength (1 - s) η ≤ min ((M : ℝ) ^ b) (A * n) →
  ∀ H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, H'.IsHermitian → IsRangeOne H' → ∀ g : Λ → ℂ,
    let S := walkMatrix cd Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    (if 0 < η then IsUpperSolution H' S s z g else IsPositiveBranch H' S s E g) →
    M6.StoppingBounds S Cpr q CH Cpos Cmom Cop s η z m H' g →
    let G := shiftedResolvent H' S s z g
    let τ : ℝ := 1 - s
    let h : ℝ := heightLength τ η
    let f : Λ → Λ → ℝ := fun x y => M6.sqProfile Cpr q h x.1 y.1
    let p : Λ → Λ → ℝ := fun x y => profile Cpr q h x.1 y.1
    ∀ x y : Λ,
      let B : CubeDirection Λ M → Matrix (Fin M) (Fin M) ℂ := fun ι => block (resolventNoise S s G ι) x y
      let br₁ : Matrix (Fin M) (Fin M) ℂ := ∑ ι, B ι * (B ι)ᴴ
      let br₂ : Matrix (Fin M) (Fin M) ℂ := ∑ ι, (B ι)ᴴ * B ι
      -- (10.33)
      (C • (∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ a' y) • (block G x a * (block G x a)ᴴ)) - br₁).PosSemidef ∧
      (C • (∑ a : Λ, ∑ a' : Λ, ((S a a' : ℂ) * twoRes G Gᴴ x a) • ((block G a' y)ᴴ * block G a' y)) - br₂).PosSemidef ∧
      -- (10.34)
      (M6.IsFarTime Cpr q η x.1 y.1 s →
        matOpNorm br₁ ≤ C * Cop ^ 2 * h ^ 2 * f x y ∧ matOpNorm br₂ ≤ C * Cop ^ 2 * h ^ 2 * f x y ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 br₁ ≤ C * Cmom * h ^ 2 * f x y ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 br₂ ≤ C * Cmom * h ^ 2 * f x y) ∧
      -- (10.35)
      (¬ M6.IsFarTime Cpr q η x.1 y.1 s →
        matOpNorm br₁ ≤ C * Cop ^ (3 / 2 : ℝ) * h ∧ matOpNorm br₂ ≤ C * Cop ^ (3 / 2 : ℝ) * h ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 br₁ ≤ C * Cmom ^ (3 / 4 : ℝ) * h ∧
        (M : ℝ) ^ (-(1 / 8 : ℝ)) * schattenNorm 8 br₂ ≤ C * Cmom ^ (3 / 4 : ℝ) * h) ∧
      -- (10.36)
      (∀ ψ ψ' : Fin M → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 → ∑ i, ‖ψ' i‖ ^ 2 = 1 →
        ∑ ι, ‖star ψ ⬝ᵥ (B ι *ᵥ ψ')‖ ^ 2 ≤ C * Cop ^ 4 / M * ∑ u : Λ, f x u * f u y) ∧
      matOpNorm (∑ bA : Root Λ, block (rootDrift S s G bA) x y) ≤
        Cq / (M : ℝ) ^ 2 * min (h ^ (3 / 2 : ℝ)) (h ^ 2 * p x y)

end QD.M6Bracket
