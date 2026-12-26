module

public import QD.Defs.M2.Localization

/-!
# Proposition 6.10 (Localization): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M2Localization

/-- **Proposition 6.10** (Definition 6.9,
  `QD.anchoredPart`).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field (`c_* ∈ (0, 1/12]`, `c_* ≤ c x j`, `c.degree x ≤ 1/2`), a cube `Λ` of
  side `n`, `S = QD.walkMatrix c Λ`.
* "Assume ((6.24))": `0 < r`, `0 < c₁`, `QD.IsEnergyFloor S ℰ r c₁` (as in Lemma 6.8).
* "`C`": the constant of Lemma 6.8, depending on `c₁, c_*`: `∃ C` after `c_*, c₁`.
* "Let `(Y_U)_U` be a finite family of site matrices with both sums zero": `Y : ι → Matrix Λ Λ ℂ`, `ι` finite,
  `QD.HasZeroSums (Y i)`.
* "For each `U` let `U₁ ⊂ U₂` be boxes and `o_U ∈ U₁`": `U₁ U₂ : ι → Finset ℤ³`, `U₁ i ⊆ U₂ i`, `o : ι → Λ`, `(o i).1 ∈ U₁ i`. The
  boxes need not lie in `Λ` (as printed, the earlier `U₂ i ⊆ Λ` removed): anchored parts read only pairs in
  `Λ × Λ`, and the proof applies Lemma 6.8 to `Uᵢ ∩ Λ`, a nonempty box (it contains `o`) with no larger sides or overlap.
* "the boxes `U_i` have side lengths at most `n_i` and overlap at most `m_i`, `i = 1, 2`, and `r ≤ n₁ ≤ n₂`":
  `QD.IsBoxWithSidesAtMost nᵢ (Uᵢ U)`, `QD.HasOverlapAtMost mᵢ Uᵢ`, `r ≤ n₁`, `n₁ ≤ n₂`.
* "`B_U` and `T_U` the parts of `Y_U` in `(U₂ × U₂) \ (U₁ × U₁)` and in the complement of `U₂ × U₂`, anchored at `o_U`":
  `QD.anchoredPart (Y i) (o i) P` with `P` the set of pairs `(x, y) ∈ Λ × Λ` in `(U₂ × U₂) \ (U₁ × U₁)`, resp. not in `U₂ × U₂`.
* ((6.28)) in `ℝ≥0∞` (relative norms may be `∞`):
  `‖∑ Y_U‖_ℰ ≤ C m₁ (n₁/r)² max_U (‖Y_U‖ + ‖B_U + T_U‖) + C m₂ (n₂/r)² max_U ‖B_U‖ + ‖∑ T_U‖_ℰ`; maxima are real `⨆` over the
  finite index (`0` for an empty family, where the left side is `0`).
* "If `U₁ = U₂` for every `U`, then `B_U = 0` and the second term is absent": a fourth conjunct, literally (`B_U = 0` when
  `U₁ i = U₂ i`; with it the second term vanishes in the displayed inequality).

Satisfiable and not vacuous: as for Lemma 6.8; for instance `Y = 0`, one box `U₁ = U₂ = Λ` of a cube of side `n ≥ r`.

Uses: Corollary 6.11 (proof), Lemma 13.8, Proposition 11.5 (with
(6.27), (6.26), (6.28)).

Words of the paper's proof: `A_U` the part in `U₁ × U₁`, `Y_U = A_U + B_U + T_U`, triangle inequality, Lemma 6.8 for `(A_U)` on
`U₁` and `(B_U)` on `U₂`. -/
def Stmt : Prop :=
  ∀ cstar c₁ : ℝ, 0 < cstar → cstar ≤ 1 / 12 → 0 < c₁ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r c₁ →
  ∀ (ι : Type) [Fintype ι] (Y : ι → Matrix Λ Λ ℂ), (∀ i, HasZeroSums (Y i)) →
  ∀ (U₁ U₂ : ι → Finset (Fin 3 → ℤ)) (o : ι → Λ) (n₁ n₂ : ℝ) (m₁ m₂ : ℕ),
    (∀ i, U₁ i ⊆ U₂ i ∧ (o i).1 ∈ U₁ i) →
    (∀ i, IsBoxWithSidesAtMost n₁ (U₁ i) ∧ IsBoxWithSidesAtMost n₂ (U₂ i)) →
    HasOverlapAtMost m₁ U₁ → HasOverlapAtMost m₂ U₂ → r ≤ n₁ → n₁ ≤ n₂ →
    let B : ι → Matrix Λ Λ ℂ := fun i => anchoredPart (Y i) (o i)
      (Finset.univ.filter fun p : Λ × Λ =>
        (p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i) ∧ ¬(p.1.1 ∈ U₁ i ∧ p.2.1 ∈ U₁ i))
    let T : ι → Matrix Λ Λ ℂ := fun i => anchoredPart (Y i) (o i)
      (Finset.univ.filter fun p : Λ × Λ => ¬(p.1.1 ∈ U₂ i ∧ p.2.1 ∈ U₂ i))
    relNorm ℰ (∑ i, Y i) ≤
        ENNReal.ofReal (C * m₁ * (n₁ / r) ^ 2 * ⨆ i, (matOpNorm (Y i) + matOpNorm (B i + T i))) +
        ENNReal.ofReal (C * m₂ * (n₂ / r) ^ 2 * ⨆ i, matOpNorm (B i)) + relNorm ℰ (∑ i, T i) ∧
      ∀ i, U₁ i = U₂ i → B i = 0

end QD.M2Localization
