module

public import QD.Defs.M2.Localization

/-!
# Lemma 6.8 (Localization in the relative norm): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M2Boxes

/-- **Lemma 6.8** (setting §6.6).

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: "a conductance field `c` satisfying (C3)", "a cube `Λ` of side `n` with the walk matrix
  `S`": `c_* ∈ (0, 1/12]`, `∀ x j, c_* ≤ c x j`, `∀ x, c.degree x ≤ 1/2` (form of (C3) for one field),
  `QD.IsCubeOfSide Λ n`, `S = QD.walkMatrix c Λ`. The real parts / heights of spectral parameters do not enter.
* "Assume ((6.24))" ("`ℰ` a spectral function of `Id - S` satisfying, for some `r > 0` and `c₁ > 0`,
  `ℰ ⪰ c₁ min(Id, r²(Id - S))`"): `0 < r`, `0 < c₁`, `QD.IsEnergyFloor S ℰ r c₁`.
* "Let `n' ≥ r`": `r ≤ n'` (real).
* "boxes `Q` of side lengths at most `n'` and overlap at most `m`": a finite family `Q : ι → Finset ℤ³` with
  `QD.IsBoxWithSidesAtMost n' (Q i)` and `QD.HasOverlapAtMost m Q` (indices counted). Added: `Q i ⊆ Λ` (the
  boxes are sets of sites of the cube; the mean `f_Q` and `𝟙_Q` are on sites of `Λ`, `boxMean` docstring).
* "with `C` depending on `c₁` and `c_*`": `∃ C` after `c_*, c₁`, before `n, Λ, c, ℰ, r, n', m` and the boxes.
* ((6.25)) "`∑_Q ‖𝟙_Q(f - f_Q)‖² ≤ C m (n'/r)² ⟨f, ℰ f⟩`": for every real `f : Λ → ℝ`, with
  `‖𝟙_Q(f - f_Q)‖² = ∑_{x ∈ Λ ∩ Q} (f x - f_Q)²`, `f_Q = QD.boxMean Q f`, and `⟨f, ℰ f⟩ = Re(f^* ℰ f)` (`ℰ` is complex-typed; for
  the real symmetric `ℰ` of the paper the real part is the form itself).
* ((6.26)) "If each `Z_Q` is supported in `Q × Q` and has zero row and column sums, then
  `‖∑_Q Z_Q‖_ℰ ≤ C m (n'/r)² max_Q ‖Z_Q‖`": `Z : ι → Matrix Λ Λ ℂ` with `Z i x y = 0` unless `x, y ∈ Q i`, `QD.HasZeroSums`,
  `QD.relNorm ℰ (∑ i, Z i) ≤ ENNReal.ofReal (C m (n'/r)² ⨆ᵢ ‖Z i‖)` (operator norm `QD.matOpNorm`; the real `⨆` over a finite
  type is the maximum, and `0` for an empty family, where the left side is `0`).

Satisfiable and not vacuous: `ℰ = ℰ_{τ,a}` satisfies the floor with `c₁ = 1/2`, `r ≤ τ^{-1/2}` (`M2FloorClaim`); single boxes of
side `n'` with overlap `1` exist; the relative norm is `ℝ≥0∞`-valued (`∞` is not a junk value: the conclusion asserts finiteness).

Uses: Lemma 6.12 (proof, (6.25)), Proposition 6.10 ((6.26) for `(A_U)` on `U₁` and `(B_U)` on `U₂`),
Lemma 14.20 ((6.25)), Lemma 14.13 (§14.9), Proposition 11.5 ((6.26)),
Proposition 12.3 ((6.26)).

Words of the paper's proof: spectral split of `f` at `r^{-2}`; Poincaré on boxes by telescoping along lines and averaging in three
coordinates, `S_{xy} ≥ c_*` on internal bonds; overlap `m`; Cauchy–Schwarz after subtracting box means on both sides. -/
def Stmt : Prop :=
  ∀ cstar c₁ : ℝ, 0 < cstar → cstar ≤ 1 / 12 → 0 < c₁ →
  ∃ C : ℝ, 0 < C ∧
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (ℰ : Matrix Λ Λ ℂ) (r : ℝ), 0 < r → IsEnergyFloor (walkMatrix c Λ) ℰ r c₁ →
  ∀ n' : ℝ, r ≤ n' →
  ∀ (m : ℕ) (ι : Type) [Fintype ι] (Q : ι → Finset (Fin 3 → ℤ)),
    (∀ i, IsBoxWithSidesAtMost n' (Q i) ∧ Q i ⊆ Λ) → HasOverlapAtMost m Q →
    -- (6.25)
    (∀ f : Λ → ℝ,
      ∑ i, ∑ x : Λ with x.1 ∈ Q i, (f x - boxMean (Q i) f) ^ 2 ≤
        C * m * (n' / r) ^ 2 * (star (fun x => (f x : ℂ)) ⬝ᵥ (ℰ *ᵥ fun x => (f x : ℂ))).re) ∧
    -- (6.26)
    ∀ Z : ι → Matrix Λ Λ ℂ, (∀ i (x y : Λ), (x.1 ∉ Q i ∨ y.1 ∉ Q i) → Z i x y = 0) → (∀ i, HasZeroSums (Z i)) →
      relNorm ℰ (∑ i, Z i) ≤ ENNReal.ofReal (C * m * (n' / r) ^ 2 * ⨆ i, matOpNorm (Z i))

end QD.M2Boxes
