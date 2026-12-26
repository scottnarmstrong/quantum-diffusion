module

public import QD.Defs.M2.Ito
public import QD.Defs.M2.Displacement
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Lemma 6.5 (Brackets): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M2Bracket

/-- **Lemma 6.5**.

Clause map (paper clause; Lean form; difference and reason):

* Standing assumptions of §6: (C3) for the field (`c_* ∈ (0, 1/12]`), a cube `Λ` of side `n ≥ 1`, `S = QD.walkMatrix c Λ`,
  `M ≥ 1` orbitals; time `s ∈ [0, 1]`, `τ = 1 - s`. The directions are `V_ι = QD.direction S ι` (§6.1), the modified directions
  `V'_ι = QD.modDirection S s G V_ι` ((6.3)), and `V^{(j)}_ι = γ_{|j|}^{-1} (V'_ι)^{[j]}` (`QD.orbDisplaceNorm γ j`, §6.3)
  for a denominator sequence `γ` (`QD.IsDenominatorSeq` ).
* "Assume ((6.17))" (§6.4, "at the current upper parameter"): `IsUnit (1 - τX⁺⁺S)` (so that `𝓘` in (6.3) is
  defined, as the paper presupposes) and `‖𝓘‖ + τ‖X⁺‖ ≤ C₀`, with `X⁺ = 𝒳(G, G^*)`, `X⁺⁺ = 𝒳(G, G)`. Generalization: `G`
  is any orbital matrix; the proof (proof of Lemma 6.5) uses only ((6.17)), ((6.2)), `S_{xx} ≥ 1/2` and the bounded degree,
  so no spectral or solution hypothesis on `G` is needed (the paper's `G` is the resolvent at the current upper parameter, an
  instance).
* "with `C` depending only on `C₀`": `∀ C₀ ∃ C` first, before `c_*` and all data.
* "For every `j ∈ ℕ₀³`, `Z ⪰ 0` and `Z'` of rank one": `j : Fin 3 → ℕ`; `Z.PosSemidef`; rank at most one as
  `Z' = vecMulVec u w` (rank zero included, trivially).
* ((6.18), first) "`∑_ι V^{(j)}_ι Z (V^{(j)}_ι)^* ⪯ Cγ_{|j|}^{-2} diag(S⟨Z⟩)`" and "also with the adjoint order reversed":
  `PosSemidef (Cγ^{-2} diag(S⟨Z⟩) - ∑ …)` for both orders; `diag(S⟨Z⟩) = QD.orbDiag (S *ᵥ QD.siteTraces Z)`.
* ((6.18), second) "`∑_ι |Tr Z'V^{(j)}_ι|² ≤ Cγ_{|j|}^{-2} M^{-1} ∑_{x,y} S_{xy} ‖Z'_{yx}‖²_HS`": literally
  (`‖·‖_HS = QD.hsNorm`, blocks `QD.block`). "For arbitrary `Z'` multiply the second right side by `M`": a third clause, for
  every `Z'`.
* "The bounds hold for every subset of directions on the left": every sum is over an arbitrary `Finset` `D` of directions
  (the full sum is `D = univ`).
* "and `‖V'_ι‖ ≤ C/√M ≤ (n+M)^C`": both inequalities, for every direction.
* Added additional clause ((6.20), proof of Lemma 6.5, an in-proof display used by Lemma 7.7 ): for every `Z'`,
  `∑_ι |Tr Z' τ diag(Sf_ι)|² ≤ C M^{-1} ∑_x |Tr Z'_{xx}|²`, with `f_ι = QD.traceCoeff S s G V_ι`.

Satisfiable and not vacuous: ((6.17)) holds at the paper's parameters (`M2GapClaim`); e.g. `s = 1` (`τ = 0`, `𝓘 = Id`) with
any `G` and `C₀ = 1`. The inequalities are between actual sums (finite), with no junk inverse (`IsUnit` assumed).

Uses: Lemma 7.7 (with (6.20)), Lemma 7.3 (rank one), Lemma 10.8,
Lemma 13.10, Lemma 8.20, Lemma 8.19, Lemma 8.17, Lemma 8.18 (§8.3, proof of Lemma 8.17, proof of Lemma 8.20; nonzero
displacements),
Lemma 11.4, Lemma 18.5 (§18.1, rank one at displacement zero).

Words of the paper's proof: the map from Brownian coordinates to `τS∑u_ιf_ι` ((6.19), seven shifts, Cauchy–Schwarz); duality
((6.20)); `S_{xx} ≥ ½`; two-square inequality with ((6.2)); for `j ≠ 0` the diagonal correction vanishes and
`|(x-y)^j| ≤ 1` on bonds. -/
def Stmt : Prop :=
  ∀ C₀ : ℝ, 0 < C₀ → ∃ C : ℝ, 0 < C ∧
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), 1 ≤ n → IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (M : ℕ), 1 ≤ M → ∀ (s : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), 0 ≤ s → s ≤ 1 →
    let S := walkMatrix c Λ
    IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes G G * cplx S)) →
    matOpNorm (traceSolve S s G) + (1 - s) * matOpNorm (twoRes G Gᴴ) ≤ C₀ →
    -- (6.18) for every subset of directions
    (∀ (γ : ℕ → ℝ), IsDenominatorSeq γ → ∀ (j : Fin 3 → ℕ) (D : Finset (CubeDirection Λ M)),
      let V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
        fun ι => orbDisplaceNorm γ j (modDirection S s G (direction S ι))
      (∀ Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Z.PosSemidef →
        (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
            ∑ ι ∈ D, V ι * Z * (V ι)ᴴ).PosSemidef ∧
        (((C * (γ (multiIndexAbs j) ^ 2)⁻¹ : ℝ) : ℂ) • orbDiag (cplx S *ᵥ siteTraces Z) -
            ∑ ι ∈ D, (V ι)ᴴ * Z * V ι).PosSemidef) ∧
      (∀ u w : Λ × Fin M → ℂ,
        ∑ ι ∈ D, ‖(Matrix.vecMulVec u w * V ι).trace‖ ^ 2 ≤
          C * (γ (multiIndexAbs j) ^ 2)⁻¹ * (M : ℝ)⁻¹ *
            ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block (Matrix.vecMulVec u w) y x) ^ 2) ∧
      ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
        ∑ ι ∈ D, ‖(Z' * V ι).trace‖ ^ 2 ≤
          C * (γ (multiIndexAbs j) ^ 2)⁻¹ * ∑ x : Λ, ∑ y : Λ, S x y * hsNorm (block Z' y x) ^ 2) ∧
    -- `‖V'_ι‖ ≤ C/√M ≤ (n+M)^C`
    (∀ ι : CubeDirection Λ M, matOpNorm (modDirection S s G (direction S ι)) ≤ C / √M ∧
      C / √M ≤ ((n + M : ℕ) : ℝ) ^ C) ∧
    -- (6.20)
    ∀ Z' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      ∑ ι : CubeDirection Λ M,
          ‖(Z' * (((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ traceCoeff S s G (direction S ι)))).trace‖ ^ 2 ≤
        C * (M : ℝ)⁻¹ * ∑ x : Λ, ‖(block Z' x x).trace‖ ^ 2

end QD.M2Bracket
