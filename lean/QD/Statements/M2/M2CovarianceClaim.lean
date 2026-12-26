module

public import QD.Defs.M2.Ito

/-!
# Claim `M2CovarianceClaim` (the three contractions (6.2)): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2CovarianceClaim

/-- **Claim `M2CovarianceClaim`**, §6.1 ((6.2)), with the facts on the roots and
directions that no other statement contains.

Clause map (paper clause; Lean form; difference and reason):

* Setting (§6): (C3) for the field (`c_* ∈ (0, 1/12]`), a cube `Λ` of side `n`, `S = QD.walkMatrix c Λ`, `M ≥ 1`
  orbitals; roots `b : QD.Root Λ`, `S_b = QD.rootMatrix S b`; directions `V_ι = QD.direction S ι`, `ι : QD.CubeDirection Λ M`,
  "`ι ∈ b`" is `ι.root = b`.
* (1) "`∑_{ι∈b} V_ι Z V_ι = diag(S_b⟨Z⟩)`" for every orbital `Z`: `QD.orbDiag (S_b *ᵥ QD.siteTraces Z)`.
* (2) "`∑_{ι∈b} |Tr Z V_ι|² = M^{-1} ∑_{x,y} (S_b)_{xy} ‖Z_{yx}‖²_HS`": literally (`QD.hsNorm`, `QD.block`).
* (3) "`∑_{ι∈b} (V_ι)_{xy} Tr Z V_ι = M^{-1}(S_b)_{xy} Z_{xy}`": as `M × M` blocks, for all sites `x, y`.
* Added (facts stated at §6.1 that the proofs of Lemma 6.1, Lemma 6.3 and Lemma 6.5 use and that no statement contains): (4)
  "Thus `∑_b S_b = S`"; (5) "They are orthogonal for the Hilbert–Schmidt inner product and
  `‖V_ι‖²_HS ≤ M^{-1}`": `Tr(V_ι^* V_κ) = 0` for `ι ≠ κ`, `‖V_ι‖²_HS ≤ M^{-1}`.

Satisfiable and not vacuous: identities for every `Z`, under (C3) (which makes the square roots in `V_ι` real: `S_{xy} ≥ 0`).

Uses: Lemma 6.1 (proof, cancellation of `G diag(S_b g) G`), Lemma 6.2 (proof, `∑ V GP_yG V = diag(S_bXe_y)`),
Lemma 6.5 (proof), Lemma 7.7, Lemma 7.3, Lemma 10.5 (§10.3).

Words of the paper's justification: "summing the products of two entries of `V_ι` pairs an entry with its reverse, with weight
`(S_b)_{xy}/M`. Conjugating the second entry pairs the first with itself instead. The two directions at a strictly upper
triangular entry have squares of opposite signs." -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
    let S := walkMatrix c Λ
    let V : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := direction S
    (∀ (b : Root Λ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      -- (1)
      ∑ ι : CubeDirection Λ M with ι.root = b, V ι * Z * V ι = orbDiag (cplx (rootMatrix S b) *ᵥ siteTraces Z) ∧
      -- (2)
      ∑ ι : CubeDirection Λ M with ι.root = b, ‖(Z * V ι).trace‖ ^ 2 =
        (M : ℝ)⁻¹ * ∑ x : Λ, ∑ y : Λ, rootMatrix S b x y * hsNorm (block Z y x) ^ 2 ∧
      -- (3)
      ∀ x y : Λ, ∑ ι : CubeDirection Λ M with ι.root = b, (Z * V ι).trace • block (V ι) x y =
        ((M : ℂ)⁻¹ * (rootMatrix S b x y : ℂ)) • block Z x y) ∧
    -- (4)
    ∑ b : Root Λ, rootMatrix S b = S ∧
    -- (5)
    (∀ ι κ : CubeDirection Λ M, ι ≠ κ → ((V ι)ᴴ * V κ).trace = 0) ∧
    ∀ ι : CubeDirection Λ M, hsNorm (V ι) ^ 2 ≤ (M : ℝ)⁻¹

end QD.M2CovarianceClaim
