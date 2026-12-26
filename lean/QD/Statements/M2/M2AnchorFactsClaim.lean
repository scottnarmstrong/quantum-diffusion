module

public import QD.Defs.M2.Localization

/-!
# Claim `M2AnchorFactsClaim` (the anchored parts): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.M2AnchorFactsClaim

/-- **Claim `M2AnchorFactsClaim`**, §6.6 (after Definition 6.9,
`QD.anchoredPart Z o P = ∑_{(x,y) ∈ P} Z_{xy} (eₓ - e_o)(e_y - e_o)ᵗ`).

Clause map (paper clause; Lean form; difference and reason):

* Setting of Definition 6.9: "`Z` a site matrix with both sums zero and `o ∈ Λ`", on a cube `Λ` of side `n` (standing
  assumption §6): `QD.IsCubeOfSide Λ n`, `QD.HasZeroSums Z` where the paper assumes it, `o : Λ`, `P ⊆ Λ × Λ` a `Finset`.
* (a) "The part in `Λ × Λ` is `Z`": `QD.anchoredPart Z o Finset.univ = Z` for `Z` with both sums zero.
* (b) "Every partial sum has both sums zero and norm at most twice the sum of the absolute values of its selected entries
  `|Z_{xy}|`": for every `P` (and every `Z`: the zero sums of the part come from the factors `eₓ - e_o`, `e_y - e_o`; the paper's
  standing `Z` is a special case), `QD.HasZeroSums (QD.anchoredPart Z o P)` and
  `‖QD.anchoredPart Z o P‖ ≤ 2 ∑_{(x,y) ∈ P} |Z_{xy}|` (operator norm `QD.matOpNorm`).
* (c) "For zero column sums alone replace `e_y - e_o` by `e_y` and the factor two by `√2`": with
  `Z^{𝒫,col} := ∑_{(x,y) ∈ P} Z_{xy} (eₓ - e_o) e_yᵗ` (the paper's modified formula, written out): if `𝟙ᵗ Z = 0` then the part
  in `Λ × Λ` is `Z`; every part has zero column sums and norm at most `√2 ∑_{(x,y) ∈ P} |Z_{xy}|`.

Satisfiable and not vacuous: `Z = 1 - S` (both sums zero), any `o`, any `P`.

Uses: Proposition 6.10 (proof: `Y_U = A_U + B_U + T_U`), Corollary 6.11 (proof: `‖B_U‖ ≤ 2β₁`, …), Proposition 12.3
((6.27)); also proof of Lemma 10.7 (Step 4), proof of Proposition 11.5.

Words of the paper's justification: "all additional terms vanish on expanding" (zero sums of `Z`); `‖(eₓ - e_o)(e_y - e_o)ᵗ‖ ≤
2`. -/
def Stmt : Prop :=
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n → ∀ (Z : Matrix Λ Λ ℂ) (o : Λ),
    -- (a)
    (HasZeroSums Z → anchoredPart Z o Finset.univ = Z) ∧
    -- (b)
    (∀ P : Finset (Λ × Λ), HasZeroSums (anchoredPart Z o P) ∧
      matOpNorm (anchoredPart Z o P) ≤ 2 * ∑ p ∈ P, ‖Z p.1 p.2‖) ∧
    -- (c)
    ((fun _ => (1 : ℂ)) ᵥ* Z = 0 →
      (∑ p : Λ × Λ, Z p.1 p.2 • Matrix.vecMulVec (Pi.single p.1 (1 : ℂ) - Pi.single o 1) (Pi.single p.2 (1 : ℂ))) = Z) ∧
    ∀ P : Finset (Λ × Λ),
      (fun _ => (1 : ℂ)) ᵥ*
          (∑ p ∈ P, Z p.1 p.2 • Matrix.vecMulVec (Pi.single p.1 (1 : ℂ) - Pi.single o 1) (Pi.single p.2 (1 : ℂ))) = 0 ∧
      matOpNorm (∑ p ∈ P, Z p.1 p.2 • Matrix.vecMulVec (Pi.single p.1 (1 : ℂ) - Pi.single o 1) (Pi.single p.2 (1 : ℂ))) ≤
        √2 * ∑ p ∈ P, ‖Z p.1 p.2‖

end QD.M2AnchorFactsClaim
