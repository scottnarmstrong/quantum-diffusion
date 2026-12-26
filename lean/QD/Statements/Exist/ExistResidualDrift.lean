module

public import QD.Defs.M3.Drift
public import QD.Defs.M7.Continuation

/-!
# Claim `ExistResidualDrift` (the residual drift of `X` is the sum of the root coefficients `Ψ_b`): the exact statement
-/

@[expose] public section

open scoped Matrix

namespace QD.ExistResidualDrift

/-- **Claim `ExistResidualDrift`**, §7.3: "Denote by `X_res` the drift summed over `𝒮` after
subtracting `∑_{𝗋∈𝒮} X S_𝗋 X`. Thus for all roots together we have (7.20) `dX = ∑_ι X'_ι dW_ι + (XSX + X_res) ds`. …
The residual drift consists of the two terms with `𝒲` in one position and the products of the two noise coefficients with the
same `ι`, except for the product of the two terms `-GV_ιG`. This last product summed over the directions of `𝗋` gives `XS_𝗋X`."
With §11.2 ((11.10): "`dX⁺_s = X⁺_sSX⁺_s ds + ∑_ι N_ι dW_ι + Υ_X ds`. … the contraction
of the two terms `-G_sV_ιG_s` and their adjoints gives `X⁺_sSX⁺_s`, by the covariance of (H). All remaining drift terms are
included in `Υ_X`.").

Clause map (paper clause; Lean form; difference and reason):
* Setting of §§7–11 (as in `QD.M2CovarianceClaim.Stmt`, `QD.M3Residual.Stmt`): `c_* ∈ (0, 1/12]`, a cube `Λ` of side `n`, a field
  with `c ≥ c_*` and degrees `≤ 1/2` ((C3)), `S = QD.walkMatrix c Λ`, `M ≥ 1`; every time `s` and every pair of matrices
  `G₁, G₂` (the identities are algebraic: no resolvent or invertibility hypothesis is needed).
* (1) "The residual drift consists of …; this last product summed over the directions of `𝗋` gives `XS_𝗋X`": for every set `𝒮`
  of roots, `QD.M3.residualDrift S s G₁ G₂ 𝒮` (the drift `QD.M3.pairDriftOn` over `𝒮` minus `∑_{𝗋∈𝒮} X S_𝗋 X`) equals
  `∑_{b∈𝒮} QD.pairRootDrift S s G₁ G₂ b` (the coefficients `Ψ_b` of §6.1, which omit the product of the two terms `-GV_ιG`).
* (2) "All remaining drift terms are included in `Υ_X`": `QD.M7.remainderDrift S s G₁ G₂` (`∑_b Ψ_b`, C3's `Υ_X`) is `X_res` for all roots,
  `QD.M3.residualDrift S s G₁ G₂ univ`.
* (3) (7.20), drift part, "for all roots together": `QD.M3.pairDriftOn S s G₁ G₂ univ = XSX + Υ_X` with
  `X = QD.twoRes G₁ G₂` (uses `∑_b S_b = S`).

Not vacuous: no hypothesis beyond the setting, which is satisfiable (constant field `1/12`).

Uses: Lemma 7.8, Lemma 7.13, `M3BoxaltClaim` (they bound `X_res = QD.M3.residualDrift`), Lemma 11.3,
Lemma 11.4 (they read `Υ_X = QD.M7.remainderDrift`), Lemma 6.2 and Lemma 7.10 (they read `Ψ_b =
QD.pairRootDrift`): the proofs of §11 bound `Υ_X` by the §7 bounds on `X_res`, and the §7 proofs bound `X_res` root by root.

Words of the justification: the product formula (6.8); `G'_ι = -G V'_ι G` (`(-A)(-B) = AB`); in the form of
`M2CovarianceClaim` (1), (4); linearity of `𝓘 = (1 - τX⁺⁺S)⁻¹` in the trace drift. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
    let S := walkMatrix c Λ
    ∀ (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ),
      -- (1)
      (∀ 𝒮 : Finset (Root Λ), M3.residualDrift S s G₁ G₂ 𝒮 = ∑ b ∈ 𝒮, pairRootDrift S s G₁ G₂ b) ∧
      -- (2)
      M7.remainderDrift S s G₁ G₂ = M3.residualDrift S s G₁ G₂ Finset.univ ∧
      -- (3)
      M3.pairDriftOn S s G₁ G₂ Finset.univ =
        twoRes G₁ G₂ * cplx S * twoRes G₁ G₂ + M7.remainderDrift S s G₁ G₂

end QD.ExistResidualDrift
