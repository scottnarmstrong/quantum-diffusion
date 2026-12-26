module

public import QD.Defs.M12.Coefficients
public import QD.Defs.M1.Matrices
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Claim `DX1Claim` (proof of Proposition 17.1, the derivative bound (17.18)): the exact statement
-/

@[expose] public section

namespace QD.DX1Claim

/-- **Claim `DX1Claim`**, proof of Proposition 17.1 ("Since `∂_zG_1 = G_1²`, Cauchy–Schwarz … gives `∑_y|(∂_{z_1}X_1)_{xy}|
≤ M^{-1}‖P_xG_1(z_1)²‖_HS‖G_1(z_2)P_x‖_HS ≤ η^{-3}` … The same calculation for columns and for the second parameter gives, by
Schur's test, (17.18) `max_{i=1,2}‖∂_{z_i}X_1‖ ≤ η^{-3} ≤ J^{3ν}r^6`").

Clause map (paper clause; Lean form; difference and reason):

* Deterministic: any finite set of sites `Λ`, any Hermitian `H` on `Λ × Fin M` (the cube input at time one), `G_1(z) = (H -
  z)^{-1}`, `X_1(z_1, z_2) = QD.twoRes (G_1(z_1)) (G_1(z_2))`, two parameters with `|Im z_1| = |Im z_2| = η > 0` (the pairs of
  (17.2), in either order, and the equal-sign pairs, have common `|Im z| = η`).
* `∂_{z_i}X_1`: the matrix of the complex derivatives of the entries (matrices carry no norm instance); `‖·‖ = matOpNorm`.
* "`≤ η^{-3}`": for both parameters. "`η^{-3} ≤ J^{3ν}r^6`": for a pair of (17.2) (`QD.IsM12Pair J r ν E z_1 z_2`, `J, r >
  0`).

Satisfiable: `H = 0`, `z_1 = i`, `z_2 = -i`.

Uses: Proposition 17.2 (passing from a net of parameters to all), Proposition 17.1 (Step 5 ).

Words of the paper's justification: `∂_zG_1 = G_1²`; Cauchy–Schwarz in the orbital traces and the site index; Hilbert–Schmidt by
operator norm; Schur's test. -/
def Stmt : Prop :=
  ∀ (M : ℕ) (Λ : Finset Site) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ), H.IsHermitian →
  ∀ (z₁ z₂ : ℂ) (η : ℝ), 0 < η → |z₁.im| = η → |z₂.im| = η →
    let G : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z => (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹
    let D₁ : Matrix Λ Λ ℂ := fun x y => deriv (fun z => twoRes (G z) (G z₂) x y) z₁
    let D₂ : Matrix Λ Λ ℂ := fun x y => deriv (fun z => twoRes (G z₁) (G z) x y) z₂
    max (matOpNorm D₁) (matOpNorm D₂) ≤ η ^ (-3 : ℤ) ∧
    ∀ (J r ν E : ℝ), 0 < J → 0 < r → IsM12Pair J r ν E z₁ z₂ → η ^ (-3 : ℤ) ≤ J ^ (3 * ν) * r ^ 6

end QD.DX1Claim
