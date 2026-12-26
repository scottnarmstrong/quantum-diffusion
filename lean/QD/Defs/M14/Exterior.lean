module

public import QD.Defs.M14.Shells
public import QD.Defs.M9.Scalar

/-!
# The resolvent outside the ball, the hopping between shells, least singular values (§19)

Paper: §19.2: "With the scalar shift of Proposition 14.1, let
`z_* := E + iJ^{-10} + J^{-2} m_sc(E + iJ^{-10})`, `G^0 := (H^{Λ'}_{s_J} - z_*)^{-1}`. Let `G^e` be the inverse obtained by deleting
the rows and columns of `𝖢` before inversion, keeping the remaining diagonal blocks." §19.3: "For `0 ≤ k ≤ l` and
`s ∈ {s_J, 1}` let `𝒲_k(s) := (H^Λ_s)_{𝒮_{k+1}𝒮_k}` … For a rectangular matrix let `s_min` denote its least singular value, the
infimum of the output norm over unit inputs." §19.4: "Let `A_{s_J}(z)` be the matrix `A` with `H` replaced by `H^Λ_{s_J}` and `E`
by `z`, and let `ℛ_{s_J}` be the corresponding map with hopping `𝒲_l(s_J)`."

* `z_*` is C4's `QD.scalarShift J E` (the scalar shift of Proposition 14.1, first at §14.1, (14.2)) and `G^0` is C4's
  `QD.scalarResolvent J E H'`; not redefined here.
* `cubeToMat A`: a cube matrix as a matrix on `ℤ³ × Fin M`, extended by zero; then `A_{s_J}(z)` is
  `ballMatrix (cubeToMat H^Λ_{s_J}) x₀ l z` and `ℛ_{s_J}` is `shellLoad (cubeToMat H^Λ_{s_J}) x₀ l` (the ball and the next shell
  lie in the cube in every use).
* `G^e` is C2's deleted resolvent `𝒴^{(Ω)}` (§9.2): `QD.deletedResolvent H' (QD.scalarShift J E) 𝓑` with `H' = H^{Λ'}_{s_J}`
  and `𝓑 = QD.orbitalsOf M (Finset.univ.filter fun x : Λ' => x.1 ∈ 𝖢)` ("keeping the remaining diagonal blocks": the entries of
  `H'` are not changed); not redefined here. Statements assert `H'` Hermitian and `J > 0` (`Im z_* > 0`).
* `hoppingBlock A x₀ k = 𝒲_k(s)` for `A = H^Λ_s`.
* `leastSingularValue A = s_min(A) = inf_{‖u‖ = 1} ‖Au‖` (`0` for an empty input index).
-/

@[expose] public section

open Complex
open scoped Matrix

namespace QD

variable {M : ℕ}

/-- A matrix on the orbitals of a finite set of sites `Λ`, as a matrix on `ℤ³ × Fin M` extended by zero. -/
def cubeToMat {Λ : Finset Site} (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Mat M :=
  fun a b => if ha : a.1 ∈ Λ then if hb : b.1 ∈ Λ then A (⟨a.1, ha⟩, a.2) (⟨b.1, hb⟩, b.2) else 0 else 0

/-- The hopping block `𝒲_k(s) = (H^Λ_s)_{𝒮_{k+1}𝒮_k}` (§19.3), for `A = H^Λ_s`. -/
def hoppingBlock {Λ : Finset Site} (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Site) (k : ℕ) :
    Matrix (shellSet x₀ (k + 1) × Fin M) (shellSet x₀ k × Fin M) ℂ :=
  matCompress (cubeToMat A) (shellSet x₀ (k + 1)) (shellSet x₀ k)

/-- The least singular value `s_min(A) = inf_{‖u‖ = 1} ‖A u‖` of a rectangular matrix (§19.3). -/
noncomputable def leastSingularValue {m n : Type*} [Fintype m] [Fintype n] (A : Matrix m n ℂ) : ℝ :=
  ⨅ u : {u : n → ℂ // vecNorm2 u = 1}, vecNorm2 (A *ᵥ u.1)

end QD
