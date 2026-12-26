module

public import QD.Defs.M14.Exterior
public import QD.Defs.M5.Linear

/-!
# Lemma 19.8 (the imaginary part on the image of the shell): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M14Elimination

/-- **Lemma 19.8** (setting §19.4; proof Lemma 19.8).

"On the event of Lemma 19.6 and Lemma 19.7, for `z = E, z_*` we have `‖A_{s_J}(z)^{-1}‖ ≤ J^{C^el_l ν₅}`,
`ℛ_{s_J}^*(Im G^0)ℛ_{s_J} ⪰ J^{-C^el_l ν₅} Id`."

Clause map (paper clause; Lean form; difference and reason):

* Deterministic: "On the event of Lemma 19.6 and Lemma 19.7" is read as the conclusions (19.2),
  (19.4) and the norm bounds of Lemma 19.7, for one matrix `H' = H^{Λ'}_{s_J}`, as hypotheses on the matrix (not on a
  probability). **Reading** (report): the lemma's content is this implication; its probability is that of the two lemmas.
* `C^el_l` "the constant of Lemma 19.8" (§19.1) depends on `l` only: `∀ l, ∃ C^el > 0`, then `ν₅`, `ν_e` with
  `0 < ν_e ≤ ν₅` (Lemma 19.7 takes `ν_e` far below `ν₅` `ν_e < ν_h(0)/100`, `ν_h(k_max+1) < ν₅/2`), and `∃ J₀` (the
  proof uses "`1 ≤ J^{C_lν₅}√v`" for large `J`), `∀ J ≥ J₀`.
* The matrix: `H'` Hermitian on the orbitals of a finite set `Λ'` containing `𝖢⁺ = shellBall x₀ (l+1)`, with blocks vanishing
  beyond `ℓ¹` distance one (the hopping structure; "each bond changes the `ℓ¹`-distance by one"); `M ≥ 1`; `E ∈ (-2, 2)`.
* `z_* = scalarShift J E`, `G^0 = scalarResolvent J E H'`, `G^e` as in `QD.M14Exterior.Stmt`; `A_{s_J}(z) = ballMatrix (cubeToMat H')
  x₀ l z`, `ℛ_{s_J} = shellLoad (cubeToMat H') x₀ l`, `𝒲_k = hoppingBlock H' x₀ k` (`QD.Defs.M14.Exterior`; the cubes `Λ, Λ'` agree
  on these blocks, §19.3).
* Conclusion for `z ∈ {E, z_*}`: `A_{s_J}(z)` invertible (added: the inverse bound is read at a true inverse) with
  `‖A_{s_J}(z)^{-1}‖ ≤ J^{C^el ν₅}`; and `ℛ^*(Im G^0)_{𝖢⁺𝖢⁺}ℛ - J^{-C^el ν₅} Id ⪰ 0`.

Not vacuous: the hypotheses are conditions on one Hermitian matrix, satisfied with high probability by `H^{Λ'}_{s_J}`
(Lemma 19.6, Lemma 19.7).

Uses: Lemma 19.9, Proposition 19.4; fixes `ν₅` with `C^el_l ν₅ + 3ν₀ < ν₄` (§19.1).

Words of the paper's proof: the imaginary part of the quadratic form gives `‖u_l‖ ≤ √v`; the descent (19.7); the exterior
equation with `Σ = 𝒲_l^* G^e 𝒲_l`, `‖Σ‖ ≤ J^{5ν_e}`; the Ward identity on `Λ'` and on its exterior part; (19.4). -/
def Stmt : Prop :=
  ∀ l : ℕ, ∃ Cel : ℝ, 0 < Cel ∧
  ∀ ν₅ νe : ℝ, 0 < ν₅ → 0 < νe → νe ≤ ν₅ → ∃ J₀ : ℝ, ∀ J : ℝ, J₀ ≤ J →
  ∀ M : ℕ, 1 ≤ M → ∀ E : ℝ, -2 < E → E < 2 → ∀ x₀ : Site,
  ∀ Λ' : Finset Site, shellBall x₀ (l + 1) ⊆ Λ' →
  ∀ H' : Matrix (Λ' × Fin M) (Λ' × Fin M) ℂ, H'.IsHermitian →
    (∀ a b : Λ' × Fin M, 1 < Site.norm1 (a.1.1 - b.1.1) → H' a b = 0) →
    let 𝓑 : Finset (Λ' × Fin M) := orbitalsOf M (Λ'.attach.filter fun x => x.1 ∈ shellBall x₀ l)
    let Ge : Mat M := fun a b => ∑ a' : (𝓑ᶜ : Finset (Λ' × Fin M)), ∑ b' : (𝓑ᶜ : Finset (Λ' × Fin M)),
      if a'.1.1.1 = a.1 ∧ a'.1.2 = a.2 ∧ b'.1.1.1 = b.1 ∧ b'.1.2 = b.2 then
        deletedResolvent H' (scalarShift J E) 𝓑 a' b' else 0
    let ImGe := matImPart (matCompress Ge (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1)))
    -- (19.2)
    (∀ 𝒜 : Finset Site, 𝒜 ⊆ shellSet x₀ (l + 1) → 𝒜.Nonempty →
      ((𝒜.card : ℝ) - 1 / 8) * M ≤ eigCountAtLeast (matImPart (matCompress Ge 𝒜 𝒜)) (J ^ (-νe))) →
    matOpNorm (matCompress Ge (shellSet x₀ (l + 1)) (shellSet x₀ (l + 1))) ≤ J ^ (3 * νe) →
    -- (19.4) and the norm bounds of Lemma 19.7
    (∀ k ≤ l, J ^ (-ν₅) ≤ leastSingularValue (hoppingBlock H' x₀ k)) →
    ((hoppingBlock H' x₀ l)ᴴ * ImGe * hoppingBlock H' x₀ l - ((J ^ (-(2 * ν₅)) : ℝ) : ℂ) • 1).PosSemidef →
    matOpNorm (matCompress (cubeToMat H') (shellBall x₀ l) (shellBall x₀ l)) ≤ J ^ νe →
    (∀ k ≤ l, ∀ u : shellSet x₀ k × Fin M → ℂ, vecNorm2 (hoppingBlock H' x₀ k *ᵥ u) ≤ J ^ νe * vecNorm2 u) →
    -- (19.6)
    (∀ z ∈ ({(E : ℂ), scalarShift J E} : Set ℂ),
      IsUnit (ballMatrix (cubeToMat H') x₀ l z) ∧
      matOpNorm (ballMatrix (cubeToMat H') x₀ l z)⁻¹ ≤ J ^ (Cel * ν₅)) ∧
    ((shellLoad (cubeToMat H') x₀ l)ᴴ *
        matCompress (cubeToMat (matImPart (scalarResolvent J E H'))) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) *
        shellLoad (cubeToMat H') x₀ l - ((J ^ (-(Cel * ν₅)) : ℝ) : ℂ) • 1).PosSemidef

end QD.M14Elimination
