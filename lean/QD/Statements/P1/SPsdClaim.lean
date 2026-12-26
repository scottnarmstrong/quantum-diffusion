module

public import QD.Defs.M1.Walk
public import QD.Defs.Model.Conductance
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Text claim `SPsdClaim` (the lazy walk matrix is positive semidefinite): the exact statement

Source: §1, with
the walk on a cube of §3.1.
-/

@[expose] public section

namespace QD.SPsdClaim

/-- **Text claim `SPsdClaim`**, §1: "the lazy walk `S` on `ℤ³`, which jumps to each neighbor
with probability `κ` and stays with probability `1 - 6κ ≥ 1/2`, so that the matrix `S` is positive semidefinite."

Reading. The users (Lemma 5.5, Lemma 6.5) apply the claim to the walk of a cube or box `Λ` (§3.1; `QD.walkMatrix c Λ`, which adds
the conductance of every bond leaving `Λ` to the holding probability), and for the
conductances of (C3) (§1.2; the claim is the constant case `c ≡ κ ≤ 1/12`). The statement is therefore for every
finite set of sites `Λ` and every field with (C3); the operator on `ℓ²(ℤ³)` is not used by any statement, and no definition of it
as
a bounded operator exists in `QD/Defs`. The paper's own statement, for the walk on `ℤ³`, is
added as well, with matrix `QD.walk c` (`S_xy = c_xy`, `S_xx = 1 - ∑_y c_xy` ): diagonal `≥ 1/2`, nonnegative
entries, rows summing to one (`tsum`; each row has at most seven nonzero entries), and the quadratic form `⟨f, Sf⟩ ≥ 0` for
every finitely supported `f` (written as the double sum over any finite set `F` of sites, which is `⟨f𝟙_F, S f𝟙_F⟩`); positive
semidefiniteness of the bounded operator on `ℓ²` is its closure by density.

Clause map:
* "stays with probability `≥ 1/2`": `1/2 ≤ S_{xx}` for every `x ∈ Λ`.
* "jumps to each neighbor with probability `κ`" (`c_{xy}` under (C3)): `0 ≤ S_{xy}` (the entries are nonnegative); the rows sum
  to one (`∑_y S_{xy} = 1`, the walk is a transition matrix; it is what "transition probabilities" says, and the users read it).
* "so that the matrix `S` is positive semidefinite": `(walkMatrix c Λ).PosSemidef` (real symmetric, nonnegative quadratic form),
  and on `ℤ³` the nonnegative quadratic form of `QD.walk c` on finitely supported vectors.

Uses: Lemma 5.5 (§5.2), Lemma 6.5.

Not vacuous: `c = constCond (1/12)`, `Λ` a single site. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ Λ : Finset (Fin 3 → ℤ),
    let S := walkMatrix c Λ
    (∀ x : Λ, 1 / 2 ≤ S x x) ∧ (∀ x y : Λ, 0 ≤ S x y) ∧ (∀ x : Λ, ∑ y, S x y = 1) ∧ S.PosSemidef ∧
    -- the walk on `ℤ³` itself, on finitely supported vectors
    (∀ x : Site, 1 / 2 ≤ walk c x x) ∧ (∀ x y : Site, 0 ≤ walk c x y) ∧ (∀ x : Site, ∑' y, walk c x y = 1) ∧
    ∀ (F : Finset Site) (f : Site → ℝ), 0 ≤ ∑ x ∈ F, ∑ y ∈ F, f x * walk c x y * f y

end QD.SPsdClaim
