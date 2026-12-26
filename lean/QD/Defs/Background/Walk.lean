module

public import QD.Defs.M1.Lattice

/-!
# The `k`-step transition kernel of the conductance walk on `ℤ³`

* `QD.walkPow c k x y`: the `k`-step transition kernel `(S^k)_{xy}` of the walk `S = QD.walk c` on `ℤ³` (proof of Lemma
  5.5).
-/

@[expose] public section

namespace QD

/-- The `k`-step transition kernel `(S^k)_{xy}` of the walk `S = QD.walk c` on `ℤ³` (the matrix power of the infinite matrix
`S`, proof of Lemma 5.5). `S_xz` vanishes unless `|x - z|₁ ≤ 1`, so the sum over `z` in `(S^{k+1})_{xy} = ∑_z S_xz (S^k)_zy` is
the
finite sum over the `ℓ^∞` unit box `box (x - 1) (x + 1)` (27 sites, which contains the 7 sites where `S_x·` can be nonzero). -/
noncomputable def walkPow (c : Cond) : ℕ → Site → Site → ℝ
  | 0, x, y => if x = y then 1 else 0
  | k + 1, x, y => ∑ z ∈ box (x - 1) (x + 1), walk c x z * walkPow c k z y

/-- The zeroth power is the identity matrix. -/
example (c : Cond) (x : Site) : walkPow c 0 x x = 1 := by
  simp [walkPow]

end QD
