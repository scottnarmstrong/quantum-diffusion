module

public import QD.Defs.M1.Lattice
public import Mathlib.Basic.Real.Basic

/-!
# Library: a coordinate difference is at most the `ℓ^∞` distance of sites
-/

public section

namespace QD.Lib.CoordDist

lemma abs_coord_sub_le_supDist (x y : Fin 3 → ℤ) (j : Fin 3) : |(x j : ℝ) - y j| ≤ supDist x y := by
  have h : (x j - y j).natAbs ≤ supDist x y :=
    Finset.le_sup (f := fun i => (x i - y i).natAbs) (Finset.mem_univ j)
  have h' : ((x j - y j).natAbs : ℝ) ≤ supDist x y := Nat.cast_le.2 h
  rwa [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub] at h'

end QD.Lib.CoordDist
