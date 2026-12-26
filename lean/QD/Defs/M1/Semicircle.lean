module

public import QD.Defs.Model.Semicircle

/-!
# The semicircle density of states `v_*(E)` (§§3, 5, 6)

The semicircle law, its Stieltjes transform `msc` and the boundary value `msc(E+i0)` are `QD.semicircleLaw`,
`QD.scStieltjes` and `QD.mscBoundary` (`QD/Defs/Model/Semicircle.lean`). statements read `scStieltjes z` only at
`z.im ≠ 0` (at real `z` in `[-2, 2]` the integral is a junk value: statements assert `z.im ≠ 0`), and `mscBoundary E` for the
boundary value `msc(E+i0)`; the lower value `msc(E-i0)` is `conj (mscBoundary E)`.

Source: §2.1 (`v_*(E) = Im msc(E+i0) = √(4-E²)/2`).
-/

@[expose] public section

namespace QD

/-- `v_*(E) = Im msc(E + i0) = √(4 - E²)/2` (§2.1). -/
noncomputable def vStarReal (E : ℝ) : ℝ :=
  (mscBoundary E).im

end QD
