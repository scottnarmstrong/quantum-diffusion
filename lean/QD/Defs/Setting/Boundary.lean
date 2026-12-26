module

public import QD.Defs.Model.Semicircle
public import QD.Defs.M13.Multiplier
public import QD.Defs.Observables.Laws
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.Order.Basic

/-!
# The lattice resolvent blocks, their boundary values, `[Im G](E+i0)` on finitely many sites, the multiplier `𝗆_q` (§3)

Sources: Proposition 3.4 ("`G(z) = (H - z)⁻¹` is its resolvent on the
whole lattice"; "the limit `G_{xy}(E+i0) := lim_{η↓0} G_{xy}(E+iη)`"; "the matrix with the blocks
`[Im G]_{x_i x_{i'}}(E+i0) := (G_{x_i x_{i'}} - G^*_{x_{i'} x_i})(E+i0)/(2i)`, `1 ≤ i, i' ≤ k`"), Proposition 3.7 ("`𝗆_q` multiplies
the fiber
at each site `u` by `e^{iq·u/r}`").

* The resolvent of the closure of `H` is read through a Borel functional calculus `Φ` of it (as in Theorem 1, decision of
  `QD.Main.Stmt`): `G(z) = Φ (s ↦ (s - z)⁻¹)`, and `G_{xy}(z)` is `siteBlock`. `QD.latticeResolventBlock` takes `Φ` as
  data; statements assert `IsBorelCalculus (hamOp H).closure Φ` and `Im z ≠ 0` (for real `z` the function is unbounded and the
  value is junk).
* `QD.IsBoundaryBlock`: `B` is the limit `G_{xy}(E+i0)` (a characterized object: the limit need not exist; existence is
  Proposition 3.4 (ii), a separate statement; uniqueness is that of limits in a Hausdorff space).
* `QD.imBoundaryMatrix`, `QD.IsImBoundaryMatrix`: the matrix `[Im G](E+i0)` on a finite set `S` of sites, from boundary blocks.
* `QD.phaseMultiplier M q r = 𝗆_q`: `siteMultiplier` of `u ↦ e^{i q·u/r}`; it is also the middle factor of `Υ_q(t)`
  (`QD.upsilonOp`, `QD/Defs/M15/Upsilon.lean`, §20), which uses it.
-/

@[expose] public section

open Filter Topology

namespace QD

variable {M : ℕ}

/-- The block `G_{xy}(z) = P_x G(z) P_y`, read as an `M × M` matrix, of the resolvent `G(z) = (H - z)⁻¹ = Φ (s ↦ (s - z)⁻¹)` of the
closure of `H`, given a Borel functional calculus `Φ` of it (§3.3). Statements assert that `Φ` is the calculus
of `(hamOp H).closure` and `Im z ≠ 0`. -/
noncomputable def latticeResolventBlock (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (z : ℂ) (x y : Site) :
    Matrix (Fin M) (Fin M) ℂ :=
  siteBlock M (Φ fun s => ((s : ℂ) - z)⁻¹) x y

/-- `B` is the boundary value `G_{xy}(E+i0) = lim_{η↓0} G_{xy}(E+iη)` (Proposition 3.4 (ii)). -/
def IsBoundaryBlock (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (E : ℝ) (x y : Site) (B : Matrix (Fin M) (Fin M) ℂ) : Prop :=
  Tendsto (fun η : ℝ => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) (𝓝[>] 0) (𝓝 B)

/-- The matrix with the blocks `(B_{xx'} - B_{x'x}^*)/(2i)`, `x, x' ∈ S` (Proposition 3.4), from a family of `M × M` blocks
`B` indexed by the sites of the finite set `S`; with `B = G(E+i0)` it is `[Im G](E+i0)` on `S`. -/
noncomputable def imBoundaryMatrix {S : Finset Site} (B : S → S → Matrix (Fin M) (Fin M) ℂ) :
    Matrix (S × Fin M) (S × Fin M) ℂ :=
  fun p q => (2 * Complex.I)⁻¹ * (B p.1 q.1 p.2 q.2 - star (B q.1 p.1 q.2 p.2))

/-- `A` is the matrix `[Im G](E+i0)` restricted to the finite set `S` of sites (Proposition 3.4): the boundary values
`G_{xx'}(E+i0)` exist for `x, x' ∈ S` and `A` is built from them by `QD.imBoundaryMatrix`. -/
def IsImBoundaryMatrix (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (E : ℝ) (S : Finset Site)
    (A : Matrix (S × Fin M) (S × Fin M) ℂ) : Prop :=
  ∃ B : S → S → Matrix (Fin M) (Fin M) ℂ, (∀ x y : S, IsBoundaryBlock Φ E x.1 y.1 (B x y)) ∧ A = imBoundaryMatrix B

/-- The multiplier `𝗆_q` (Proposition 3.7): it multiplies the fiber at each site `u` by `e^{i q·u/r}`, for `q ∈ ℝ³` and
`r > 0`. -/
noncomputable def phaseMultiplier (M : ℕ) (q : R3) (r : ℝ) : Hil M →L[ℂ] Hil M :=
  siteMultiplier M fun u => Complex.exp (Complex.I * (inner ℝ q (r⁻¹ • Site.toE u) : ℂ))

end QD
