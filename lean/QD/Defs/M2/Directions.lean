module

public import QD.Defs.M1.Walk
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.Analysis.Matrix.MeasurableSpace

/-!
# Roots, Brownian directions and the Hermitian Brownian motion on a cube (§§3, 6)

Sources: §3.1 ("Let `H^Λ_s`, `0 ≤ s ≤ 1`, be the Hermitian Brownian motion on `Λ`, started at zero, whose law
at time `s` is given by (H) with these variances multiplied by `s`. All cubes use one family of Brownian paths on the lattice, with
`H` as the matrix at time one; the site blocks next to the faces of a cube are rescaled to their variances in the cube."),
§6.1 (roots `b`, `S_b`, the directions `V_ι`, `H^Λ_s = ∑_ι V_ι W_ι(s)`, the filtration, Brownian intervals).

**Construction.** The lattice carries one family `W` of real Brownian motions indexed by `QD.LatticeDirection M`: for every site
`x` and orbital `a` a real diagonal direction; for every site `x` and orbitals `a < b` a real and an imaginary direction; for every
bond `{x, x + eᵢ}` and orbitals `a, b` a real and an imaginary direction. On a cube `Λ` with walk matrix `S = S^Λ`,
`H^Λ_s = ∑_ι W_ι(s) V_ι` (`QD.hermitianBM`), where `V_ι` has the entry `√(S_{xx}/M)` (diagonal), `√(S_{xy}/(2M))` or
`i√(S_{xy}/(2M))` (off the diagonal, with the conjugate entry at the transposed position). The cube uses the lattice paths of its own
entries, and its site blocks carry the variances `S^Λ_{xx}/M` of the cube: this is the paper's coupling ("rescaled to their variances
in the cube"). Bonds `{x, x + eᵢ}` are oriented from `x`, which gives the paper's "strictly upper triangular entries" for bond blocks
without a global order on sites. Time is `ℝ≥0` (Mathlib's Brownian motion); the paper uses `s ∈ [0, 1]`.

Time `s` is the time of the flow; `M` the number of orbitals; `S : Matrix Λ Λ ℝ` the walk matrix (`QD.walkMatrix c Λ`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ComplexConjugate

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The nearest-neighbour bonds `{x, x + eᵢ}` of `Λ` (both endpoints in `Λ`), oriented from `x`. -/
abbrev BondIndex (Λ : Finset (Fin 3 → ℤ)) : Type :=
  {p : Λ × Fin 3 // p.1.1 + coordVec p.2 ∈ Λ}

/-- The upper endpoint `x + eᵢ` of an oriented bond. -/
def BondIndex.upper (b : BondIndex Λ) : Λ :=
  ⟨b.1.1.1 + coordVec b.1.2, b.2⟩

/-- A root is a site or an unordered nearest-neighbour bond of `Λ` (§6.1). -/
abbrev Root (Λ : Finset (Fin 3 → ℤ)) : Type :=
  Λ ⊕ BondIndex Λ

/-- The site to which a root is assigned: a site to itself, a bond `{x, x + eᵢ}` to `x` (§6.1, "We assign each bond to
one of its endpoints"). -/
def Root.site : Root Λ → Λ
  | .inl x => x
  | .inr b => b.1.1

/-- The matrix `S_b`, equal to `S` on the diagonal entry of the site `b` or on the two orientations of the bond `b`, and zero
elsewhere; `∑_b S_b = S` for a walk with nearest-neighbour bonds (§6.1). -/
def rootMatrix (S : Matrix Λ Λ ℝ) : Root Λ → Matrix Λ Λ ℝ
  | .inl x => fun y y' => if y = x ∧ y' = x then S y y' else 0
  | .inr b => fun y y' => if (y = b.1.1 ∧ y' = b.upper) ∨ (y = b.upper ∧ y' = b.1.1) then S y y' else 0

/-- Pairs of orbitals `a < b` at a site of `Λ` (the strictly upper triangular entries of a site block). -/
abbrev SiteOffIndex (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  {p : Λ × Fin M × Fin M // p.2.1 < p.2.2}

/-- The Brownian directions of a cube (§6.1): real diagonal directions `(x, a)`; real (`false`) and imaginary (`true`)
directions for the strictly upper entries `(x, a, b)`, `a < b`, of each site block; real and imaginary directions for all entries
`(a, b)` of the block of each bond `{x, x + eᵢ}` (oriented from `x`). Each site contributes `M²` directions and each bond `2M²`. -/
abbrev CubeDirection (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) : Type :=
  (Λ × Fin M) ⊕ (SiteOffIndex Λ M × Bool) ⊕ (BondIndex Λ × Fin M × Fin M × Bool)

/-- The Brownian directions of the lattice `ℤ³` with `M` orbitals, indexing the one family of Brownian paths used by all cubes
(§3.1). -/
abbrev LatticeDirection (M : ℕ) : Type :=
  ((Fin 3 → ℤ) × Fin M) ⊕ ({p : (Fin 3 → ℤ) × Fin M × Fin M // p.2.1 < p.2.2} × Bool) ⊕
    (((Fin 3 → ℤ) × Fin 3) × Fin M × Fin M × Bool)

/-- The lattice direction of a direction of the cube (the same matrix entry of the lattice). -/
def CubeDirection.toLattice : CubeDirection Λ M → LatticeDirection M
  | .inl (x, a) => .inl (x.1, a)
  | .inr (.inl (p, r)) => .inr (.inl (⟨(p.1.1.1, p.1.2.1, p.1.2.2), p.2⟩, r))
  | .inr (.inr (b, a, a', r)) => .inr (.inr ((b.1.1.1, b.1.2), a, a', r))

/-- The root of a direction: the site of a site-block entry, the bond of a bond-block entry (§6.1, "`ι ∈ b`"). -/
def CubeDirection.root : CubeDirection Λ M → Root Λ
  | .inl (x, _) => .inl x
  | .inr (.inl (p, _)) => .inl p.1.1
  | .inr (.inr (b, _)) => .inr b

/-- The Hermitian matrix with entry `w` at `(p, q)` and `conj w` at `(q, p)` (for `p ≠ q`). -/
def hermPair {ι : Type*} [DecidableEq ι] (p q : ι) (w : ℂ) : Matrix ι ι ℂ :=
  fun r t => (if r = p ∧ t = q then w else 0) + (if r = q ∧ t = p then conj w else 0)

/-- The direction `V_ι` (§6.1): for a diagonal entry at `x`, the real direction of size `√(S_{xx}/M)`; for a strictly upper
triangular entry at sites `x, y`, the Hermitian matrices with that entry equal to `√(S_{xy}/(2M))` (real) or `i √(S_{xy}/(2M))`
(imaginary) and all their other entries on and above the diagonal zero. -/
noncomputable def direction (S : Matrix Λ Λ ℝ) : CubeDirection Λ M → Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  | .inl (x, a) => fun r t => if r = (x, a) ∧ t = (x, a) then ((√(S x x / M) : ℝ) : ℂ) else 0
  | .inr (.inl (p, im)) =>
      hermPair (p.1.1, p.1.2.1) (p.1.1, p.1.2.2) (((√(S p.1.1 p.1.1 / (2 * M)) : ℝ) : ℂ) * if im then Complex.I else 1)
  | .inr (.inr (b, a, a', im)) =>
      hermPair (b.1.1, a) (b.upper, a') (((√(S b.1.1 b.upper / (2 * M)) : ℝ) : ℂ) * if im then Complex.I else 1)

/-- The Hermitian Brownian motion on the cube, `H^Λ_s = ∑_ι V_ι W_ι(s)` (§6.1, §3.1), built from the one
family `W` of lattice Brownian paths. With `S = QD.walkMatrix c Λ` and `W` as in `QD.IsBrownianFamily`, its law at time `s` is
(H) with the variances `S^Λ_{xy}/M` multiplied by `s` (a claim of the paper "By we may write"). -/
noncomputable def hermitianBM {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ ι : CubeDirection Λ M, ((W ι.toLattice s ω : ℝ) : ℂ) • direction S ι

/-- `W = (W_ι)_ι` is a family of independent standard real Brownian motions (Mathlib's `IsBrownianReal`: the laws of Brownian
motion and almost surely continuous paths) which is Brownian with respect to the filtration `ℱ` (§6.1, "We require
`W = (W_ι)_ι` to be Brownian with respect to this filtration. In particular, its increments after `s` are independent of `ℱ_s`"):
each `W_ι(t)` is `ℱ_t`-measurable and the increments after `t` are jointly independent of `ℱ_t`. `P` is a probability measure. -/
def IsBrownianFamily {Ω ι : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : ι → ℝ≥0 → Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧ (∀ i, IsBrownianReal (W i) P) ∧ iIndepFun (fun i ω t => W i t ω) P ∧
    (∀ i t, Measurable[ℱ t] (W i t)) ∧
    ∀ t, Indep (MeasurableSpace.comap (fun ω i u => W i (t + u) ω - W i t ω) inferInstance) (ℱ t) P

/-- A Brownian interval `[s_in, s_fin]` for a Hermitian input `H'` (§6.1): the input at the deterministic starting time
`s_in` is Hermitian and known at `s_in` (`ℱ_{s_in}`-measurable), and `dH'_s = ∑_ι V_ι dW_ι` on the interval, i.e.
`H'_s = H'_{s_in} + ∑_ι V_ι (W_ι(s) - W_ι(s_in))`. (The paper also allows a stopping time and finitely many adapted corrections at
times fixed in advance; statements add them.) -/
def IsBrownianInterval {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℝ≥0 mΩ) (S : Matrix Λ Λ ℝ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (sIn sFin : ℝ≥0) : Prop :=
  Measurable[ℱ sIn] (H' sIn) ∧ (∀ ω, (H' sIn ω).IsHermitian) ∧
    ∀ s, sIn ≤ s → s ≤ sFin → ∀ ω,
      H' s ω = H' sIn ω + ∑ ι : CubeDirection Λ M, ((W ι.toLattice s ω - W ι.toLattice sIn ω : ℝ) : ℂ) • direction S ι

end QD
