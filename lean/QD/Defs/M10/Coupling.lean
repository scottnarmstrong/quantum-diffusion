module

public import QD.Defs.M2.Directions
public import QD.Defs.Model.Hamiltonian

/-!
# The lattice matrix built from the cube paths, the cut bound, centred cubes, extension by zero (§15)

Sources: ("We realize `H` at time one by taking independent standard real Brownian motions for
the independent real coordinates in (H), multiplied by the corresponding standard deviations. On every cube `Λ` we use these same
paths for `H^Λ_s`. We retain the internal bonds and multiply the site path at `x ∈ Λ` by `√(1 + S_xx⁻¹ ∑_{y∉Λ} S_xy) ≤ √2` …
Let `∂Λ` be the set of these sites and `P_{∂Λ}` the projection onto their orbitals."), Proposition 15.1 (`b_n`) (extension by
zero), proof of Lemma 15.5, §16.1, §16.3 (cubes centred at a point).

* `QD.latticeBM c W s ω`: the lattice matrix `H_s = ∑_ι V^{ℤ³}_ι W_ι(s)` of the one family of paths `W` (`QD.LatticeDirection`),
  with the lattice walk `S = QD.walk c`: the paper's `H` is `latticeBM c W 1`. The cube matrices are
  `QD.hermitianBM (walkMatrix c Λ) W s`; they use the same paths, with the site variances `S^Λ_{xx}/M` of the cube, which is the
  factor `√(1 + S_xx⁻¹ ∑_{y∉Λ} S_xy)` of the paper (`S^Λ_{xx} = S_xx + ∑_{y∉Λ} S_xy`).
* `∂Λ` is C2's `QD.innerBoundary latticeGraph Λ` (`QD/Defs/M5/Graphs.lean`); `P_{∂Λ}` is
  `QD.orbProjSet M (innerBoundary latticeGraph Λ)`.
* `QD.cutBound`: `b_n = C_D(1 + √((log n)/M))`.
* `QD.extendCubeVec`, `QD.restrictToCube`: extension by zero `ι` and restriction.
* `QD.cubeCenteredAt`, `QD.IsCubeCenteredNear`: the cube of side `n` centred at a point with the lower corner rounded down, and a
  cube centred within one site of a site.
-/

@[expose] public section

open scoped NNReal ComplexConjugate

namespace QD

variable {M : ℕ}

/-- The lattice matrix `H_s = ∑_ι V^{ℤ³}_ι W_ι(s)` of the family `W` of real paths indexed by the lattice directions
(§15, "We realize `H` at time one by taking independent standard real Brownian motions for the independent real coordinates
in (H), multiplied by the corresponding standard deviations"), with the variances of for the lattice walk
`S = QD.walk c`. For `a = (x, o)`, `b = (y, o')`:
* `x = y`, `o = o'`: `√(S_xx/M) W_{(x,o)}(s)` (real diagonal);
* `x = y`, `o < o'`: `√(S_xx/(2M)) (W_re + i W_im)` with the real and imaginary site directions of `(x, o, o')`; for `o > o'` the
  conjugate of the entry `(b, a)` (the last branch, `o = o'` excluded, is unreachable by trichotomy);
* `y = x + e_j`: `√(S_xy/(2M)) (W_re + i W_im)` with the directions of the bond `{x, x + e_j}` oriented from `x` and the orbitals
  `(o, o')`; `x = y + e_j`: the conjugate of the entry `(b, a)`;
* `0` otherwise (no bond).
These are the conventions of cube directions `QD.direction`, so a cube matrix uses the paths of its own entries. The paper's
`H` is `latticeBM c W 1 ω`. -/
noncomputable def latticeBM {Ω : Type*} (c : Cond) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : Mat M :=
  fun a b =>
    if a.1 = b.1 then
      if a.2 = b.2 then ((√(walk c a.1 a.1 / M) * W (.inl (a.1, a.2)) s ω : ℝ) : ℂ)
      else if h : a.2 < b.2 then
        ((√(walk c a.1 a.1 / (2 * M)) : ℝ) : ℂ) *
          ((W (.inr (.inl (⟨(a.1, a.2, b.2), h⟩, false))) s ω : ℂ) +
            Complex.I * (W (.inr (.inl (⟨(a.1, a.2, b.2), h⟩, true))) s ω : ℂ))
      else if h' : b.2 < a.2 then
        conj (((√(walk c a.1 a.1 / (2 * M)) : ℝ) : ℂ) *
          ((W (.inr (.inl (⟨(a.1, b.2, a.2), h'⟩, false))) s ω : ℂ) +
            Complex.I * (W (.inr (.inl (⟨(a.1, b.2, a.2), h'⟩, true))) s ω : ℂ)))
      else 0
    else
      ∑ j : Fin 3,
        ((if b.1 = a.1 + coordVec j then
            ((√(walk c a.1 b.1 / (2 * M)) : ℝ) : ℂ) *
              ((W (.inr (.inr ((a.1, j), a.2, b.2, false))) s ω : ℂ) +
                Complex.I * (W (.inr (.inr ((a.1, j), a.2, b.2, true))) s ω : ℂ))
          else 0) +
        (if a.1 = b.1 + coordVec j then
            conj (((√(walk c b.1 a.1 / (2 * M)) : ℝ) : ℂ) *
              ((W (.inr (.inr ((b.1, j), b.2, a.2, false))) s ω : ℂ) +
                Complex.I * (W (.inr (.inr ((b.1, j), b.2, a.2, true))) s ω : ℂ)))
          else 0))

/-- The block bound `b_n = C_D (1 + √((log n)/M))` of Proposition 15.1, for the constant `C_D`. -/
noncomputable def cutBound (CD : ℝ) (n M : ℕ) : ℝ :=
  CD * (1 + √(Real.log n / M))

/-- Extension by zero `ι` of a vector on the orbitals of a finite set of sites `Λ` to `𝓗 = ℓ²(ℤ³; ℂ^M)` (Proposition 15.1,
"extending the
cube output by zero"; proof of Proposition 15.1): `∑_{(x,o)} v(x,o) e_{x,o}`. -/
noncomputable def extendCubeVec {Λ : Finset Site} (v : Λ × Fin M → ℂ) : Hil M :=
  ∑ p : Λ × Fin M, v p • basisVec p.1.1 p.2

/-- The restriction of a vector of `𝓗` to the orbitals of the sites of `Λ`. -/
def restrictToCube (Λ : Finset Site) (ψ : Hil M) : Λ × Fin M → ℂ :=
  fun p => ψ (p.1.1, p.2)

/-- The cube of side `n` centred at the point `c ∈ ℝ³`, with the lower corner rounded down in each coordinate (§16.1, "the cube
of side length `⌈J^{100}⌉` centered at `x`, rounding the lower corner down in each coordinate"; §16.3, "centered at the
midpoint of the two box centers, with the same rounding rule"): its first site in the coordinate `i` is `⌊cᵢ - (n-1)/2⌋`, so it is
`QD.cube a n` with `aᵢ = ⌊cᵢ - (n-1)/2⌋ - 1`. For a site `c = x` the first site is `xᵢ - ⌈(n-1)/2⌉` and `x` lies in the cube when
`n ≥ 1`. -/
noncomputable def cubeCenteredAt (c : Fin 3 → ℝ) (n : ℕ) : Finset Site :=
  cube (fun i => ⌊c i - ((n : ℝ) - 1) / 2⌋ - 1) n

/-- `Λ` is a cube of side `n` centred within one site of `x` (proof of Lemma 15.5, "We center the cube within one site of `x`";
§16.1,
§17 for `x = 0`): `Λ = a + {1,…,n}³` and its centre `a + (n+1)/2` is within `ℓ^∞` distance one of `x`. -/
def IsCubeCenteredNear (x : Site) (n : ℕ) (Λ : Finset Site) : Prop :=
  ∃ a : Site, Λ = cube a n ∧ ∀ i, |((a i : ℝ) + ((n : ℝ) + 1) / 2) - x i| ≤ 1

end QD
