module

public import QD.Defs.M11.Inputs
public import QD.Defs.M11.Recon

/-!
# The operators `B^Λ` (on a cube) and `B_J` (stationary) on edge and scalar fields (§16)

Sources: §16.3 ("Let `diag(c, 1)` multiply the edge components by the conductances and leave the scalar
unchanged. To this operator add the polarization of `J^{-2}` times the right side of (16.13), averaged uniformly over the
`⌈J⌉³` translates, to define `B^Λ` on the cube.") (the stationary operator: "On each translated partition of `ℤ³`, keep
the pairs `Q, Q+k` with `|k|_∞ ≤ J^{0.1}`. For each unordered pair use one cube of side length `⌈J^{100}⌉` centered at the midpoint
of the two box centers, with the same rounding rule as for `ϖ_J`. Compute `𝓡` there at `E + iJ^{-10}` by (16.1) and
(16.2), using the walk on this cube. Take the symmetric part of the comparison matrix before extracting the block. If the
inverse in (16.2) fails, take the zero block. Otherwise clip the extracted block radially in operator norm at
(16.17). … Use its transpose for the reverse pair and zero for omitted pairs. … Define `B_J` by the construction of `B^Λ` on
the infinite partitions using these blocks on the right side of (16.13). We use the expression on the right as a quadratic
form in the reconstructed data.").

**Encoding.** Both operators are given by their bilinear forms on fields `ℤ³ → Option (Fin 3) → ℝ` (`QD.EdgeScalarField Site`):
the quadratic form `q` (the form of `diag(c, 1)` plus `J^{-2}` times the average over the translates `t ∈ {0, …, ⌈J⌉-1}³` of the
sum of `QD.meansTerm` over the pairs of boxes), and the bilinear form by polarization, `(q(p + p') - q(p - p'))/4`. The sums over
the sites and over the pairs of box indices are `finsum`s: they are finite for finitely supported fields (only finitely many boxes
and paths meet the support), which is where the paper defines the operators first ("first on finitely supported fields and then on
`ℓ²`", §16.3). The matrix entries of the operators are the forms at the unit fields (`QD.unitField`); `B^Λ` reads only the
internal bonds and the sites of the cube. The complex fields of the weak equation use the same real matrix ("its
sesquilinear extension"). The complex site matrices of `QD/Defs/M11/Cube.lean` have real entries at the parameters used here; their
real parts are taken.
-/

@[expose] public section

open scoped Matrix

namespace QD

variable {M : ℕ}

/-- The unit field `δ_{x,a}`: one in the component `a` at the site `x`, zero elsewhere. -/
def unitField (x : Site) (a : Option (Fin 3)) : EdgeScalarField Site :=
  fun y b => if y = x ∧ b = a then 1 else 0

/-- The bilinear form obtained by polarization of a quadratic form, `(q(p + p') - q(p - p'))/4`. -/
noncomputable def polarize {V : Type*} [AddCommGroup V] (q : V → ℝ) (p p' : V) : ℝ :=
  (q (p + p') - q (p - p')) / 4

/-- The real parts of a complex site matrix on `Λ`, as a function on `ℤ³ × ℤ³` (zero off `Λ × Λ`). -/
noncomputable def realOnSites {Λ : Finset Site} (A : Matrix Λ Λ ℂ) : Site → Site → ℝ :=
  fun x y => if hx : x ∈ Λ then if hy : y ∈ Λ then (A ⟨x, hx⟩ ⟨y, hy⟩).re else 0 else 0

/-- A real site matrix on `Λ`, as a function on `ℤ³ × ℤ³` (zero off `Λ × Λ`). -/
def matOnSites {Λ : Finset Site} (A : Matrix Λ Λ ℝ) : Site → Site → ℝ :=
  fun x y => if hx : x ∈ Λ then if hy : y ∈ Λ then A ⟨x, hx⟩ ⟨y, hy⟩ else 0 else 0

/-- The translates `t ∈ {0, …, L - 1}³` of the partition into cubes of side `L` (§16.3). -/
def partitionTranslates (L : ℕ) : Finset Site :=
  Fintype.piFinset fun _ => Finset.Ico (0 : ℤ) L

/-- The remainder `𝓡 = 𝒞_s - ℰ_τ` of §16 on a cube (§16.2) for the walk `S`, the sliding average `𝒬`, `τ`, `v_*`, the trace field
`g` and the shifted resolvent `G` (QD.slidingComparison). -/
noncomputable def cubeRemainder {Λ : Finset Site} (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ vstar : ℝ) (g : Λ → ℂ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  formRemainder S τ (symPart (slidingComparison S 𝒬 τ vstar g G))

/-! ### `B^Λ` on the cube -/

/-- The quadratic form of `diag(c, 1)` on the cube `Λ`: `∑_{x,i} c_{x,x+e_i} p_e(x)_i²` over the internal bonds plus
`∑_{x ∈ Λ} w(x)²` (§16.3). -/
noncomputable def cubeDiagForm (c : Cond) (Λ : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  ∑ x ∈ Λ, ((∑ i : Fin 3, if x + coordVec i ∈ Λ then c x i * p x (some i) ^ 2 else 0) + p x none ^ 2)

/-- The quadratic form of `B^Λ` on the cube `Λ = cube a n` (§16.3) with the remainder `𝓡` given on `ℤ³ × ℤ³` by `R`: the form
of `diag(c, 1)` plus `J^{-2}` times the average over the `⌈J⌉³` translates of the sum over all ordered pairs of boxes of the merged
partition of the terms of (16.13). -/
noncomputable def cubeQuadB (c : Cond) (a : Site) (n : ℕ) (J : ℝ) (R : Site → Site → ℝ) (p : EdgeScalarField Site) : ℝ :=
  cubeDiagForm c (cube a n) p + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
    ∑ t ∈ partitionTranslates ⌈J⌉₊, ∑ᶠ mm' : Site × Site, meansTerm J (cubeBox a n t ⌈J⌉₊) R p mm'.1 mm'.2

/-- The bilinear form of `B^Λ` (§16.3), by polarization of `QD.cubeQuadB`. -/
noncomputable def cubeFormB (c : Cond) (a : Site) (n : ℕ) (J : ℝ) (R : Site → Site → ℝ) (p p' : EdgeScalarField Site) : ℝ :=
  polarize (cubeQuadB c a n J R) p p'

/-- `B^Λ` of §16 on the cube `Λ = cube a n` for the input `H'` at the time `s_J`, the energy `E` and the trace field `g` (the
positive branch at `E`, asserted by statements with `QD.IsPositiveBranch`): the bilinear form of `QD.cubeFormB` with the
remainder `𝓡 = 𝒞_s - ℰ_τ` computed from `G = G_{s_J}(E)`, `X⁺ = 𝒳(G, G^*)`, the sliding average of radius `ℓ_J`, `τ = J^{-2}` and
`v_*(E)` (defined where `1 + τX⁺(1 - S)` is invertible: statements assert it). -/
noncomputable def cubeB (c : Cond) (a : Site) (n : ℕ) (J E : ℝ) (H' : Matrix (cube a n × Fin M) (cube a n × Fin M) ℂ)
    (g : cube a n → ℂ) (p p' : EdgeScalarField Site) : ℝ :=
  cubeFormB c a n J
    (realOnSites (cubeRemainder (walkMatrix c (cube a n)) (slidingAverage (cube a n) (ellOf J)) (tauOf J) (vStarReal E) g
      (shiftedResolvent H' (walkMatrix c (cube a n)) (timeOf J) (E : ℂ) g))) p p'

/-! ### The stationary operator `B_J` -/

open Classical in
/-- The remainder `𝓡` on an auxiliary cube `Λ'` at the parameter `E + iJ^{-10}` (§16.3): with the cube input
`H' = H^{Λ'}_{s_J}` of the inputs `ω`, the walk `S = S^{Λ'}`, the trace field `g = sol c Λ' H'` (the upper solution, asserted through
`QD.IsUpperSolutionChoice`), `G = G_{s_J}(E + iJ^{-10})` and `X⁺ = 𝒳(G, G^*)`, the real part of `𝒞_s - ℰ_τ`, with `v_*(E)`, `τ = J^{-2}`
and the sliding average of radius `ℓ_J`; the zero matrix if `1 + τX⁺(1 - S)` is not invertible ("If the inverse in (16.2)
fails, take the zero block"). -/
noncomputable def auxRemainder (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (Λ' : Finset Site) : Matrix Λ' Λ' ℝ :=
  let S := walkMatrix ω.1 Λ'
  let H' := cubeInputOf ω.1 ω.2 Λ' (timeOf J)
  let g := sol ω.1 Λ' H'
  let G := shiftedResolvent H' S (timeOf J) (auxParam E J) g
  if IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) then
    (cubeRemainder S (slidingAverage Λ' (ellOf J)) (tauOf J) (vStarReal E) g G).map Complex.re
  else 0

/-- The block `𝓡_{Q,Q'}` of the stationary operator for the boxes `Q = latticeBox t ⌈J⌉ m`, `Q' = latticeBox t ⌈J⌉ m'`, computed on
the auxiliary cube centred at the midpoint of the two box centres, extracted from `QD.auxRemainder` and clipped radially at
`QD.blockClipBound M (m' - m)` (§16.3). -/
noncomputable def statBlockRaw (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (t m m' : Site) : Site → Site → ℝ :=
  let L := ⌈J⌉₊
  let Λ' := auxCube J fun i => (t i : ℝ) + L * (((m i : ℝ) + m' i) / 2) + ((L : ℝ) - 1) / 2
  matOnSites (radialClip (blockClipBound M (m' - m))
    (fun x y : Λ' => if x.1 ∈ latticeBox t L m ∧ y.1 ∈ latticeBox t L m' then auxRemainder sol E J ω Λ' x y else 0))

/-- The block of the stationary operator for the ordered pair of box indices `(m, m')` (§16.3): zero for omitted pairs
(`|m' - m|_∞ > J^{0.1}`); for the pair oriented with `m' - m` lexicographically nonnegative, the clipped block computed on its cube;
for the reverse pair, its transpose. -/
noncomputable def statBlock (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (t m m' : Site) : Site → Site → ℝ :=
  if J ^ (0.1 : ℝ) < (supDist m' m : ℝ) then fun _ _ => 0
  else if m = m' ∨ LexLT m m' then statBlockRaw sol E J ω t m m'
  else fun x y => statBlockRaw sol E J ω t m' m y x

/-- The quadratic form of `B_J` at the inputs `ω` (§16.3): the form of `diag(c, 1)` on `ℤ³`, `∑_{x,i} c_{x,x+e_i} p_e(x)_i² +
∑_x w(x)²`, plus `J^{-2}` times the average over the `⌈J⌉³` translates of the sums over the pairs of boxes of the terms of
(16.13) with the blocks `QD.statBlock`. -/
noncomputable def statQuadB (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (p : EdgeScalarField Site) : ℝ :=
  (∑ᶠ x : Site, ((∑ i : Fin 3, ω.1 x i * p x (some i) ^ 2) + p x none ^ 2)) + J ^ (-2 : ℝ) * ((⌈J⌉₊ : ℝ) ^ 3)⁻¹ *
    ∑ t ∈ partitionTranslates ⌈J⌉₊,
      ∑ᶠ mm' : Site × Site, meansTerm J (latticeBox t ⌈J⌉₊) (statBlock sol E J ω t mm'.1 mm'.2) p mm'.1 mm'.2

/-- The bilinear form of `B_J` at the inputs `ω` (§16.3), by polarization of `QD.statQuadB`. -/
noncomputable def statFormB (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (p p' : EdgeScalarField Site) : ℝ :=
  polarize (statQuadB sol E J ω) p p'

/-- The matrix entry `B_J(ω)_{(x,a),(y,b)}`: the form at the unit fields `δ_{x,a}`, `δ_{y,b}`. -/
noncomputable def statKernel (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (x : Site) (a : Option (Fin 3)) (y : Site)
    (b : Option (Fin 3)) : ℝ :=
  statFormB sol E J ω (unitField x a) (unitField y b)

/-- `B_J` applied to a lattice field `p` at the inputs `ω` by its rows, `(B_J p)(x)_a = ∑_y ∑_b B_J(ω)_{(x,a),(y,b)} p(y)_b`; the rows
have finite range (at most `J^{101}`, §16.3, a claim), so the sum is finite. -/
noncomputable def statApplyLattice (sol : UpperSolMap M) (E J : ℝ) (ω : Input M) (p : EdgeScalarField Site) :
    EdgeScalarField Site :=
  fun x a => ∑ᶠ y : Site, ∑ b : Option (Fin 3), statKernel sol E J ω x a y b * p y b

end QD
