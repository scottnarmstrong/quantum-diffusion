module

public import QD.Defs.M2.Directions
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Edge and scalar fields, gradients and potentials on a region, partitions into boxes, the reconstruction and the terms of
# (16.13) (§16)

Source: §16.3: "With the split (16.10) … `τ⟨u, 𝒞_s u⟩ = min_{u = v + Jw}{∑_{x,i} c_{x,x+e_i}
|∂_i v(x)|² + ‖w‖² + J^{-2}⟨u, 𝓡u⟩}` … Use the translates of the partition of `ℤ³` into cubes of side length `⌈J⌉` by integer vectors
modulo `⌈J⌉`. On `Λ` intersect the coordinate intervals with the cube and merge each nonempty short end interval with its neighbor.
For a fixed partition, let `v_Q` be the mean of `v` on `Q`, `u_Q°` the restriction of `u - v_Q` to `Q` and `b_{QQ'} := v_{Q'} - v_Q`.
… (16.13) `⟨u, 𝓡u⟩ = ∑_{Q,Q'} (⟨u_Q°, 𝓡_{QQ'} u_{Q'}°⟩ + 2b_{QQ'}⟨u_Q°, 𝓡_{QQ'}𝟙_{Q'}⟩ - ½ b_{QQ'}² ⟨𝟙_Q, 𝓡_{QQ'}𝟙_{Q'}⟩)` …
For a field `p` with edge part `p_e` and scalar part `w`, project `p_e` on the internal bonds of `Q` orthogonally onto gradients.
Define `u_Q°` to be the mean-zero potential of the projection plus `Jw` on `Q`. For two adjacent boxes, project on their union,
including the bonds joining them, and let `b_{QQ'}` be the difference of the means of this potential, in the order above. For distinct
boxes in lexicographic order, join them by changing the three cell indices in order and sum the adjacent differences. Reverse the
path for the reverse pair and take `b_{QQ} = 0`."

**Encoding.** A field on a set `X` of sites (or of inputs, for stationary fields) is `X → Option (Fin 3) → ℝ`: the component
`some i` is the edge component on the bond `{x, x + e_i}` (oriented from `x`, §16.1, "Orient each bond from `x` to `x + e_i`";
§16.4, "We identify the location of an edge with its initial vertex"), and `none` is the scalar component.

**Boxes** are indexed by `m ∈ ℤ³` (the three cell indices): `QD.latticeBox t L m` for the partition of `ℤ³` translated by `t`, and
`QD.cubeBox a n t L m` for the merged partition of the cube `cube a n` (empty for the indices that do not occur). `Q + k` is the box
of index `m + k` ("displaced from `Q` by `k ∈ ℤ³` intervals", Lemma 16.5).

**Potentials.** On a finite region `R`, `QD.regionGrad R` is the gradient on the internal bonds of `R` (`QD.BondIndex R`,
bonds `{x, x + e_i}` with both ends in `R`) between Euclidean spaces; `QD.regionPotential R p` is the unique element of
`(ker ∂)ᗮ` whose gradient is the orthogonal projection of `p` onto the range of `∂`. On a connected region (boxes and unions of two
adjacent boxes) `ker ∂` is the constants, so `(ker ∂)ᗮ` is the mean-zero functions: this is the paper's "mean-zero potential of the
projection".
-/

@[expose] public section

namespace QD

/-- A field of §16 on `X`: three edge components (`some i`) and a scalar component (`none`) at each point (§16.1). -/
abbrev EdgeScalarField (X : Type*) :=
  X → Option (Fin 3) → ℝ

/-- The gradient on the internal bonds of a finite region `R`, on functions: `(∂φ)_{(x,i)} = φ(x + e_i) - φ(x)` (§16.1). -/
def regionGradFun (R : Finset Site) : (R → ℝ) →ₗ[ℝ] (BondIndex R → ℝ) :=
  LinearMap.pi fun b => (LinearMap.proj (R := ℝ) (φ := fun _ : R => ℝ) b.upper) - LinearMap.proj (R := ℝ) (φ := fun _ : R => ℝ) b.1.1

/-- The gradient on the internal bonds of `R`, between the Euclidean spaces `ℓ²(R)` and `ℓ²(internal bonds of R)`. -/
noncomputable def regionGrad (R : Finset Site) : EuclideanSpace ℝ R →ₗ[ℝ] EuclideanSpace ℝ (BondIndex R) :=
  (WithLp.linearEquiv 2 ℝ (BondIndex R → ℝ)).symm.toLinearMap ∘ₗ regionGradFun R ∘ₗ
    (WithLp.linearEquiv 2 ℝ (R → ℝ)).toLinearMap

/-- The gradient restricted to the orthogonal complement of its kernel. -/
noncomputable def regionGradPerp (R : Finset Site) : (LinearMap.ker (regionGrad R))ᗮ →ₗ[ℝ] EuclideanSpace ℝ (BondIndex R) :=
  (regionGrad R).domRestrict (LinearMap.ker (regionGrad R))ᗮ

theorem regionGradPerp_injective (R : Finset Site) : Function.Injective (regionGradPerp R) := by
  rw [regionGradPerp, ← LinearMap.ker_eq_bot, LinearMap.ker_domRestrict, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_comap] at hx
  have hx' : (x : EuclideanSpace ℝ R) ∈ LinearMap.ker (regionGrad R) ⊓ (LinearMap.ker (regionGrad R))ᗮ := ⟨hx, x.2⟩
  rw [Submodule.inf_orthogonal_eq_bot] at hx'
  simpa using hx'

/-- The potential of the orthogonal projection of the edge values `p` (on the internal bonds of `R`) onto the gradients
(§16.3): the element of `(ker ∂)ᗮ` (the mean-zero functions on a connected region) whose gradient is that projection. -/
noncomputable def regionPotential (R : Finset Site) (p : BondIndex R → ℝ) : R → ℝ :=
  WithLp.ofLp (((LinearEquiv.ofInjective (regionGradPerp R) (regionGradPerp_injective R)).symm
    ((LinearMap.range (regionGradPerp R)).orthogonalProjectionOnto (WithLp.toLp 2 p)) :
      (LinearMap.ker (regionGrad R))ᗮ) : EuclideanSpace ℝ R)

/-- The edge values of a field on the internal bonds of `R`. -/
def edgeValues (R : Finset Site) (p : EdgeScalarField Site) : BondIndex R → ℝ :=
  fun b => p b.1.1.1 (some b.1.2)

/-! ### Partitions into boxes -/

/-- The box of index `m` of the partition of `ℤ³` into cubes of side `L` translated by `t` (§16.3):
`t + L m + {0, …, L - 1}³`. -/
def latticeBox (t : Site) (L : ℕ) (m : Site) : Finset Site :=
  box (fun i => t i + L * m i) (fun i => t i + L * m i + L - 1)

/-- The index of the first nonempty interval `[t + Lm, t + Lm + L - 1]` meeting the side `{a + 1, …, a + n}`. -/
def sideFirstIndex (a t : ℤ) (L : ℕ) : ℤ :=
  (a + 1 - t) / L

/-- The index of the last such interval. -/
def sideLastIndex (a t : ℤ) (n L : ℕ) : ℤ :=
  (a + n - t) / L

/-- The first index after merging: if the first interval meets the side in fewer than `L` sites and is not the only one, it is
merged with the next (§16.3, "merge each nonempty short end interval with its neighbor"). -/
def sideLo (a t : ℤ) (n L : ℕ) : ℤ :=
  if t + L * sideFirstIndex a t L < a + 1 ∧ sideFirstIndex a t L < sideLastIndex a t n L then sideFirstIndex a t L + 1
  else sideFirstIndex a t L

/-- The last index after merging. -/
def sideHi (a t : ℤ) (n L : ℕ) : ℤ :=
  if a + n < t + L * sideLastIndex a t n L + L - 1 ∧ sideLo a t n L < sideLastIndex a t n L then sideLastIndex a t n L - 1
  else sideLastIndex a t n L

/-- The interval of index `m` of the merged partition of the side `{a + 1, …, a + n}` (§16.3): `[t + Lm, t + Lm + L - 1]`,
extended to the end of the side at the first and last indices, and empty for the indices that do not occur. -/
def sideInterval (a t : ℤ) (n L : ℕ) (m : ℤ) : Finset ℤ :=
  if sideLo a t n L ≤ m ∧ m ≤ sideHi a t n L then
    Finset.Icc (if m = sideLo a t n L then a + 1 else t + L * m) (if m = sideHi a t n L then a + n else t + L * m + L - 1)
  else ∅

/-- The box of index `m` of the partition of the cube `cube a n` obtained from the partition of `ℤ³` into cubes of side `L`
translated by `t` (§16.3): the product of the merged intervals of the three sides. -/
def cubeBox (a : Site) (n : ℕ) (t : Site) (L : ℕ) (m : Site) : Finset Site :=
  Fintype.piFinset fun i => sideInterval (a i) (t i) n L (m i)

/-- `m` precedes `m'` in the lexicographic order of `ℤ³` (§16.3). -/
def LexLT (m m' : Site) : Prop :=
  m 0 < m' 0 ∨ (m 0 = m' 0 ∧ (m 1 < m' 1 ∨ (m 1 = m' 1 ∧ m 2 < m' 2)))

instance instDecidableLexLT (m m' : Site) : Decidable (LexLT m m') := by
  unfold LexLT; infer_instance

/-- The values strictly after `a` up to and including `b`, in unit steps. -/
def stepValues (a b : ℤ) : List ℤ :=
  if a ≤ b then (List.range (b - a).toNat).map fun s => a + s + 1 else (List.range (a - b).toNat).map fun s => a - s - 1

/-- The path of indices from `m` to `m'` changing the three cell indices in order (§16.3): first the index `0` in unit steps,
then the index `1`, then the index `2`. Consecutive indices are adjacent. -/
def boxPath (m m' : Site) : List Site :=
  m :: ((stepValues (m 0) (m' 0)).map fun v => ![v, m 1, m 2]) ++
    ((stepValues (m 1) (m' 1)).map fun v => ![m' 0, v, m 2]) ++ ((stepValues (m 2) (m' 2)).map fun v => ![m' 0, m' 1, v])

/-! ### The reconstruction of `u_Q°` and `b_{QQ'}` -/

/-- `u_Q°` (§16.3) for the box `Q` and the field `p`: the mean-zero potential of the projection of the edge part onto the
gradients on `Q`, plus `J w` on `Q`, extended by zero outside `Q`. -/
noncomputable def reconU (J : ℝ) (Q : Finset Site) (p : EdgeScalarField Site) : Site → ℝ :=
  fun x => if h : x ∈ Q then regionPotential Q (edgeValues Q p) ⟨x, h⟩ + J * p x none else 0

/-- The difference of means `b_{QQ'}` for two adjacent boxes (§16.3): project the edge part on the internal bonds of `Q ∪ Q'`
(including the bonds joining them) onto the gradients, and take the mean of the potential on `Q'` minus its mean on `Q`. -/
noncomputable def adjacentB (Q Q' : Finset Site) (p : EdgeScalarField Site) : ℝ :=
  boxMean Q' (regionPotential (Q ∪ Q') (edgeValues (Q ∪ Q') p)) - boxMean Q (regionPotential (Q ∪ Q') (edgeValues (Q ∪ Q') p))

/-- The sum of the adjacent differences along a list of box indices. -/
noncomputable def pathB (boxes : Site → Finset Site) (p : EdgeScalarField Site) (l : List Site) : ℝ :=
  ((l.zip l.tail).map fun e => adjacentB (boxes e.1) (boxes e.2) p).sum

/-- `b_{QQ'}` for the boxes of indices `m`, `m'` of a partition (§16.3): `0` for `m = m'`; for `m` before `m'` in the
lexicographic order, the sum of the adjacent differences along `QD.boxPath m m'`; for the reverse pair, along the reversed path. -/
noncomputable def reconB (boxes : Site → Finset Site) (p : EdgeScalarField Site) (m m' : Site) : ℝ :=
  if m = m' then 0
  else if LexLT m m' then pathB boxes p (boxPath m m')
  else pathB boxes p (boxPath m' m).reverse

/-- The term of the pair `(Q, Q') = (boxes m, boxes m')` on the right side of (16.13) (§16.3), with the block `𝓡_{QQ'}`
read from `Rblk : Site → Site → ℝ` on `Q × Q'`:
`⟨u_Q°, 𝓡_{QQ'} u_{Q'}°⟩ + 2 b_{QQ'} ⟨u_Q°, 𝓡_{QQ'} 𝟙_{Q'}⟩ - ½ b_{QQ'}² ⟨𝟙_Q, 𝓡_{QQ'} 𝟙_{Q'}⟩`. -/
noncomputable def meansTerm (J : ℝ) (boxes : Site → Finset Site) (Rblk : Site → Site → ℝ) (p : EdgeScalarField Site)
    (m m' : Site) : ℝ :=
  (∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * Rblk x y * reconU J (boxes m') p y) +
    2 * reconB boxes p m m' * (∑ x ∈ boxes m, ∑ y ∈ boxes m', reconU J (boxes m) p x * Rblk x y) -
    (1 / 2) * reconB boxes p m m' ^ 2 * (∑ x ∈ boxes m, ∑ y ∈ boxes m', Rblk x y)

end QD
