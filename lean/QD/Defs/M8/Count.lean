module

public import QD.Defs.M8.Setup
public import QD.Defs.M5.Graphs
public import Mathlib.Data.Multiset.Sort

/-!
# The spectral count at prescribed sites: range, starting estimate, cells, good pairs, interpolation, quantiles (§§13.1, 13.6–13.8)

Source: §13 (eigenvalues in decreasing order) (the cube `Λ'`, (13.4), (13.5)) (cells, `Ω`, `Ω⁺`, `∂Ω`, `G_Ω`, (13.6)), Proposition
13.3 (the prescribed sites), §13.7 (`Λ'₀`, `m_cells`, `m_rows`) (`Φ`, (13.32)), Lemma 13.12 (`c_cut`), Lemma 13.13 (`u_x`, `u(Q)`,
`c_many`, (13.35)).

**Oriented boxes.** The cube `Λ'` has one distinguished corner `c` and three inward directions `εᵢ eᵢ` (`εᵢ = ±1`)
. Its subcubes and cells are described in these coordinates: `QD.M8.orientedBox c ε lo len` is the set of
`c + ∑ᵢ εᵢ (loᵢ + tᵢ) eᵢ` with `0 ≤ tᵢ < len`. Statements assert `εᵢ ∈ {1, -1}`.

Imported from §9 (C2, `QD/Defs/M5`): the eigenvalues in decreasing order `λ_j` (`QD.eigDesc`, §9.1), the resolvent
`QD.matResolvent`, the compression `QD.compress` to `QD.orbitalsOf M Ω`, the nearest-neighbour graph `QD.nnGraph`, and the boundaries
`QD.innerBoundary` (`∂Ω`), `QD.outerBoundary` (`Ω⁺ = Ω ∪ ∂⁺Ω`) (§9.2, Lemma 9.13).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M8

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Order statistics -/

/-- The `r`-th largest value (`r ≥ 1`, with multiplicity) of `f` on the finite set `T`; `0` if `r > |T|`, and the largest value if
`r = 0` (`0 - 1 = 0` in `ℕ`) (statements assert `1 ≤ r ≤ |T|`). -/
noncomputable def kthLargest {α : Type*} (T : Finset α) (f : α → ℝ) (r : ℕ) : ℝ :=
  ((T.val.map f).sort (· ≥ ·)).getD (r - 1) 0

/-! ### The cube `Λ'` and its cells (§13.1, §13.7) -/

/-- The oriented box `{c + ∑ᵢ εᵢ (loᵢ + tᵢ) eᵢ : 0 ≤ tᵢ < len}` with corner `c` and inward directions `εᵢ eᵢ`. -/
def orientedBox (c ε : Fin 3 → ℤ) (lo : Fin 3 → ℕ) (len : ℕ) : Finset (Fin 3 → ℤ) :=
  (Fintype.piFinset fun _ => Finset.range len).image fun t i => c i + ε i * ((lo i + t i : ℕ) : ℤ)

/-- The side length `k ⌊Θ^{1.05}/k⌋` of the cube `Λ'` (§13.1), with `k = ⌊Θ^{1/4}⌋`. -/
noncomputable def countCubeSide (Θ : ℝ) : ℕ :=
  cellSide Θ * ⌊Θ ^ (1.05 : ℝ) / (cellSide Θ : ℝ)⌋₊

/-- The cube `Λ'` with distinguished corner `c` and inward directions `εᵢ eᵢ` (§13.1). -/
noncomputable def countCube (c ε : Fin 3 → ℤ) (Θ : ℝ) : Finset (Fin 3 → ℤ) :=
  orientedBox c ε 0 (countCubeSide Θ)

/-- The cell of side `k` of `Λ'` with index `m ∈ ℕ³` (`mᵢ < ⌊Θ^{1.05}/k⌋`) (§13.1 "Partition `Λ'` into cells of side
length `k`"). -/
noncomputable def countCell (c ε : Fin 3 → ℤ) (Θ : ℝ) (m : Fin 3 → ℕ) : Finset (Fin 3 → ℤ) :=
  orientedBox c ε (cellSide Θ • m) (cellSide Θ)

/-- The corner subcube `Λ'₀` of `Λ'` with `⌊Θ^{0.90}/k⌋` cells along each edge (§13.7). -/
noncomputable def cornerSubcube (c ε : Fin 3 → ℤ) (Θ : ℝ) : Finset (Fin 3 → ℤ) :=
  orientedBox c ε 0 (cellSide Θ * ⌊Θ ^ (0.90 : ℝ) / (cellSide Θ : ℝ)⌋₊)

/-- `m_cells = ⌈Θ^{0.80}⌉` (§13.7). -/
noncomputable def mCells (Θ : ℝ) : ℕ :=
  ⌈Θ ^ (0.80 : ℝ)⌉₊

/-- `m_rows = ⌈Θ^{0.13}⌉` (§13.7). -/
noncomputable def mRows (Θ : ℝ) : ℕ :=
  ⌈Θ ^ (0.13 : ℝ)⌉₊

/-! ### Range and starting estimate (§13.1) -/

/-- The range (13.4) (§13.1): `M ≤ Θ^{0.001}` and `e^{-C_η Θ} ≤ η ≤ Θ^{-2}`. -/
def InCountRange (M : ℕ) (Θ Cη η : ℝ) : Prop :=
  (M : ℝ) ≤ Θ ^ (0.001 : ℝ) ∧ Real.exp (-(Cη * Θ)) ≤ η ∧ η ≤ Θ ^ (-2 : ℝ)

/-- The starting estimate (13.5) (§13.1) for `G = G₁(E + iη)` (`QD.matResolvent` of `H = H^Λ_1`) on the cube
`Λ'`: there exist `1 ≤ K' ≤ Θ`, `0 ≤ η' ≤ c_tr/100` and a matrix `Y` on the orbitals of `Λ'` (written on the orbitals of `Λ` with
`P_{Λ'} Y P_{Λ'} = Y`) with `0 ⪯ Y ⪯ K' [Im G]_{Λ'Λ'} + η' Id`, `Tr Y ≥ c_tr M |Λ'|`, `∑_{x ∈ Λ'} (Tr Y_{xx})² ≤ C_tr M² |Λ'|` and
`Tr Y² ≤ C_tr (M |Λ'|)² Θ^{-1/2}`. Traces of the positive semidefinite `Y` and its blocks are real; their real parts are used.
Statements assert `Λ' ⊆ Λ` and `H` Hermitian. -/
def StartEstimate (ctr Ctr Θ E η : ℝ) (Λ' : Finset (Fin 3 → ℤ)) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ K' η' : ℝ, 1 ≤ K' ∧ K' ≤ Θ ∧ 0 ≤ η' ∧ η' ≤ ctr / 100 ∧
    ∃ Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ,
      orbProjSet M Λ' * Y * orbProjSet M Λ' = Y ∧ Y.PosSemidef ∧
      ((K' : ℂ) • (orbProjSet M Λ' * matImPart (matResolvent H ((E : ℂ) + Complex.I * (η : ℂ))) * orbProjSet M Λ') +
        (η' : ℂ) • orbProjSet M Λ' - Y).PosSemidef ∧
      ctr * M * (Λ'.card : ℝ) ≤ (Y.trace).re ∧
      ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Λ'), ((block Y x x).trace.re) ^ 2 ≤ Ctr * (M : ℝ) ^ 2 * Λ'.card ∧
      ((Y * Y).trace).re ≤ Ctr * ((M : ℝ) * Λ'.card) ^ 2 * Θ ^ (-(1 / 2 : ℝ))

/-! ### Good pairs of cells (§13.1) -/

/-- Two cells (or sites sets) `Q, Q'` share a face: their indices differ by one in exactly one coordinate (§13.1 "an ordered
pair `Q, Q'` of cells sharing a face"), stated for the cell indices `m, m'`. -/
def CellsAdjacent (m m' : Fin 3 → ℕ) : Prop :=
  ∑ i, |((m i : ℤ) - (m' i : ℤ))| = 1

/-- The sites of `ℤ³` underlying a set of sites of `Λ`. -/
def sitesOf (A : Finset Λ) : Finset (Fin 3 → ℤ) :=
  A.map (Function.Embedding.subtype _)

/-- `Ω`: the sites of `Λ` at `ℓ^∞` distance at most `⌈k^{1.02}⌉` from `Q ∪ Q'` (§13.1). -/
noncomputable def pairRegion (Λ Q Q' : Finset (Fin 3 → ℤ)) (k : ℕ) : Finset Λ :=
  Finset.univ.filter fun x : Λ => ∃ y ∈ Q ∪ Q', supDist x.1 y ≤ ⌈(k : ℝ) ^ (1.02 : ℝ)⌉₊

/-- `Ω⁺`: the union of `Ω` with all its nearest neighbours in `Λ` (§13.1), `Ω ∪ ∂⁺Ω` for the nearest-neighbour graph of
`Λ` (C2's `QD.outerBoundary`). -/
noncomputable def regionPlus (Ω : Finset Λ) : Finset Λ :=
  Ω ∪ outerBoundary (nnGraph Λ) Ω

/-- The extension by zero to all coordinates of a matrix indexed by a set `I` of coordinates. -/
def padZero {ι : Type*} [DecidableEq ι] {I : Finset ι} (Y : Matrix I I ℂ) : Matrix ι ι ℂ :=
  fun p q => if hp : p ∈ I then if hq : q ∈ I then Y ⟨p, hp⟩ ⟨q, hq⟩ else 0 else 0

/-- The actual restriction `G_Ω = ((H^Λ_1)_{ΩΩ} - E - i k^{-2})⁻¹` (§13.1), the resolvent (`QD.matResolvent`) of the
compression of `H` to the orbitals of `Ω` (`QD.compress`, `QD.orbitalsOf`), extended by zero to the orbitals of `Λ`. Invertible
for Hermitian `H` and `k ≥ 1` (statements assert these). -/
noncomputable def localResolvent (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Ω : Finset Λ) (E : ℝ) (k : ℕ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  padZero (matResolvent (compress H (orbitalsOf M Ω)) ((E : ℂ) + Complex.I * (((k : ℝ) ^ (-2 : ℝ) : ℝ) : ℂ)))

/-- The ordered pair of cells `(Q, Q')` is good ((13.6), §13.1): with `Ω`, `Ω⁺`, `∂Ω` (C2's `QD.innerBoundary`
for the nearest-neighbour graph of `Λ`) and `G_Ω` as above, for all `Q₁ ⊆ Q`, `Q'₁ ⊆ Q'` with at least `c_dens k³` sites each,
`‖(G_Ω)_{Q₁Q'₁}‖²_HS ≥ c_loc M k⁵`; and `‖(G_Ω)_{Q ∪ Q', ∂Ω}‖ ‖(H^Λ_1)_{Ω, Ω⁺ ∖ Ω}‖ ≤ k^{-40}`. Blocks `Z_{AB}` are written
`P_A Z P_B` on the orbitals of `Λ` (`QD.orbProjSet`), which has the same Hilbert–Schmidt and operator norms. Statements assert
`Q, Q' ⊆ Λ` (cells of `Λ' ⊆ Λ`). -/
def IsGoodPair (cdens cloc E : ℝ) (k : ℕ) (Λ Q Q' : Finset (Fin 3 → ℤ)) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let Ω := pairRegion Λ Q Q' k
  let GΩ := localResolvent H Ω E k
  (∀ Q₁ ⊆ Q, ∀ Q₁' ⊆ Q', cdens * (k : ℝ) ^ 3 ≤ Q₁.card → cdens * (k : ℝ) ^ 3 ≤ Q₁'.card →
      cloc * M * (k : ℝ) ^ 5 ≤ hsNorm (orbProjSet M Q₁ * GΩ * orbProjSet M Q₁') ^ 2) ∧
    matOpNorm (orbProjSet M (Q ∪ Q') * GΩ * orbProjSet M (sitesOf (innerBoundary (nnGraph Λ) Ω))) *
        matOpNorm (orbProjSet M (sitesOf Ω) * H * orbProjSet M (sitesOf (regionPlus Ω \ Ω))) ≤ (k : ℝ) ^ (-40 : ℝ)

/-! ### The prescribed sites (Proposition 13.3) -/

/-- The prescribed sites `𝒜` of Proposition 13.3: `k_* + 1` sites in the corner cube of side `w₀` (corner `c`, inward
directions `εᵢ eᵢ`), on distinct lines parallel to one axis `eᵢ`, each with its `k_* + 1` consecutive sites `a + t εᵢ eᵢ`
(`0 ≤ t ≤ k_*`) in this cube, running inward. -/
def IsPrescribedSites (c ε : Fin 3 → ℤ) (w₀ kStar : ℕ) (𝒜 : Finset (Fin 3 → ℤ)) : Prop :=
  𝒜.card = kStar + 1 ∧ ∃ i : Fin 3,
    (∀ a ∈ 𝒜, ∀ t ≤ kStar, (a + (t : ℤ) • ε i • Pi.single i 1) ∈ orientedBox c ε 0 w₀) ∧
    ∀ a ∈ 𝒜, ∀ b ∈ 𝒜, a ≠ b → ∃ j, j ≠ i ∧ a j ≠ b j

/-! ### The interpolation row (§13.7) -/

/-- The row `w = w' - w'_{𝓔₀} (Φ'_{·𝓔₀})⁻¹ Φ'` of (13.32) (§13.7), with `Φ = √η G`, the `p + 1` auxiliary
rows `A` (independent of `H^Λ_1`), `Φ' = (AΦ)` restricted to the first `p` rows, `w'` its last row, and the list `𝓔₀` of `p`
pivot coordinates. Defined (by the paper) where `Φ'_{·𝓔₀}` is invertible; statements assert `IsUnit` of it. For `p = 0` the
subtraction is empty. -/
noncomputable def interpRow {p : ℕ} (η : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ)
    (𝓔₀ : Fin p → Λ × Fin M) : Λ × Fin M → ℂ :=
  let Φ := ((Real.sqrt η : ℝ) : ℂ) • G
  let Φ' : Matrix (Fin p) (Λ × Fin M) ℂ := (A * Φ).submatrix Fin.castSucc id
  let w' : Λ × Fin M → ℂ := (A * Φ) (Fin.last p)
  w' - ((w' ∘ 𝓔₀) ᵥ* (Φ'.submatrix id 𝓔₀)⁻¹) ᵥ* Φ'

/-- The matrix `G' = G - G_{·𝓔₀} (Φ'_{·𝓔₀})⁻¹ Φ'` of (13.32) (§13.7), with the same data as
`QD.M8.interpRow`. Defined where `Φ'_{·𝓔₀}` is invertible. -/
noncomputable def interpResolvent {p : ℕ} (η : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (A : Matrix (Fin (p + 1)) (Λ × Fin M) ℂ) (𝓔₀ : Fin p → Λ × Fin M) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  let Φ := ((Real.sqrt η : ℝ) : ℂ) • G
  let Φ' : Matrix (Fin p) (Λ × Fin M) ℂ := (A * Φ).submatrix Fin.castSucc id
  G - G.submatrix id 𝓔₀ * (Φ'.submatrix id 𝓔₀)⁻¹ * Φ'

/-! ### Cutoff, row sizes, quantiles, balance (Lemma 13.12, Lemma 13.13) -/

/-- `c_cut = e^{-C_cut Θ}` (Lemma 13.12). -/
noncomputable def cCut (Ccut Θ : ℝ) : ℝ :=
  Real.exp (-(Ccut * Θ))

/-- The Euclidean norm `‖w_x‖` of the row `w_x` of the `M` components of `w` at the site `x` (§13.8). -/
noncomputable def siteRowNorm (w : Λ × Fin M → ℂ) (x : Λ) : ℝ :=
  Real.sqrt (∑ o, ‖w (x, o)‖ ^ 2)

/-- `u_x = log max(c_cut, ‖w_x‖)` (§13.8). -/
noncomputable def logRowSize (ccut : ℝ) (w : Λ × Fin M → ℂ) (x : Λ) : ℝ :=
  Real.log (max ccut (siteRowNorm w x))

/-- The pivot sites of a list `𝓔₀` of pivot coordinates: the sites containing a pivot coordinate (§13.8). -/
def pivotSites {p : ℕ} (𝓔₀ : Fin p → Λ × Fin M) : Finset Λ :=
  Finset.univ.image fun i => (𝓔₀ i).1

/-- The cell quantile `u(Q)` (§13.8): the `⌈2 c_dens k³⌉`-th largest value of `u_x` over the sites of `Q` (in `Λ`) that are
not pivot sites. Statements assert that `Q` has at least `⌈2 c_dens k³⌉` such sites. -/
noncomputable def cellQuantile {p : ℕ} (cdens ccut : ℝ) (k : ℕ) (w : Λ × Fin M → ℂ) (𝓔₀ : Fin p → Λ × Fin M)
    (Q : Finset (Fin 3 → ℤ)) : ℝ :=
  kthLargest (Finset.univ.filter fun x : Λ => x.1 ∈ Q ∧ x ∉ pivotSites 𝓔₀) (logRowSize ccut w)
    ⌈2 * cdens * (k : ℝ) ^ 3⌉₊

/-- `c_many = min(1/16, c_tr²/(32 C_tr))` (§13.8). -/
noncomputable def cMany (ctr Ctr : ℝ) : ℝ :=
  min (1 / 16) (ctr ^ 2 / (32 * Ctr))

/-- The balance condition (13.35) (Lemma 13.13) on the cube `Λ'`: at the sites of `Λ'` away from pivot sites,
`min_{1 ≤ o ≤ M} |w_{x,o}| ≥ Θ^{-20} ‖w_x‖`. -/
def IsBalanced {p : ℕ} (Θ : ℝ) (Λ' : Finset (Fin 3 → ℤ)) (w : Λ × Fin M → ℂ) (𝓔₀ : Fin p → Λ × Fin M) : Prop :=
  ∀ x : Λ, x.1 ∈ Λ' → x ∉ pivotSites 𝓔₀ → ∀ o : Fin M, Θ ^ (-20 : ℝ) * siteRowNorm w x ≤ ‖w (x, o)‖

end QD.M8
