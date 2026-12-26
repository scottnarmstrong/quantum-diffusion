module

public import QD.Defs.M8.Weight
public import QD.Defs.M2.Directions
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# The truncated correction `Ỹ'` of §13.3 (the construction in the proof of Lemma 13.6)

Source: (Lemma 13.6 and the construction in its proof): "Partition `Λ` into boxes of
side lengths comparable to `h̃`. Assign each diagonal block and each unordered bond of `Y'` to the box of one endpoint by a fixed
rule, keeping the two orientations together. Enlarge each box by one layer. Write `Y'_Q` for the assigned matrix on the enlarged box
`Q` and `ι_Q` for its coordinate embedding. For a corner `x_Q` let `𝒮_{Q,k'}(x) = (x - x_Q)^{k'}/γ_{|k'|}`,
`Ψ_Q = Id + ∑_{|k'| ≤ q_max} 𝒮_{Q,k'}^* ι_Q^* Ψ̂ ι_Q 𝒮_{Q,k'}`. … Replace the eigenvalues of `Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}` of modulus
greater than `ℓ_in^{-10000}` by zero, conjugate back by `Ψ_Q^{-1/2}` and sum the embedded matrices to obtain `Ỹ'`."

**Construction and choices.** `Ỹ'` is defined by this construction (`QD.M8.truncatedCorrection`). Its free choices (the partition
into boxes, the assignment rule, the corners) are arguments, and `QD.M8.IsInsertionBoxes` says that a choice is one the paper
allows. The constants of "comparable to `h̃`" are arguments `c₁ ≤ C₁` of that predicate. Lemma 13.6 ("There is a choice of
`Ỹ'` …") is then a statement: there is an admissible choice for which `QD.M8.truncatedCorrection` satisfies (13.15).

The box matrices live on the orbitals of the sites of `Λ` in `Q` (index type `QD.M8.BoxSites Λ Q × Fin M`). `ι_Q^* A ι_Q` is
`QD.M8.boxRestrict` and `ι_Q B ι_Q^*` is `QD.M8.boxEmbed`. The functions of Hermitian matrices are Mathlib's `cfc`; a matrix
has a finite spectrum, so every real function is continuous on it and the cut-off is the paper's. Statements assert that `Ψ̂` is
Hermitian (it is, for Hermitian `Ψ`) and that `Y'` is Hermitian of range one (it is the integral of the drift `Ḣ` of (13.8)).
Then `Ψ_Q ⪰ 1` and `Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}` are Hermitian, so the `cfc` values are the paper's.
-/

@[expose] public section

open scoped Matrix

namespace QD.M8

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Roots of a matrix, boxes and embeddings -/

/-- The part of an orbital matrix `Y` at a root (proof of Lemma 13.6 "each diagonal block and each unordered bond … keeping
the two
orientations together"): `Pₓ Y Pₓ` at a site `x`, and `Pₓ Y P_y + P_y Y Pₓ` at a bond `{x, y}`. For `Y` of range one
(site and nearest-neighbour blocks only) the parts sum to `Y`. -/
def rootPart (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Root Λ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ
  | .inl x => siteProj M x * Y * siteProj M x
  | .inr b => siteProj M b.1.1 * Y * siteProj M b.upper + siteProj M b.upper * Y * siteProj M b.1.1

/-- The enlargement of a set `B` of sites by one layer within `Λ`: the sites of `Λ` at `ℓ^∞` distance at most one from `B`
(proof of Lemma 13.6 "Enlarge each box by one layer"). For a box `B` it is the box `B` with one more site at each end of each
side,
cut to `Λ`. -/
def layerEnlarge (Λ B : Finset (Fin 3 → ℤ)) : Finset (Fin 3 → ℤ) :=
  Λ.filter fun x => ∃ y ∈ B, supDist x y ≤ 1

/-- The sites of `Λ` in `Q`, the index of the site space of a box `Q` (proof of Lemma 13.6). -/
abbrev BoxSites (Λ Q : Finset (Fin 3 → ℤ)) : Type :=
  {x : Λ // x.1 ∈ Q}

/-- `ι_Q^* A ι_Q`: the compression of an orbital matrix on `Λ` to the orbitals of the sites in `Q` (proof of Lemma
13.6). -/
def boxRestrict (Q : Finset (Fin 3 → ℤ)) (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix (BoxSites Λ Q × Fin M) (BoxSites Λ Q × Fin M) ℂ :=
  A.submatrix (fun p => (p.1.1, p.2)) (fun p => (p.1.1, p.2))

/-- `ι_Q B ι_Q^*`: the embedding of a matrix on the orbitals of the sites in `Q` into the orbital space of `Λ`, zero off `Q`
(proof of Lemma 13.6). -/
def boxEmbed (Q : Finset (Fin 3 → ℤ)) (B : Matrix (BoxSites Λ Q × Fin M) (BoxSites Λ Q × Fin M) ℂ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  fun p q => if hp : p.1.1 ∈ Q then if hq : q.1.1 ∈ Q then B (⟨p.1, hp⟩, p.2) (⟨q.1, hq⟩, q.2) else 0 else 0

/-! ### The weight of a box and the truncation (proof of Lemma 13.6) -/

/-- The multiplier `𝒮_{Q,k'}(x) = (x - x_Q)^{k'}/γ_{|k'|}` on the box `Q` with corner `x_Q`, a diagonal matrix on its orbitals
(proof of Lemma 13.6). -/
noncomputable def boxMultiplier (Q : Finset (Fin 3 → ℤ)) (xQ : Fin 3 → ℤ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ) :
    Matrix (BoxSites Λ Q × Fin M) (BoxSites Λ Q × Fin M) ℂ :=
  Matrix.diagonal fun p => (((displacementMonomial k (p.1.1.1 - xQ) : ℝ) / γ (multiIndexAbs k) : ℝ) : ℂ)

/-- `Ψ_Q = Id + ∑_{|k'| ≤ q_max} 𝒮_{Q,k'}^* ι_Q^* Ψ̂ ι_Q 𝒮_{Q,k'}` (proof of Lemma 13.6), from the Fejér
average `Ψ̂`
(`QD.M8.fejerAverage`), the denominators `γ` of (7.16) and the top order `q_max`. -/
noncomputable def boxWeight (Q : Finset (Fin 3 → ℤ)) (xQ : Fin 3 → ℤ) (γ : ℕ → ℝ) (qmax : ℕ)
    (Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (BoxSites Λ Q × Fin M) (BoxSites Λ Q × Fin M) ℂ :=
  1 + ∑ k ∈ ordersUpTo qmax, (boxMultiplier Q xQ γ k)ᴴ * boxRestrict Q Ψhat * boxMultiplier Q xQ γ k

/-- The spectral truncation of a Hermitian matrix: its eigenvalues of modulus greater than `θ` are replaced by zero
(proof of Lemma 13.6), `cfc (t ↦ t·𝟙_{|t| ≤ θ})`. -/
noncomputable def spectralTruncate {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ℝ) (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => if |t| ≤ θ then t else 0) A

/-- The truncated part of one box, `Ψ_Q^{-1/2} T_θ(Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}) Ψ_Q^{-1/2}` (proof of Lemma 13.6), with the square
roots
of the positive `Ψ_Q` by the functional calculus. -/
noncomputable def truncatedBoxPart {ι : Type*} [Fintype ι] [DecidableEq ι] (θ : ℝ) (ΨQ YQ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  cfc (fun t : ℝ => (Real.sqrt t)⁻¹) ΨQ *
      spectralTruncate θ (cfc Real.sqrt ΨQ * YQ * cfc Real.sqrt ΨQ) *
    cfc (fun t : ℝ => (Real.sqrt t)⁻¹) ΨQ

/-- The truncated correction `Ỹ'` (proof of Lemma 13.6) for the drift integral `Y'`, at one insertion with Fejér average `Ψ̂`,
denominators `γ` and top order `q_max`, for the choice of boxes `B i` (`i < N`), assignment `assign` of the roots to boxes and
corners `x_Q i` of the enlarged boxes `Q i = QD.M8.layerEnlarge Λ (B i)`:
`Ỹ' = ∑_Q ι_Q Ψ_Q^{-1/2} T(Ψ_Q^{1/2} Y'_Q Ψ_Q^{1/2}) Ψ_Q^{-1/2} ι_Q^*`, where `Y'_Q` is the sum of the root parts of `Y'`
assigned to `Q`, `T` cuts the eigenvalues of modulus greater than `ℓ_in^{-10000}`. Admissible choices: `QD.M8.IsInsertionBoxes`. -/
noncomputable def truncatedCorrection (ℓin : ℝ) (qmax : ℕ) (γ : ℕ → ℝ) (Ψhat : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {N : ℕ}
    (B : Fin N → Finset (Fin 3 → ℤ)) (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ)
    (Y' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  ∑ i, boxEmbed (layerEnlarge Λ (B i))
    (truncatedBoxPart (ℓin ^ (-10000 : ℝ)) (boxWeight (layerEnlarge Λ (B i)) (xQ i) γ qmax Ψhat)
      (boxRestrict (layerEnlarge Λ (B i)) (∑ r ∈ Finset.univ.filter (fun r => assign r = i), rootPart Y' r)))

/-- The choices of the construction allowed by the paper (proof of Lemma 13.6), with the constants `c₁ ≤ C₁` of "comparable":
the boxes `B i` lie in `Λ` and partition it; each is a box of sides between `c₁ h̃` and `C₁ h̃` sites; each root goes to the box
of one of its endpoints (a site to its own box, a bond to the box of either end); `x_Q i` is a corner of the enlarged box
`Q i = QD.M8.layerEnlarge Λ (B i)` (a box, since `Λ` is one). -/
def IsInsertionBoxes (Λ : Finset (Fin 3 → ℤ)) (c₁ C₁ hTilde : ℝ) {N : ℕ} (B : Fin N → Finset (Fin 3 → ℤ))
    (assign : Root Λ → Fin N) (xQ : Fin N → Fin 3 → ℤ) : Prop :=
  (∀ i, B i ⊆ Λ) ∧ (∀ x ∈ Λ, ∃! i, x ∈ B i) ∧
    (∀ i, ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ B i = box lo hi ∧
      ∀ k, c₁ * hTilde ≤ (boxSide lo hi k : ℝ) ∧ (boxSide lo hi k : ℝ) ≤ C₁ * hTilde) ∧
    (∀ r : Root Λ, (Root.site r).1 ∈ B (assign r) ∨ ∃ b : BondIndex Λ, r = .inr b ∧ b.upper.1 ∈ B (assign r)) ∧
    ∀ i, ∃ lo hi : Fin 3 → ℤ, layerEnlarge Λ (B i) = box lo hi ∧ ∀ k, xQ i k = lo k ∨ xQ i k = hi k

end QD.M8
