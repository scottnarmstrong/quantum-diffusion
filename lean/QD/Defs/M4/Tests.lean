module

public import QD.Defs.M3.Columns
public import QD.Defs.M3.Families
public import QD.Defs.M1.Shifted
public import QD.Defs.M2.Displacement
public import QD.Defs.Setting.Lengths
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Definition 8.3, Definition 8.4 and Definition 8.5: the orbital tests (§8)

Sources: §8.1 (the families of Definition 7.4 in the two systems) (Definition 8.3, and the orientations) (Definition 8.4)
(Definition 8.5, and the normalized tests).

**Data at a time `s`.** `G` is the current shifted resolvent `G_s(z)` (an orbital matrix on `Λ`), `G₀ = G_{s₀}` the initial one with
trace field `g₀ = g_{s₀}`, `S` the walk, `η = Im z`; `h = (1 - s + η)^{-1/2}` (`QD.heightLength (1 - s) η`). The tests are
written for one orientation (`QD.M4.OrbitalTestsAt` applies them to `G` and to `G^*`); in the reverse orientation `G^*` replaces
`G` while `S Im g₀` and `U(ψ)` do not change (§8.1).

**Right sides multiplied by `θ`.** Proposition 8.11 uses the tests "with right sides multiplied by `1/8`" and "by `3/4`"; the
predicates
take the factor `θ` (`θ = 1` is Definition 8.5).

The weights `S Im g₀` are positive under the basic bounds (Definition 8.6); `QD.M4.weightedDisplaced` takes `Real.sqrt` of them,
which is
the paper's square root exactly where they are nonnegative: statements assert the basic bounds.
-/

@[expose] public section

open scoped Matrix NNReal

namespace QD.M4

open QD.M3

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Displaced matrices, weights and `U(ψ)` (Definition 8.3) -/

/-- The weight `S Im g_{s₀}`, a site function (Definition 8.3). -/
def weightField (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) : Λ → ℝ :=
  S *ᵥ fun x => (g₀ x).im

/-- The weighted displaced resolvent `Φ_k = (S Im g_{s₀})^{1/2} G^{(k)} (S Im g_{s₀})^{1/2}`, the weight acting by multiplication
(Definition 8.3, (8.1)), with `G^{(k)} = γ_{|k|}⁻¹ G^{[k]}` (`QD.orbDisplaceNorm`). -/
noncomputable def weightedDisplaced (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (γ : ℕ → ℝ) (k : Fin 3 → ℕ)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  orbDiag (fun x => ((√(weightField S g₀ x) : ℝ) : ℂ)) * orbDisplaceNorm γ k G *
    orbDiag (fun x => ((√(weightField S g₀ x) : ℝ) : ℂ))

/-- `U(ψ) = ⟨ψ, Im (G_{s₀})_{x₀x₀} ψ⟩` (Definition 8.3, (8.1)); real since `Im (G_{s₀})_{x₀x₀}` is Hermitian, so the real part
is taken. -/
noncomputable def testU (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) : ℝ :=
  (star ψ ⬝ᵥ (matImPart (block G₀ x₀ x₀) *ᵥ ψ)).re

/-! ### Thresholds and boxes (Definition 8.4) -/

/-- The fourth-power threshold for the continuation, `𝗐 = h_d U(ψ)²`, with `h_d` of the base family (Definition 8.4).
-/
def wCont (hd U : ℝ) : ℝ :=
  hd * U ^ 2

/-- The block threshold for the continuation, `𝖻 = J^{10⁻⁴} h^{-1/2}` (Definition 8.4). -/
noncomputable def bCont (J h : ℝ) : ℝ :=
  J ^ (1 / 10 ^ 4 : ℝ) * h ^ (-(1 / 2 : ℝ))

/-- The displacement factor for the continuation, `𝖿 = h^{10⁻⁴}` (Definition 8.4). -/
noncomputable def fCont (h : ℝ) : ℝ :=
  h ^ (1 / 10 ^ 4 : ℝ)

/-- The fourth-power parameter for the continuation, `υ = R² h_d^{1/2} h⁻¹` (Definition 8.4). -/
noncomputable def upsilonCont (R hd h : ℝ) : ℝ :=
  R ^ 2 * hd ^ (1 / 2 : ℝ) * h⁻¹

/-- The fourth-power threshold with jumps, `𝗐 = L^{-0.08} h²` (Definition 8.4). -/
noncomputable def wJump (L h : ℝ) : ℝ :=
  L ^ (-(8 / 100 : ℝ)) * h ^ 2

/-- The block threshold with jumps, `𝖻 = L^{-0.01}` (Definition 8.4). -/
noncomputable def bJump (L : ℝ) : ℝ :=
  L ^ (-(1 / 100 : ℝ))

/-- The displacement factor with jumps, `𝖿 = L^{10⁻⁴}` (Definition 8.4). -/
noncomputable def fJump (L : ℝ) : ℝ :=
  L ^ (1 / 10 ^ 4 : ℝ)

/-- The fourth-power parameter with jumps, `υ = L^{-0.04}` (Definition 8.4). -/
noncomputable def upsilonJump (L : ℝ) : ℝ :=
  L ^ (-(4 / 100 : ℝ))

/-- The index `m` of the doubling interval containing a time with length `h` (Definition 8.4): `[s_in, s_fin]` is cut into
consecutive half-open intervals on each of which `h` increases from `h₀` to `2h₀`, starting from `h₀ = h(s_in) = hIn`, the last one
closed and possibly shorter. With `hFin = h(s_fin) > hIn`, the intervals are those with `h ∈ [2^m hIn, 2^{m+1} hIn)` for
`m < m_last = ⌈log₂(hFin/hIn)⌉ - 1`, and the last one `h ∈ [2^{m_last} hIn, hFin]`; so the index is
`min(⌊log₂(h/hIn)⌋, ⌈log₂(hFin/hIn)⌉ - 1)`. Meaningful for `0 < hIn < hFin` and `hIn ≤ h ≤ hFin` (`h` increases with the time). -/
noncomputable def doublingIndex (hIn hFin h : ℝ) : ℕ :=
  min ⌊Real.logb 2 (h / hIn)⌋₊ (⌈Real.logb 2 (hFin / hIn)⌉₊ - 1)

/-- The length `h₀ = 2^m h(s_in)` that starts the doubling interval containing the current time (Definition 8.4,
Definition 8.5). -/
noncomputable def doublingStart (hIn hFin h : ℝ) : ℝ :=
  hIn * 2 ^ doublingIndex hIn hFin h

/-- `Λ'` belongs to `𝒦(h₀)` for the continuation (Definition 8.4): a box `Λ' ⊆ Λ` of side length `min(n, ⌈h₀⁴⌉)` in every
coordinate.
(With jumps `𝒦(h₀) = {Λ}`.) -/
def IsContinuationBox (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (h₀ : ℝ) (Λ' : Finset (Fin 3 → ℤ)) : Prop :=
  Λ' ⊆ Λ ∧ ∃ lo hi : Fin 3 → ℤ, lo ≤ hi ∧ Λ' = box lo hi ∧ ∀ i, boxSide lo hi i = ((min n ⌈h₀ ^ 4⌉₊ : ℕ) : ℤ)

/-! ### The four tests (Definition 8.5) -/

/-- The fourth-power test at `(x₀, ψ)` with threshold `𝗐`, right side multiplied by `θ`: `∑ₓ pₓ² ≤ θ𝗐` (Definition 8.5).
-/
def FourthPowerTest (θ w : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) : Prop :=
  ∑ x, columnWeight G x₀ ψ x ^ 2 ≤ θ * w

/-- The column test at `(x₀, ψ)` for the displaced resolvent `Gk = G^{(k)}`, right side multiplied by `θ`:
`∑ₓ (S Im g_{s₀})ₓ p^{(k)}ₓ ≤ θ h² U(ψ)` (Definition 8.5). -/
def ColumnTest (θ h : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ Gk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ)
    (ψ : Fin M → ℂ) : Prop :=
  ∑ x, weightField S g₀ x * columnWeight Gk x₀ ψ x ≤ θ * (h ^ 2 * testU G₀ x₀ ψ)

/-- The block test for `Gk = G^{(k)}`, right side multiplied by `θ`: `max_{x,y} ‖G^{(k)}_{xy}‖ ≤ θ𝖻` (Definition 8.5).
-/
def BlockTest (θ b : ℝ) (Gk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y, matOpNorm (block Gk x y) ≤ θ * b

/-- The Schatten test for `Φk = Φ_k` on the box `Λ'`, right side multiplied by `θ`:
`max(‖P_{Λ'} Φ_k‖_{2q_pol}, ‖Φ_k P_{Λ'}‖_{2q_pol}) ≤ θ 𝖿 h²` (Definition 8.5), with the unnormalized Schatten norm
`‖Z‖_{2q_pol} = (Tr (Z^*Z)^{q_pol})^{1/(2q_pol)}` (`QD.schattenNorm`) and `P_{Λ'} = ∑_{x ∈ Λ'} Pₓ`
(`QD.orbProjSet`). -/
def SchattenTest (θ f h : ℝ) (qpol : ℕ) (Φk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Λ' : Finset (Fin 3 → ℤ)) : Prop :=
  max (schattenNorm (2 * qpol) (orbProjSet M Λ' * Φk)) (schattenNorm (2 * qpol) (Φk * orbProjSet M Λ')) ≤ θ * (f * h ^ 2)

/-- The orbital tests at one time with right sides multiplied by `θ` (Definition 8.5 ), for given thresholds:
in both orientations (`G` and `G^*`), at every site `x₀` and unit vector `ψ` the fourth-power test with threshold `w(U(ψ))`, and for
every tested pair `(γ, k) ∈ 𝒯` (a multi-index `k` tested by a family with denominators `γ`) the column test at `(x₀, ψ)`, the
block test, and the Schatten test on every box `Λ' ∈ 𝒦`. -/
def OrbitalTestsAt (θ : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (h b f : ℝ)
    (w : ℝ → ℝ) (qpol : ℕ) (𝒯 : Set ((ℕ → ℝ) × (Fin 3 → ℕ))) (𝒦 : Set (Finset (Fin 3 → ℤ))) : Prop :=
  ∀ G' ∈ ({G, Gᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    (∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, IsUnitVec ψ →
      FourthPowerTest θ (w (testU G₀ x₀ ψ)) G' x₀ ψ ∧
        ∀ p ∈ 𝒯, ColumnTest θ h S g₀ G₀ (orbDisplaceNorm p.1 p.2 G') x₀ ψ) ∧
    ∀ p ∈ 𝒯, BlockTest θ b (orbDisplaceNorm p.1 p.2 G') ∧
      ∀ Λ' ∈ 𝒦, SchattenTest θ f h qpol (weightedDisplaced S g₀ p.1 p.2 G') Λ'

/-- The tested pairs of the tests for the continuation at a time with lengths `h = h(s)`, `hJ = h(s_J)` (Definition 7.4,
Definition 8.2, §8.1): the base family of order `q_*` with constant `C_d` tests `|k| = q_*` with `γ_j = h_d^j`,
`h_d = h max(C_d, J^{10⁻⁸}(h(s_J)/h)^{1/4})`; each further family `(q, C_fam)` tests `|k| = q` with `C_fam`, `J^8` in place of `C_d`,
`J^{10⁻⁸}`. -/
def continuationTested (J h hJ : ℝ) (qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) : Set ((ℕ → ℝ) × (Fin 3 → ℕ)) :=
  {p | (p.1 = familyDenominators (familyLength Cd baseLengthExp J h hJ) ∧ multiIndexAbs p.2 = qstar) ∨
    ∃ F ∈ further, p.1 = familyDenominators (familyLength F.2 furtherLengthExp J h hJ) ∧ multiIndexAbs p.2 = F.1}

/-- The orbital tests for the continuation at time `s` (Definition 8.2 (i), Definition 8.4, Definition 8.5), right sides
multiplied by `θ`: with `h = h(s)`, `hJ = h(s_J)`, `hIn = h(s_in)`, `hFin = h(s_fin)` (`h(t) = (1 - t + η)^{-1/2}`), `q_pol = 10⁹`,
the thresholds `𝗐 = h_d U(ψ)²` (base family), `𝖻 = J^{10⁻⁴} h^{-1/2}`, `𝖿 = h^{10⁻⁴}`, the tested pairs of
`QD.M4.continuationTested`, and the boxes `𝒦(h₀)` of side `min(n, ⌈h₀⁴⌉)`, `h₀` starting the doubling interval containing `s`. -/
def ContinuationTests (θ : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (n : ℕ)
    (J η s sIn sFin : ℝ) (qstar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) : Prop :=
  OrbitalTestsAt θ S g₀ G₀ G (heightLength (1 - s) η) (bCont J (heightLength (1 - s) η)) (fCont (heightLength (1 - s) η))
    (fun U => wCont (familyLength Cd baseLengthExp J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η)) U) (10 ^ 9)
    (continuationTested J (heightLength (1 - s) η) (heightLength (1 - timeOf J) η) qstar Cd further)
    {Λ' | IsContinuationBox Λ n
      (doublingStart (heightLength (1 - sIn) η) (heightLength (1 - sFin) η) (heightLength (1 - s) η)) Λ'}

/-- The tested pairs of the tests with jumps (Definition 7.4, Definition 8.2): `q_* ≤ |k| ≤ q_max` with the denominators
(7.16) (`QD.M3.jumpDenominators`, `h̃ = τ^{-1/2}`). -/
def jumpTested (L ht : ℝ) (qstar qmax : ℕ) : Set ((ℕ → ℝ) × (Fin 3 → ℕ)) :=
  {p | p.1 = jumpDenominators L ht qstar ∧ qstar ≤ multiIndexAbs p.2 ∧ multiIndexAbs p.2 ≤ qmax}

/-- The orbital tests with jumps at time `s` (Definition 8.2 (ii), Definition 8.4, Definition 8.5), right sides multiplied by
`θ`: with `h = h(s) = (1 - s + η)^{-1/2}`, `h̃ = τ^{-1/2} = (1 - s)^{-1/2}`, the thresholds `𝗐 = L^{-0.08} h²`, `𝖻 = L^{-0.01}`,
`𝖿 = L^{10⁻⁴}`, the tested pairs of `QD.M4.jumpTested` with the current largest order `q_max`, and `𝒦(h₀) = {Λ}`. -/
def JumpTests (θ : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (L η s : ℝ)
    (qpol qstar qmax : ℕ) : Prop :=
  OrbitalTestsAt θ S g₀ G₀ G (heightLength (1 - s) η) (bJump L) (fJump L) (fun _ => wJump L (heightLength (1 - s) η)) qpol
    (jumpTested L (heightLength (1 - s) 0) qstar qmax) {Λ}

/-! ### Normalized tests (Definition 8.5) -/

/-- The normalized fourth-power test `∑ₓ pₓ² / 𝗐` (Definition 8.5). -/
noncomputable def normFourth (w : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ) (ψ : Fin M → ℂ) : ℝ :=
  (∑ x, columnWeight G x₀ ψ x ^ 2) / w

/-- The normalized column test `∑ₓ (S Im g_{s₀})ₓ p^{(k)}ₓ / (h² U(ψ))` (Definition 8.5), for `Gk = G^{(k)}`.
-/
noncomputable def normColumn (h : ℝ) (S : Matrix Λ Λ ℝ) (g₀ : Λ → ℂ) (G₀ Gk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x₀ : Λ)
    (ψ : Fin M → ℂ) : ℝ :=
  (∑ x, weightField S g₀ x * columnWeight Gk x₀ ψ x) / (h ^ 2 * testU G₀ x₀ ψ)

/-- The normalized block `G^{(k)}_{xy}/𝖻`, an `M × M` matrix (Definition 8.5; the normalized block test is the largest operator
norm
of these over `x, y`, and Proposition 8.11 treats each block, §8.2, Lemma 8.20). -/
noncomputable def normBlock (b : ℝ) (Gk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : Matrix (Fin M) (Fin M) ℂ :=
  ((b⁻¹ : ℝ) : ℂ) • block Gk x y

/-- The normalized Schatten test, with the Schatten norms squared (Definition 8.5):
`max(‖P_{Λ'}Φ_k‖_{2q_pol}, ‖Φ_k P_{Λ'}‖_{2q_pol})² / (𝖿h²)²`. -/
noncomputable def normSchatten (f h : ℝ) (qpol : ℕ) (Φk : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Λ' : Finset (Fin 3 → ℤ)) : ℝ :=
  max (schattenNorm (2 * qpol) (orbProjSet M Λ' * Φk)) (schattenNorm (2 * qpol) (Φk * orbProjSet M Λ')) ^ 2 / (f * h ^ 2) ^ 2

end QD.M4
