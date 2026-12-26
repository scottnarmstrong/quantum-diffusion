module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M2.Directions
public import QD.Defs.M9.Parameters
public import QD.Defs.M9.Replacement

/-!
# The event at the new length and the induction hypothesis (§§14.11–14.12)

Source: Lemma 14.20 (the conclusions of Lemma 14.20), Lemma 14.21 (those of Lemma 14.21),
§14.15 (`M9EventClaim`: "For the parameters of `Z` take the following event at `s_J` and intersect it with its image under
conjugation … These requirements involve no auxiliary cubes or choice of correction"), §14.3 and the proof of Theorem 3.3 with the
reader R4
("induction") for the induction hypothesis `IH(j)`.

**The event is a predicate of the matrix alone**: `QD.M9Event … H'` reads only `H'` (through
its shifted resolvents at `E` and at the parameters of `Z`), never an auxiliary cube or a correction, so that Lemma 14.22 can
evaluate it at independently replaced matrices. Its clauses, in the paper's words:
* `QD.M9RealClauses`: (G1); (G2) with the bound `𝖺` of (14.33); `‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ CJ^{-4γ₃}` ((14.38)); both
  absolute block sums of `G_{s_J}` beyond `J^{1+γ₄/4}` at most `n^{-N}`; the vanishing displacement estimates (`≤ ε`);
* `QD.M9FullClauses` (level `j ≥ 1`): in addition (14.37) with the coefficient `𝖾` (`= 𝖾_{j-1} + C(J_-^{-0.1} + J^{-0.2})`);
* `QD.M9BaseClauses` (level `0`): in addition (G3) with the bound `𝖾` (Lemma 14.21: "items (G1)–(G3) hold");
* `QD.M9ExtraClauses` (§14.15): the small normalized conjugate error in operator norm, the repeated inverse bound,
  the bounds (14.11) and the middle profiles; for the nearby parameters of `Z` the comparisons of Proposition 12.1 ((12.1) with
  `h_* = J`) and of Lemma 14.19 (profiles and the two tails), the bounded factors for
  each pair, and (14.39) for each opposite pair.

**Quantities `o_M(1)` and `C`.** The paper's `o_M(1)` is the argument `ε`, its constants `C` one argument `C`, its tail precision the
argument `N`; statements choose them ("`∃ C`, `∀ ε > 0`, for `M` large").
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The entrywise conjugate `H̄` of an orbital matrix (proof of Lemma 14.12, 796: "intersect it with its image under
conjugation"; for a
Hermitian input, `H̄ = Hᵀ`). -/
def entrywiseConj (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  H'.map (starRingEnd ℂ)

/-- The clauses common to the conclusions of Lemma 14.20 and Lemma 14.21, for the input `H'` at
the time `s_J` on a cube of side `n`, the positive branch `g` at `E`, the grid `𝒢`, the parameters `p`, the bound `𝖺` (of
(14.33)), the constant `C`, the bound `ε` of the vanishing displacement errors and the tail precision `N`. With
`G = G_{s_J}(E + i0)`, `m = msc(E+i0)`, `X⁺ = 𝒳(G, G^*)`, `X⁺⁺ = 𝒳(G, G)`, `K⁺ = K_{s_J}(E+i0, E-i0)`, `K⁺⁺ = K_{s_J}(E+i0, E+i0)`:
(G1) crude bounds with constant `J^{ν₀/2}`, `J^{-2}‖X⁺⁺ - K⁺⁺‖ ≤ M^{-0.43}`, displacement errors at most `1/5` (`QD.RegularG1`);
(G2) on every box with sides at least `ℓ_J`, the root mean square of `g - m` and the excesses at most `𝖺` (`QD.RegularG2`);
(14.38): the transfer `𝒞⁰` is defined and `‖𝒞⁰ - (𝒞⁰)ᵗ‖ ≤ CJ^{-4γ₃}`;
tails: both absolute block sums of `G` beyond `J^{1+γ₄/4}` at most `n^{-N}`;
the displacement errors at most `ε`. -/
def M9RealClauses (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (a C ε N : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  let G := shiftedResolvent H' S (timeOf J) (E : ℂ) g
  let Xp := twoRes G Gᴴ
  let Kp := walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))
  -- (G1)
  RegularG1 S Cpr p.ν₀ p.q₀ J E H' g ∧
  -- (G2) with the bound (14.33)
  RegularG2 S Cemp J E a H' g ∧
  -- (14.38)
  IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (Xp * (1 - cplx S))) ∧
  matOpNorm (realC S (cellAverage 𝒢) (timeOf J) E g G - (realC S (cellAverage 𝒢) (timeOf J) E g G)ᵀ) ≤
    C * J ^ (-(4 * p.γ₃)) ∧
  -- tails beyond `J^{1+γ₄/4}`
  BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N)) G ∧
  -- vanishing displacement errors
  ∀ i, displacementError (tauOf J) 0 i Xp Kp ≤ ε

/-- The conclusions of Lemma 14.20 at a level `j ≥ 1`, as a predicate of the input `H'` with the
positive branch `g`: `QD.M9RealClauses` and (14.37), for every real `f` supported in a box of radius `J^{1.05}`,
`|fᵗ(𝒞 - 𝒰)f| ≤ 𝖾 · fᵗ𝒰f` with `𝒞 = 𝒞⁰`, `𝒰 = 𝒰⁰` at `E` on `𝒢` and `𝖾 = 𝖾_{j-1} + C(J_-^{-0.1} + J^{-0.2})` (the argument
`e`). **Box-radius convention** (does not fix the centre): "supported in a box of radius `J^{1.05}`" is read as
`QD.IsSupportedInBox (J^{1.05})`, a box of radius `J^{1.05}` in the maximum norm about a *site*; a box of radius `r` about a point
of `ℝ³` lies in one of radius `r + 1/2` about a site, so a statement wanting real centres passes the radius `J^{1.05} + 1/2`. -/
def M9FullClauses (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (a e C ε N : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H' g ∧
    ∀ f : Λ → ℝ, IsSupportedInBox (J ^ (1.05 : ℝ)) f →
      ‖(fun x => (f x : ℂ)) ⬝ᵥ ((realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
          realU S (cellAverage 𝒢) (timeOf J) E g) *ᵥ fun x => (f x : ℂ))‖ ≤
        e * ((fun x => (f x : ℂ)) ⬝ᵥ (realU S (cellAverage 𝒢) (timeOf J) E g *ᵥ fun x => (f x : ℂ))).re

/-- The conclusions of Lemma 14.21 at `J = J₀`, as a predicate of the input `H'` with the positive branch
`g`: `QD.M9RealClauses` (with `J_- = J₀^{1/B}` in the tails) and (G3), the relative error `‖𝒞⁰ - 𝒰⁰‖_𝒰 ≤ 𝖾` on `𝒢`. -/
def M9BaseClauses (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (a e C ε N : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  M9RealClauses S p Cpr Cemp J n E 𝒢 a C ε N H' g ∧
    relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
        (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
          realU S (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal e

/-- The further requirements of the event at the new length (§14.15), for the positive branch `g` at `E` and the upper
solutions `gZ z` at the parameters `z ∈ Z` (lower parameters by adjoints). With `G = G_{s_J}(E+i0)`, `G_z = G_{s_J}(z)`,
`τ = J^{-2}`:
* at `E`: the normalized conjugate error `τ‖X⁺ - K⁺‖ ≤ ε` (lists it once, generically; its uses are at `E`, and at the parameters
  of `Z` it follows from the `J^{-5}` comparisons, so it is not required there); the repeated
  inverse bound: `Id - τX⁺⁺S` invertible with `‖(Id - τX⁺⁺S)⁻¹‖_{∞→∞} < J^{0.001}` (strict, as in Lemma 14.2, and
  the hypothesis "strict inequalities at `E`" of Proposition 12.1 ); (14.11) with the constant `C` for
  `(T⁰, X⁺, X⁺⁺)`; the middle profile `‖G_{xy}‖ ≤ CJ^{γ₁}p_J(x,y)` of order `q_mid`;
* at each `z ∈ Z`, against `E` ((12.1) with `h_* = J` ): `‖g_z - g‖_∞ + max_{x,y}‖(G_z)_{xy} - G_{xy}‖ ≤ J^{-7}`
  (one bound on the sum) and `‖G_z - G‖ ≤ J^{-5}`; (Lemma 14.19) the middle profile of `G_z` and both absolute block sums
  of `G_z` beyond `J^{1+γ₄/4}` at most `n^{-N}`; the repeated factor bounds of (14.11);
* for `z₁, z₂ ∈ Z` (also `z₁ = z₂`), (12.1) "for either choice of signs": the operator, `∞→∞` and `1→1`
  norms of `X(z₁, z₂) - X⁺⁺` and of `X(z₁, z̄₂) - X⁺` sum to at most `J^{-5}` each, with `G(z̄) = G(z)ᴴ`. The orderings with the
  lower parameter first are the transposes of these (`𝒳(A, B)ᵗ = 𝒳(B, A)`), and the sum of the three norms is invariant under
  transposition, so they are included;
* for `z₁, z₂ ∈ Z`, at the opposite pair `(z₁, z̄₂)`: the transfer factor bounds of (14.11) and (14.39),
  `‖𝒞 - α_τ diag(Tᵗ𝟙) - 𝒞⁰‖ ≤ CJ^{-5}`. -/
def M9ExtraClauses [Nonempty Λ] (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr J : ℝ) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (Z : List ℂ) (C ε N : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ) : Prop :=
  let s := timeOf J
  let τ : ℝ := tauOf J
  let G := shiftedResolvent H' S s (E : ℂ) g
  let Gz : ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z => shiftedResolvent H' S s z (gZ z)
  let m := mscBoundary E
  -- at `E`
  τ * matOpNorm (twoRes G Gᴴ - walkKernel S s m (conj m)) ≤ ε ∧
  IsUnit (1 - (τ : ℂ) • (twoRes G G * cplx S)) ∧
  normInfInf (1 - (τ : ℂ) • (twoRes G G * cplx S))⁻¹ < J ^ (0.001 : ℝ) ∧
  FactorBounds S τ C (realT (cellAverage 𝒢) s E g) (twoRes G Gᴴ) (twoRes G G) ∧
  (∀ x y, matOpNorm (block G x y) ≤ C * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
  -- at each `z ∈ Z`
  (∀ z ∈ Z,
    (⨆ x : Λ, ‖gZ z x - g x‖) + (⨆ x : Λ, ⨆ y : Λ, matOpNorm (block (Gz z) x y - block G x y)) ≤ J ^ (-7 : ℝ) ∧
    matOpNorm (Gz z - G) ≤ J ^ (-5 : ℝ) ∧
    (∀ x y, matOpNorm (block (Gz z) x y) ≤ C * J ^ p.γ₁ * profile Cpr p.qMid J x.1 y.1) ∧
    BlockTailsAtMost (J ^ (1 + p.γ₄ / 4)) ((n : ℝ) ^ (-N)) (Gz z) ∧
    RepeatedFactorBounds S τ C (twoRes (Gz z) (Gz z))) ∧
  -- at each pair `(z₁, z₂)`, both sign choices
  (∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
    matOpNorm (twoRes (Gz z₁) (Gz z₂) - twoRes G G) + normInfInf (twoRes (Gz z₁) (Gz z₂) - twoRes G G) +
        normOneOne (twoRes (Gz z₁) (Gz z₂) - twoRes G G) ≤ J ^ (-5 : ℝ) ∧
    matOpNorm (twoRes (Gz z₁) (Gz z₂)ᴴ - twoRes G Gᴴ) + normInfInf (twoRes (Gz z₁) (Gz z₂)ᴴ - twoRes G Gᴴ) +
        normOneOne (twoRes (Gz z₁) (Gz z₂)ᴴ - twoRes G Gᴴ) ≤ J ^ (-5 : ℝ)) ∧
  -- at each opposite pair `(z₁, z̄₂)`
  ∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
    TransferFactorBounds S τ C
      (pairT (cellAverage 𝒢) s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁) (fun x => conj (gZ z₂ x)))
      (twoRes (Gz z₁) (Gz z₂)ᴴ) ∧
    matOpNorm
        (comparisonC
            (pairT (cellAverage 𝒢) s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁) (fun x => conj (gZ z₂ x)))
            (transfer S τ (twoRes (Gz z₁) (Gz z₂)ᴴ)) -
          alphaTau τ (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
            Matrix.diagonal ((pairT (cellAverage 𝒢) s z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁)
              (fun x => conj (gZ z₂ x)))ᵀ *ᵥ fun _ => 1) -
          realC S (cellAverage 𝒢) s E g G) ≤
      C * J ^ (-5 : ℝ)

/-- The requirements of the event at the new length on one input `H'` (§14.15): `H'` is Hermitian of range one, it
has a positive branch `g` at `E` (time `s_J`) for which the conclusions of Lemma 14.21 (level `j = 0`) or of Lemma 14.20
(level `j ≥ 1`) hold, and upper solutions `gZ z` at the parameters `z ∈ Z` for which `QD.M9ExtraClauses` hold. The
bounds `a`, `e` are those of (14.33) and (14.37) (at `j ≥ 1`) or `𝖺₀`, `𝖾₀` (at `j = 0`). -/
def M9EventClauses [Nonempty Λ] (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n j : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (Z : List ℂ) (a e C ε N : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧
    ∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g ∧
      (if j = 0 then M9BaseClauses S p Cpr Cemp J n E 𝒢 a e C ε N H' g
        else M9FullClauses S p Cpr Cemp J n E 𝒢 a e C ε N H' g) ∧
      ∃ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H' S (timeOf J) z (gZ z)) ∧
        M9ExtraClauses S p Cpr J n E 𝒢 Z C ε N H' g gZ

/-- The event at the new length (§14.15, `M9EventClaim`): the requirements `QD.M9EventClauses` hold at `H'` and at its
entrywise conjugate `H̄` ("intersect it with its image under conjugation"). A predicate of the matrix `H' = H^Λ_{s_J}` alone.
-/
def M9Event [Nonempty Λ] (S : Matrix Λ Λ ℝ) (p : M9.Params) (Cpr Cemp J : ℝ) (n j : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (Z : List ℂ) (a e C ε N : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N H' ∧ M9EventClauses S p Cpr Cemp J n j E 𝒢 Z a e C ε N (entrywiseConj H')

/-- The induction hypothesis `IH(j)` (R4 "induction"; §14.3 "assume Theorem 3.3 at every
level below `j`"): for the field `c`, the probability space `(Ω, P)` and the family `W` of lattice Brownian paths, for every level
`i < j` and every datum `𝔡 = (Λ, E, 𝒢, Z)` at level `i` with a cube of side `n`,
`P[not Good_{J_i}(H^Λ_{s_{J_i}}; 𝔡; 𝖺_i, 𝖾_i)] ≤ n^{-D₀}`, with `H^Λ_s = QD.hermitianBM (walkMatrix c Λ) W s` and the error bounds
`𝖺_i`, `𝖾_i` of (3.3). The paper's `P[Good] ≥ 1 - n^{-D₀}` is written for the complement (the outer measure of the
failure set is bounded, which needs no measurability). The bounds `𝖺_i ≤ M^{-0.45}`, `𝖾_i ≤ M^{-0.41}` of Theorem 3.3 are
deterministic and not part of `IH` (R4). Statements assert `IsBrownianFamily P ℱ W` and the constraints on the parameters. -/
def InductionHypothesis (I : Set ℝ) (Cpr ν₀ Cemp q₀ B γ₃ CG Cbulk Ca Ce D₀ : ℝ) (M : ℕ) (c : Cond) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (j : ℕ) : Prop :=
  ∀ i < j, ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ),
    IsDatumAtLevel I M B Cbulk i Λ n E 𝒢 Z →
      P {ω | ¬ GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c i E 𝒢 Z (errorBoundA M B Ca i) (errorBoundE M B Ce γ₃ i)
          (hermitianBM (walkMatrix c Λ) W (timeOf (lengthJ M B i)).toNNReal ω)} ≤
        ENNReal.ofReal ((n : ℝ) ^ (-D₀))

end QD
