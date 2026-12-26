module

public import QD.Defs.Setting.Lengths
public import QD.Defs.M1.Semicircle
public import QD.Defs.M1.Transforms
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Profiles, excesses, crude bounds, the forms and errors of §3, data, regular and good inputs

Source: Definition 3.2: the shifted resolvent at an upper parameter and on the positive branch
(§3.1), the forms (3.1), the relative norms and the relative error, the distance from the walk, the
same-sign and displacement errors, excesses and the profile, crude bounds, data at level `j` (§3.2),
Definition 3.1, Definition 3.2.

**Parameters.** At level `j` the paper writes `J = J_j`, `τ = J^{-2}`, `s_J = 1 - J^{-2}`; the definitions take `J` and statements
put `J = QD.lengthJ M B j` (the wrappers `QD.RegularAtLevel`, `QD.GoodAtLevel`, `QD.IsDatumAtLevel` do this). The structural
parameters are explicit, in the order of the paper (L0 `C_pr`; L1 items 1 `ν₀`, 3 `C_emp`, 8 `q₀`, 11 `B, γ₃`, 15
`C_G`); their constraints (`ν₀ ∈ (0, 10^{-16}]`, …) are asserted by statements. The conductance field is `QD.Cond`.
`S` is the walk matrix of the cube
(`QD.walkMatrix c Λ`).

**The shifted resolvent is characterized, not chosen.** `QD.Regular` asserts that a positive branch `g` at `E` exists and that the
clauses (G1)–(G4) hold for it; since the positive branch is unique when it exists (Proposition 5.1, its own statement), this is the
paper's definition. `QD.Good` asserts in addition upper solutions at the parameters of `Z` and (G5)–(G6) for them, for the same `g`.
Lower parameters use the adjoint: `G_s(z̄) = G_s(z)^*`, `g(z̄) = conj g(z)`, `msc(z̄) = msc (conj z)` (§3.1).
-/

@[expose] public section

open scoped Matrix ENNReal ComplexConjugate ComplexOrder

namespace QD

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Profile, excesses, crude bounds -/

/-- The profile of order `q` at the length `J`, `p_J(x,y) = (1 + |x-y|_∞)^{-1/2} (1 + |x-y|_∞/(C_pr q J))^{-q/2}`
(§3.1). -/
noncomputable def profile (Cpr q J : ℝ) (x y : Fin 3 → ℤ) : ℝ :=
  (1 + (supDist x y : ℝ)) ^ (-(1 / 2 : ℝ)) * (1 + (supDist x y : ℝ) / (Cpr * q * J)) ^ (-(q / 2))

/-- The `L^{1000}` norm of `(f - C)_+` for the uniform probability measure on the sites of `Q` (§3.1). -/
noncomputable def excessNorm (Q : Finset (Fin 3 → ℤ)) (C : ℝ) (f : Λ → ℝ) : ℝ :=
  boxMean Q (fun x => max (f x - C) 0 ^ Numbers.excessExp) ^ (1 / (Numbers.excessExp : ℝ))

/-- The two excesses on the box `Q`, the `L^{1000}` norms of `(‖G_{xx}‖ - C_emp)_+` and of `((Im gₓ)⁻¹ - C_emp)_+`, are at most
`b` (§3.1). `((Im gₓ)⁻¹)` is Lean's `0` where `Im gₓ = 0` (the paper's excess is infinite there): statements
reading this outside `QD.Regular`/`QD.Good` (where the crude bounds give `Im gₓ > 0`) assert `0 < Im gₓ`. -/
def ExcessesAtMost (Cemp b : ℝ) (Q : Finset (Fin 3 → ℤ)) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  excessNorm Q Cemp (fun x => matOpNorm (block G x x)) ≤ b ∧ excessNorm Q Cemp (fun x => ((g x).im)⁻¹) ≤ b

/-- The root mean square `(|Q|⁻¹ ∑_{x ∈ Q} |gₓ - m|²)^{1/2}` of `g - m` on `Q` (Definition 3.1, with `m = msc(E+i0)`). -/
noncomputable def rmsDeviation (Q : Finset (Fin 3 → ℤ)) (g : Λ → ℂ) (m : ℂ) : ℝ :=
  √(boxMean Q (fun x => ‖g x - m‖ ^ 2))

/-- The inequalities of the crude bounds with constant `R` (§3.1), for the input `H'` and the shifted resolvent
`G`: `‖H'‖ ≤ R`, `R⁻¹ Id_M ⪯ Im G_{xx} ⪯ R Id_M` and `‖G_{xy}‖ ≤ R p_J(x,y)` with `p_J` of order `q`. -/
def CrudeBoundsCore (Cpr q J R : ℝ) (H' G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  matOpNorm H' ≤ R ∧
    (∀ x, Matrix.PosSemidef (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1) ∧
      Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G x x))) ∧
    ∀ x y, matOpNorm (block G x y) ≤ R * profile Cpr q J x.1 y.1

/-- `H'` satisfies the crude bounds with constant `R` at the real energy `E` (§3.1): the equation of the shifted
resolvent with `H'` at time `s` has a solution on the positive branch at `E`, and its resolvent satisfies `QD.CrudeBoundsCore`. -/
def CrudeBoundsReal (S : Matrix Λ Λ ℝ) (s : ℝ) (Cpr q J R : ℝ) (E : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ g, IsPositiveBranch H' S s E g ∧ CrudeBoundsCore Cpr q J R H' (shiftedResolvent H' S s (E : ℂ) g)

/-- `H'` satisfies the crude bounds with constant `R` at the upper parameter `z` (§3.1). -/
def CrudeBoundsUpper (S : Matrix Λ Λ ℝ) (s : ℝ) (Cpr q J R : ℝ) (z : ℂ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∃ g, IsUpperSolution H' S s z g ∧ CrudeBoundsCore Cpr q J R H' (shiftedResolvent H' S s z g)

/-! ### Errors -/

/-- The same-sign error `h^{-2} ‖X - K‖` with `h = (τ + η)^{-1/2}` (§3.1), for `X = X_s(z₁,z₂)` and
`K = K_s(z₁,z₂)` at two parameters on the same side at the height `η`. -/
noncomputable def sameSignError (τ η : ℝ) (X K : Matrix Λ Λ ℂ) : ℝ :=
  heightLength τ η ^ (-2 : ℝ) * matOpNorm (X - K)

/-- The displacement error in the direction `i`, `h^{-2} ‖(((xᵢ - yᵢ)/h)^{200} (X⁺ - K⁺)_{xy})_{x,y}‖` (§3.1),
with `h = (τ + η)^{-1/2}`. -/
noncomputable def displacementError (τ η : ℝ) (i : Fin 3) (X K : Matrix Λ Λ ℂ) : ℝ :=
  heightLength τ η ^ (-2 : ℝ) *
    matOpNorm (Matrix.of fun x y : Λ =>
      ((((x.1 i - y.1 i : ℤ) : ℂ) / (heightLength τ η : ℂ)) ^ Numbers.displacementPower * (X - K) x y))

/-! ### The forms (3.1) for a pair of parameters -/

/-- The transform `T` of (3.1) for the pair `(z₁, z₂)` with semicircle values `m₁, m₂` and trace fields `g₁, g₂`, at time `s`
(`τ = 1 - s`) on the grid with averaging matrix `𝒬` (§3.1). -/
noncomputable def pairT (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g₁ g₂ : Λ → ℂ) : Matrix Λ Λ ℂ :=
  transformT 𝒬 (1 - s) (specGap z₁ z₂) (vStarPair m₁ m₂) (traceGap g₁ g₂)

/-- The distance from the walk `𝖽(z₁, z₂) = ‖diag(v - v_*)𝒬‖ + (τ + |Δ|)‖X - K‖ + ‖(1 + S(T - 1))ᵗ(1 - τXS)T - (1 - τKS)‖_Φ`
with `Φ = (1 - S + |Δ|)(1 - S + |Δ| + τ)⁻¹` and `K = K_s(z₁, z₂)` (§3.1), for the upper parameter `z₁` and the
lower parameter `z₂` (with semicircle values `m₁, m₂`, trace fields `g₁, g₂` and `X = X_s(z₁, z₂)`). It is `dist_τ` of
(5.28) between `(v, X)` and the reference `(v_* 𝟙, K_s)`. Value in `[0, ∞]`. -/
noncomputable def distFromWalk (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s : ℝ) (z₁ z₂ m₁ m₂ : ℂ) (g₁ g₂ : Λ → ℂ)
    (X : Matrix Λ Λ ℂ) : ℝ≥0∞ :=
  distOpp S 𝒬 (1 - s) (specGap z₁ z₂) (vStarPair m₁ m₂) (traceGap g₁ g₂) X (fun _ => vStarPair m₁ m₂)
    (walkKernel S s m₁ m₂)

/-- The real forms at the energy `E` (`z₁ = E + i0`, `z₂ = E - i0`, §3.1): the transform `T⁰`, built from the
positive-branch trace field `g` (so `v = Im g`, `v_* = v_*(E)`, `Δ = 0`). The formula `QD.mscBoundary E` is `msc(E+i0)` only for
`|E| ≤ 2`, and `v_*(E) > 0` needs `|E| < 2`: statements assert `|E| < 2` (true for `E ∈ I_j` once `M ≥ M₀`). -/
noncomputable def realT (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) : Matrix Λ Λ ℂ :=
  pairT 𝒬 s E E (mscBoundary E) (conj (mscBoundary E)) g (fun x => conj (g x))

/-- `𝒞⁰ = (T⁰)ᵗ 𝓕⁰ T⁰` at the real energy `E`, with `X⁺ = X_s(E+i0, E-i0) = 𝒳(G, G^*)` (§3.1). Defined
where `1 + τ X⁺ (1 - S)` is invertible (`QD.Regular` asserts it). -/
noncomputable def realC (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Matrix Λ Λ ℂ :=
  comparisonC (realT 𝒬 s E g) (transfer S (1 - s) (twoRes G Gᴴ))

/-- `𝒰⁰ = 𝒫 - τ𝒫(1 - S + τ𝒫)⁻¹𝒫`, `𝒫 = (T⁰)ᵗ T⁰`, at the real energy `E` (§3.1). -/
noncomputable def realU (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s E : ℝ) (g : Λ → ℂ) : Matrix Λ Λ ℂ :=
  formU S (1 - s) (realT 𝒬 s E g)

/-! ### Data, regular and good inputs -/

/-- A datum `𝔡 = (Λ, E, 𝒢, Z)` at the level with length `J` (§3.2): a cube `Λ` of side `n` with
`J^{90} ≤ n ≤ J^{B³}`, an energy `E ∈ I_j`, a grid `𝒢` of level `j` on `Λ` (cells of `ℓ_J` to `3ℓ_J` sites per side), and a list
`Z` of at most two upper parameters `E' + iη` with a common height `n^{-2} ≤ η ≤ J^{-10}` and `|E' - E| ≤ J^{-10}`. -/
def IsDatum (B J : ℝ) (Ij : Set ℝ) (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ) : Prop :=
  IsCubeOfSide Λ n ∧ J ^ Numbers.minSideExp ≤ n ∧ (n : ℝ) ≤ J ^ (B ^ 3) ∧ E ∈ Ij ∧ IsGridOfLevel (ellOf J) Λ 𝒢 ∧
    Z.length ≤ 2 ∧
    ∃ η : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ J ^ (-Numbers.paramExp) ∧
      ∀ z ∈ Z, z.im = η ∧ |z.re - E| ≤ J ^ (-Numbers.paramExp)

/-- A datum at level `j` (§3.2), with `J = J_j` and `I_j` for the compact interval `I`. -/
def IsDatumAtLevel (I : Set ℝ) (M : ℕ) (B Cbulk : ℝ) (j : ℕ) (Λ : Finset (Fin 3 → ℤ)) (n : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (Z : List ℂ) : Prop :=
  IsDatum B (lengthJ M B j) (intervalJ I M B Cbulk j) Λ n E 𝒢 Z

/-- Clause (G1) of Definition 3.1 for the positive-branch trace field `g` at `E` of `H'` at the
time `s_J`: crude bounds with constant `J^{ν₀/2}` (profile of order `q₀`), same-sign error `J^{-2}‖X⁺⁺ - K⁺⁺‖ ≤ M^{-0.43}`, and each
displacement error (with `h = τ^{-1/2}`) at most `1/5`. -/
def RegularG1 (S : Matrix Λ Λ ℝ) (Cpr ν₀ q₀ J : ℝ) (E : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  CrudeBoundsCore Cpr q₀ J (J ^ (ν₀ / 2)) H' (shiftedResolvent H' S (timeOf J) (E : ℂ) g) ∧
  J ^ (-2 : ℝ) * matOpNorm (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
      walkKernel S (timeOf J) (mscBoundary E) (mscBoundary E)) ≤ (M : ℝ) ^ (-Numbers.sameSignExp) ∧
  ∀ i, displacementError (tauOf J) 0 i
      (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g)ᴴ)
      (walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))) ≤ Numbers.displacementBound

/-- Clause (G2) of Definition 3.1: on every box `Q ⊆ Λ` with sides at least `ℓ_J`, the root mean
square of `g - msc(E+i0)` and the two excesses (constant `C_emp`) at `E` are at most `𝖺`. -/
def RegularG2 (S : Matrix Λ Λ ℝ) (Cemp J : ℝ) (E : ℝ) (a : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf J) Q →
    rmsDeviation Q g (mscBoundary E) ≤ a ∧ ExcessesAtMost Cemp a Q (shiftedResolvent H' S (timeOf J) (E : ℂ) g) g

/-- The clauses (G1)–(G4) of Definition 3.1 for the positive branch `g` at `E` of the input
`H'` at the time `s_J`, on the grid `𝒢`, with error bounds `(𝖺, 𝖾)`:
(G1) crude bounds with constant `J^{ν₀/2}`, same-sign error `J^{-2}‖X⁺⁺ - K⁺⁺‖ ≤ M^{-0.43}`, each displacement error at most `1/5`;
(G2) on every box with sides at least `ℓ_J` (inside `Λ`), the root mean square of `g - msc(E+i0)` and the excesses at most `𝖺`;
(G3) the relative error `‖𝒞⁰ - 𝒰⁰‖_𝒰 ≤ 𝖾` on `𝒢` (with the transfer defined: `1 + τX⁺(1 - S)` invertible);
(G4) `‖𝒞⁰ - (𝒞⁰)ᵗ‖_𝒰 ≤ C_G J^{-3γ₃}`. -/
def RegularClauses (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ γ₃ CG J : ℝ) (E : ℝ) (𝒢 : Finpartition Λ) (a e : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  RegularG1 S Cpr ν₀ q₀ J E H' g ∧
  RegularG2 S Cemp J E a H' g ∧
  -- (G3)
  IsUnit (1 + ((tauOf J : ℝ) : ℂ) •
    (twoRes (shiftedResolvent H' S (timeOf J) (E : ℂ) g) (shiftedResolvent H' S (timeOf J) (E : ℂ) g)ᴴ * (1 - cplx S))) ∧
  relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
      (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
        realU S (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal e ∧
  -- (G4)
  relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
      (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g) -
        (realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g))ᵀ) ≤
    ENNReal.ofReal (CG * J ^ (-(3 * γ₃)))

/-- Definition 3.1: the Hermitian matrix `H'` of range one on `Λ` is regular at `E` with error
bounds `(𝖺, 𝖾)` (on the grid `𝒢`, at the length `J`): there is the positive branch `g` at `E` of the shifted resolvent with `H'` at
time `s_J` (part of the crude bounds of (G1)), and (G1)–(G4) hold for it. The paper takes `𝖺, 𝖾 ∈ (0, 1]` and `𝔡` a datum:
statements assert them, and `|E| < 2` (for `QD.mscBoundary E`; true for `E ∈ I_j` once `M ≥ M₀`). -/
def Regular (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ γ₃ CG J : ℝ) (E : ℝ) (𝒢 : Finpartition Λ) (a e : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧
    ∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g ∧ RegularClauses S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H' g

/-- The clauses (G5)–(G6) of Definition 3.2, for the positive branch `g` at `E` and the upper
solutions `gZ z` at the parameters `z ∈ Z` (time `s_J`):
(G5) at each `z ∈ Z` crude bounds with constant `J^{3ν₀/4}`; on boxes of sides at least `J` the excesses at most `C_G M^{-0.41}`;
for all `z₁, z₂ ∈ Z` the distance `𝖽(z₁, z̄₂) ≤ C_G M^{-0.41}` and the same-sign error of `(z₁, z₂)` at most `C_G M^{-0.43}`; the
displacement errors at most `1/5`;
(G6) for `z₁, z₂ ∈ Z`, `𝒞` of (3.1) for the pair `(z₁, z̄₂)` at `τ = J^{-2}` on `𝒢` exists (`1 + τX(1 - S)` invertible) and
`‖𝒞 - α_τ diag(Tᵗ𝟙) - 𝒞⁰‖_τ ≤ C_G J^{-4}` ((3.2)). -/
def GoodClauses (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ CG J : ℝ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) (gZ : ℂ → Λ → ℂ) : Prop :=
  -- (G5)
  (∀ z ∈ Z, CrudeBoundsCore Cpr q₀ J (J ^ (3 * ν₀ / 4)) H' (shiftedResolvent H' S (timeOf J) z (gZ z))) ∧
  (∀ z ∈ Z, ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
    ExcessesAtMost Cemp (CG * (M : ℝ) ^ (-Numbers.formBoundExp)) Q (shiftedResolvent H' S (timeOf J) z (gZ z)) (gZ z)) ∧
  (∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
    distFromWalk S (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁) (fun x => conj (gZ z₂ x))
        (twoRes (shiftedResolvent H' S (timeOf J) z₁ (gZ z₁)) (shiftedResolvent H' S (timeOf J) z₂ (gZ z₂))ᴴ) ≤
      ENNReal.ofReal (CG * (M : ℝ) ^ (-Numbers.formBoundExp)) ∧
    sameSignError (tauOf J) z₁.im
        (twoRes (shiftedResolvent H' S (timeOf J) z₁ (gZ z₁)) (shiftedResolvent H' S (timeOf J) z₂ (gZ z₂)))
        (walkKernel S (timeOf J) (scStieltjes z₁) (scStieltjes z₂)) ≤ CG * (M : ℝ) ^ (-Numbers.sameSignExp)) ∧
  (∀ z ∈ Z, ∀ i, displacementError (tauOf J) z.im i
      (twoRes (shiftedResolvent H' S (timeOf J) z (gZ z)) (shiftedResolvent H' S (timeOf J) z (gZ z))ᴴ)
      (walkKernel S (timeOf J) (scStieltjes z) (scStieltjes (conj z))) ≤ Numbers.displacementBound) ∧
  -- (G6)
  ∀ z₁ ∈ Z, ∀ z₂ ∈ Z,
    IsUnit (1 + ((tauOf J : ℝ) : ℂ) •
      (twoRes (shiftedResolvent H' S (timeOf J) z₁ (gZ z₁)) (shiftedResolvent H' S (timeOf J) z₂ (gZ z₂))ᴴ *
        (1 - cplx S))) ∧
    relNorm (energyForm S (tauOf J) 0)
        (comparisonC (pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁)
            (fun x => conj (gZ z₂ x)))
          (transfer S (tauOf J)
            (twoRes (shiftedResolvent H' S (timeOf J) z₁ (gZ z₁)) (shiftedResolvent H' S (timeOf J) z₂ (gZ z₂))ᴴ)) -
          alphaTau (tauOf J) (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂))) •
            Matrix.diagonal ((pairT (cellAverage 𝒢) (timeOf J) z₁ (conj z₂) (scStieltjes z₁) (scStieltjes (conj z₂)) (gZ z₁)
              (fun x => conj (gZ z₂ x)))ᵀ *ᵥ fun _ => 1) -
          realC S (cellAverage 𝒢) (timeOf J) E g (shiftedResolvent H' S (timeOf J) (E : ℂ) g)) ≤
      ENNReal.ofReal (CG * J ^ (-Numbers.mixedFormExp))

/-- Definition 3.2: `𝖦𝗈𝗈𝖽_J(H'; 𝔡; 𝖺, 𝖾)` for `𝔡 = (Λ, E, 𝒢, Z)`: `H'` is regular at `E` with
the error bounds `(𝖺, 𝖾)` and, for the same positive branch `g` and the upper solutions `gZ z` at the parameters `z ∈ Z` (unique by
Proposition 5.1), (G5)–(G6) hold. -/
def Good (S : Matrix Λ Λ ℝ) (Cpr ν₀ Cemp q₀ γ₃ CG J : ℝ) (E : ℝ) (𝒢 : Finpartition Λ) (Z : List ℂ) (a e : ℝ)
    (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  H'.IsHermitian ∧ IsRangeOne H' ∧
    ∃ g : Λ → ℂ, IsPositiveBranch H' S (timeOf J) E g ∧ RegularClauses S Cpr ν₀ Cemp q₀ γ₃ CG J E 𝒢 a e H' g ∧
      ∃ gZ : ℂ → Λ → ℂ, (∀ z ∈ Z, IsUpperSolution H' S (timeOf J) z (gZ z)) ∧
        GoodClauses S Cpr ν₀ Cemp q₀ CG J E 𝒢 Z H' g gZ

/-- Definition 3.1 at level `j` for the conductance field `c`: the walk of the cube and `J = J_j`.
-/
def RegularAtLevel (Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ) (c : Cond) (j : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (a e : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  Regular (walkMatrix c Λ) Cpr ν₀ Cemp q₀ γ₃ CG (lengthJ M B j) E 𝒢 a e H'

/-- `𝖦𝗈𝗈𝖽_J(H'; 𝔡; 𝖺, 𝖾)` at level `j` for the conductance field `c` (Definition 3.2): the walk of the cube and
`J = J_j`. -/
def GoodAtLevel (Cpr ν₀ Cemp q₀ B γ₃ CG : ℝ) (c : Cond) (j : ℕ) (E : ℝ) (𝒢 : Finpartition Λ)
    (Z : List ℂ) (a e : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  Good (walkMatrix c Λ) Cpr ν₀ Cemp q₀ γ₃ CG (lengthJ M B j) E 𝒢 Z a e H'

end QD
