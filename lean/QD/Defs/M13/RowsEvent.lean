module

public import QD.Defs.M6.Initial
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Setting
public import QD.Defs.M7.Continuation
public import QD.Defs.M7.Columns
public import QD.Defs.M3.Band
public import QD.Defs.M9.Parameters
public import QD.Defs.M13.Rows
public import QD.Defs.M11.Response
public import QD.Defs.M11.Cube

/-!
# The event of §18 on the cube (x.rows-event), as a predicate on one path

Paper: §18.1.

"We use prescribed lists of spectral parameters of polynomial size in `r`. Each list contains the real reference `E`, upper
parameters `z` with `|Re z - E| ≤ J^{-10}` and their conjugates. We require `Im z = 0` or `n^{-2} ≤ Im z ≤ J^{-10}`. At a positive
imaginary part we allow prescribed pairs of (18.1) even with twice the bound on the real parts. We also include the
parameters `E + ir^{-2}`". "Use Theorem 3.3 on `I₀` with a prescribed grid of level `j`. Take (G1)–(G3) for the datum
with empty list at each real reference and (G5) for the datum `(Λ, E', 𝒢, {E' + iη})` for each upper parameter `E' + iη` of
positive imaginary part … For a pair of distinct upper representatives we use (G5) for the datum `(Λ, E, 𝒢, {E₁ + iη, E₂ + iη})`
… The initial estimates of Definition 10.2 therefore hold … Proposition 11.1 applies through `h ≤ n`, in particular
through time one at positive imaginary part. Its conditional failure probability for the lists, including prescribed deterministic
times from which to compare continuations, is at most `exp(-J^{0.00002})`. We use Proposition 11.7 at order `q_*` in both
orientations at every site" (§18.1). The lemmas of §18 hold "on this event" (Lemma 18.3 ), and Lemma 18.3 uses
Proposition 11.6 on the event of Proposition 11.1.

The event is a predicate on one path `s ↦ H^Λ_s` of cube matrices (for the model, `hermitianBM (walkMatrix c Λ) W s ω`), so the
lemmas "on this event" are deterministic statements about paths satisfying it.

* `IsRowsEntry J E r ν₁ n E' η U`: one prescribed entry, a list `U` of upper representatives at the common
  imaginary part `η` with the energy `E'` of its datum: a real reference (`η = 0`, `U = [E']`), one upper parameter (`E' = Re z`),
  or a pair of distinct upper representatives (`E' = E`) of (18.1) with twice the bound on the real parts; every upper entry
  is admissible for Definition 10.2 and Proposition 11.1 (`M6.IsInitialParams`, the inequality ).
* `RowsConstants`: the constants of the cited statements that the event reads: `C_pr, C_emp, C_G, C_𝖺, C_𝖾` (Theorem 3.3, with
  the structural parameters `p : M9.Params`), the orders and families of the tests `q_*, q₀, C_d`, the further families and the
  profile order `q₁` (Proposition 11.1, Proposition 11.6), the constants `C, C_dist, δ, M₁` of Proposition 11.1 and `C_m, C_sh` of
  Proposition 11.7.
* `PropagationGood`, `LongprofileGood`, `ColumnsGood`: the events `Good` of `QD.Propagation.Stmt` (from the comparison time
  `s_a`; with the path norms, the block changes and the inverse trace Jacobian, `R = J^{ν₀}`), `Good₂` of `QD.Longprofile.Stmt` and
  `Good` of `QD.Columns.Stmt`, restated for one path, literally (the same clauses in the same order).
* `RowsEvent`: for every entry of the prescribed family: `QD.GoodAtLevel` at `s_J` for its datum (Theorem 3.3; empty list at a
  real reference), the initial estimate `M6.InitialEstimateReal/Upper` (Definition 10.2, the event `Init` of Proposition 11.1), and
  the three
  events above, `PropagationGood` from `s_J` and from every prescribed comparison time `s_a ∈ T_a` up to `s_fin`.
* `RowsTestEvent` (the event of Lemma 18.6, (18.12)) and `RowsResponseEvent` (the event of Proposition 17.1 used in
  Lemma 18.7, second line of (17.4) for `X₁` at the prescribed pairs, proof of Lemma 18.7) are the further events on which
  Lemma 18.7 is stated ("on the event of Lemma 18.6 including the preceding estimates, intersected with that
  of Proposition 17.1").

Readings: (G1)–(G5) are all required at each datum (`QD.GoodAtLevel`), which the paper's
uses only make smaller; the prescribed comparison times are a finite set `T_a`.
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.M13

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **One prescribed entry** of the lists of §18 (§18.1), for the reference `E`, the length `J`, the scale `r`, the exponent
`ν₁` of (18.1) and the cube side `n`: the energy `E'` of its datum, the common imaginary part `η` and the upper
representatives `U`. Either a real reference within `J^{-10}` of `E` (`η = 0`, `U = [E']`), or upper parameters with
`|Re z - E| ≤ J^{-10}`, `Im z = η ∈ [n^{-2}, J^{-10}]`, admissible for Definition 10.2 (`M6.IsInitialParams J n U`, the inequality
`(η² + ¼(E₁-E₂)²)^{1/2} ≤ J^{0.005}η` ), which are one parameter (`E' = Re z`) or a pair of distinct
representatives `[z₁, z₂]` (`E' = E`) of (18.1) with twice the bound on the real parts ("At a positive imaginary part we
allow prescribed pairs of (18.1) even with twice the bound on the real parts" ):
`r²(|Re z₁ - E| + |Re z₂ - E|) ≤ 2J^{ν₁}`, `J^{-ν₁} ≤ r²η ≤ J^{ν₁}`. -/
def IsRowsEntry (J E r ν₁ : ℝ) (n : ℕ) (E' η : ℝ) (U : List ℂ) : Prop :=
  |E' - E| ≤ J ^ (-10 : ℝ) ∧
    ((η = 0 ∧ U = [(E' : ℂ)]) ∨
      ((n : ℝ) ^ (-2 : ℝ) ≤ η ∧ η ≤ J ^ (-10 : ℝ) ∧ (∀ z ∈ U, z.im = η ∧ |z.re - E| ≤ J ^ (-10 : ℝ)) ∧
        M6.IsInitialParams J n U ∧
        ((∃ z, U = [z] ∧ E' = z.re) ∨
          (∃ z₁ z₂ : ℂ, U = [z₁, z₂] ∧ z₁ ≠ z₂ ∧ E' = E ∧
            r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ ∧ J ^ (-ν₁) ≤ r ^ 2 * η ∧ r ^ 2 * η ≤ J ^ ν₁))))

/-- **The constants read by the event of §18**: those of Theorem 3.3 (`C_pr, C_emp, C_G, C_𝖺, C_𝖾`), of the tests (`q_*, q₀, C_d`,
the further families, the profile order `q₁` of Proposition 11.6), of Proposition 11.1 (`C, C_dist, δ, M₁`) and of Proposition 11.7
(`C_m, C_sh`). The
structural parameters are a separate `p : M9.Params`. -/
structure RowsConstants where
  /-- `C_pr`, the profile constant. -/
  Cpr : ℝ
  /-- `C_emp`, the empirical constant. -/
  Cemp : ℝ
  /-- `C_G`, the constant of Definition 3.1 and Definition 3.2. -/
  CG : ℝ
  /-- `C_𝖺` of (3.3). -/
  Ca : ℝ
  /-- `C_𝖾` of (3.3). -/
  Ce : ℝ
  /-- `q_*`, the base order of the tests (the structural `p.qStar` as a natural number). -/
  qStar : ℕ
  /-- `q₀`, the order of the profile in the crude bounds (the structural `p.q₀` as a natural number). -/
  q₀ : ℕ
  /-- `C_d`, the constant of the continuation lengths. -/
  Cd : ℝ
  /-- The further families `(q, C_fam)` of the tests. -/
  further : List (ℕ × ℝ)
  /-- `q₁`, the profile order of Proposition 11.6. -/
  q₁ : ℕ
  /-- `C` of Proposition 11.1. -/
  Cprop : ℝ
  /-- `C_dist` of Proposition 11.1 (the coefficient of `μ` in the distance bounds). -/
  Cdist : ℝ
  /-- `δ` of Proposition 11.1 (the precision for a displacement error `ε`). -/
  δ : ℝ → ℝ
  /-- `M₁` of Proposition 11.1 (the threshold on `M` for a displacement error `ε`). -/
  M₁ : ℝ → ℝ
  /-- `C_m` of Proposition 11.7. -/
  Cm : ℝ
  /-- `C_sh` of Proposition 11.7 (the constants of the shifted weights). -/
  Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ

/-- The semicircle value at an upper representative `z` (`msc(z)` for `Im z > 0`, the boundary value at a real `z`), as in
`QD.Propagation.Stmt`. -/
noncomputable def mscUp (z : ℂ) : ℂ :=
  if 0 < z.im then scStieltjes z else mscBoundary z.re

/-- The semicircle value at the conjugate of an upper representative `z`, as in `QD.Propagation.Stmt`. -/
noncomputable def mscLow (z : ℂ) : ℂ :=
  if 0 < z.im then scStieltjes (conj z) else conj (mscBoundary z.re)

/-- **The event `Good` of Proposition 11.1** (`QD.Propagation.Stmt`, §11 to §11.1) for one path `Hs`, the list `U` at the imaginary
part `η`, from the initial time `s_J` to `s_fin` and with the comparison time `s_a`; the constants `C, C_dist, δ, M₁`, the precision
`μ` and `R = J^{ν₀}`. Restated literally from that statement (the same clauses in the same order:
existence of the solutions, the path norms (11.7), the block changes, the distances, the inverse trace Jacobian
(11.13), the real-parameter clauses, the displacement errors, the tests, the continuation error from `s_a`;
`H' s ω` replaced by `Hs s`). -/
def PropagationGood [Nonempty Λ] (S : Matrix Λ Λ ℝ) (𝒢 : Finpartition Λ) (C Cdist : ℝ) (δ M₁ : ℝ → ℝ) (μ : ℝ) (J R : ℝ)
    (n : ℕ) (η : ℝ) (U : List ℂ) (qStar : ℕ) (Cd : ℝ) (further : List (ℕ × ℝ)) (sJ sF sa : ℝ≥0)
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let 𝒬 := cellAverage 𝒢
  let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
  let Gof : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun t H z g => shiftedResolvent H S t z g
  let Br : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop :=
    fun t H gs => ∀ z ∈ U, M4.IsStabilityBranch H S t z (gs z)
  (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (Hs s) S s z g) ∧
  (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → M7.PathNormBound R (Hs s)) ∧
  (∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sF → ∀ g₁ g₂ : ℂ → Λ → ℂ,
    Br s₁ (Hs s₁) g₁ → Br s₂ (Hs s₂) g₂ → ∀ z ∈ U, ∀ x y : Λ,
      matOpNorm (block (Gof s₂ (Hs s₂) z (g₂ z) - Gof s₁ (Hs s₁) z (g₁ z)) x y) ≤
        J ^ (0.00004 : ℝ) * hgt s₁ ^ (-(1 / 2 : ℝ)) ∧
      matOpNorm (block (Gof s₂ (Hs s₂) z (g₂ z) - Gof s₁ (Hs s₁) z (g₁ z)) x y) ≤ J ^ (-(1 / 4 : ℝ))) ∧
  ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ g₀ gs ga : ℂ → Λ → ℂ,
    Br sJ (Hs sJ) g₀ → Br s (Hs s) gs → Br sa (Hs sa) ga →
    let G := fun z => Gof s (Hs s) z (gs z)
    let G₀ := fun z => Gof sJ (Hs sJ) z (g₀ z)
    let Ga := fun z => Gof sa (Hs sa) z (ga z)
    (∀ z₁ ∈ U, ∀ z₂ ∈ U,
      distFromWalk S 𝒬 s z₁ (conj z₂) (mscUp z₁) (mscLow z₂) (gs z₁) (fun x => conj (gs z₂ x))
          (twoRes (G z₁) (G z₂)ᴴ) ≤ ENNReal.ofReal (Cdist * μ + C * J ^ (-0.1 : ℝ)) ∧
      distSame (1 - s) η (twoRes (G z₁) (G z₂)) (walkKernel S s (mscUp z₁) (mscUp z₂)) ≤
        Cdist * (hgt sJ / hgt s) ^ 2 * μ + C * J ^ (-0.1 : ℝ)) ∧
    (∀ z ∈ U, IsUnit (1 - ((1 - s : ℝ) : ℂ) • (twoRes (G z) (G z) * cplx S)) ∧
      normInfInf (traceSolve S s (G z)) ≤ C * R ^ 10) ∧
    (η = 0 → ∀ E : ℝ, U = [(E : ℂ)] →
      IsUnit (realT 𝒬 s E (gs E)) ∧
      IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes (G E) (G E)ᴴ * (1 - cplx S))) ∧
      (∀ Q ∈ 𝒢.parts, rmsDeviation Q (gs E) (mscBoundary E) ≤ C * μ + C * J ^ (-0.1 : ℝ)) ∧
      relError S (1 - s) (realT 𝒬 s E (gs E)) (twoRes (G E) (G E)ᴴ) ≤
        relError S (1 - sJ) (realT 𝒬 sJ E (g₀ E)) (twoRes (G₀ E) (G₀ E)ᴴ) + ENNReal.ofReal (C * J ^ (-0.1 : ℝ))) ∧
    (∀ z ∈ U, ∀ i : Fin 3,
      displacementError (1 - s) η i (twoRes (G z) (G z)ᴴ) (walkKernel S s (mscUp z) (mscLow z)) < 1 / 2) ∧
    (∀ ε : ℝ, 0 < ε → μ ≤ δ ε → M₁ ε ≤ M → J ^ (40 : ℝ) ≤ hgt s → ∀ z ∈ U, ∀ i : Fin 3,
      displacementError (1 - s) η i (twoRes (G z) (G z)ᴴ) (walkKernel S s (mscUp z) (mscLow z)) ≤ ε) ∧
    (∀ z ∈ U, M4.ContinuationTests 1 S (g₀ z) (G₀ z) (G z) n J η s sJ sF qStar Cd further) ∧
    (sa ≤ s → ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      let Xo := twoRes (G z₁) (G z₂)ᴴ
      let Xoa := twoRes (Ga z₁) (Ga z₂)ᴴ
      let Xs := twoRes (G z₁) (G z₂)
      let Xsa := twoRes (Ga z₁) (Ga z₂)
      IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xoa * cplx S)) ∧ IsUnit (1 - ((s - sa : ℝ) : ℂ) • (Xsa * cplx S)) ∧
      M7.contErrorSame S s sa η Xs Xsa ≤ C * hgt sa ^ (-0.1 : ℝ) ∧
      (0 < η → M7.contErrorOpp S 𝒬 s sa (specGap z₁ (conj z₂)) (vStarPair (mscUp z₁) (mscLow z₂))
          (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
        ENNReal.ofReal (C * hgt sa ^ (-0.1 : ℝ))) ∧
      (η = 0 →
        IsUnit (1 + ((1 - s : ℝ) : ℂ) • (Xo * (1 - cplx S))) ∧
        IsUnit (1 + ((1 - s : ℝ) : ℂ) • (continuation S (s - sa) Xoa * (1 - cplx S))) ∧
        M7.contErrorReal S 𝒬 s sa (vStarPair (mscUp z₁) (mscLow z₂))
            (traceGap (gs z₁) fun x => conj (gs z₂ x)) Xo (traceGap (ga z₁) fun x => conj (ga z₂ x)) Xoa ≤
          ENNReal.ofReal (C * hgt sa ^ (-0.1 : ℝ))))

/-- **The event `Good` of Proposition 11.6** (`QD.Longprofile.Stmt`) for one path `Hs`, the list `U` at the imaginary
part `η`, with the profile constant `C_pr` and order `q₁`. Restated literally from the statement. -/
def LongprofileGood (S : Matrix Λ Λ ℝ) (Cpr : ℝ) (q₁ : ℕ) (J : ℝ) (η : ℝ) (U : List ℂ) (sJ sF : ℝ≥0)
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
  let Gof : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun t H z g => shiftedResolvent H S t z g
  let Br : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop :=
    fun t H gs => ∀ z ∈ U, M4.IsStabilityBranch H S t z (gs z)
  (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (Hs s) S s z g) ∧
  ∀ s₁ s₂ : ℝ≥0, sJ ≤ s₁ → s₁ ≤ s₂ → s₂ ≤ sF → ∀ g₁ g₂ : ℂ → Λ → ℂ,
    Br s₁ (Hs s₁) g₁ → Br s₂ (Hs s₂) g₂ → ∀ z ∈ U, ∀ x y : Λ,
      matOpNorm (block (Gof s₂ (Hs s₂) z (g₂ z) - Gof s₁ (Hs s₁) z (g₁ z)) x y) ≤
        J ^ (0.00004 : ℝ) * hgt s₁ ^ (-(1 / 2 : ℝ)) ∧
      matOpNorm (block (Gof s₂ (Hs s₂) z (g₂ z) - Gof s₁ (Hs s₁) z (g₁ z)) x y) ≤ J ^ (-(1 / 4 : ℝ)) ∧
      (J ^ (40 : ℝ) ≤ hgt s₂ →
        matOpNorm (block (Gof s₂ (Hs s₂) z (g₂ z)) x y) ≤ J ^ (25 : ℝ) * profile Cpr q₁ (hgt s₂) x.1 y.1)

/-- **The event `Good` of Proposition 11.7** (`QD.Columns.Stmt`) for one path `Hs`, the list `U` at the imaginary part
`η`, at order `q_*`, with the constants `C_m, C_sh`; both orientations (`G` and `G^*`) at every site. Restated literally from the
statement. -/
def ColumnsGood (S : Matrix Λ Λ ℝ) (Cm : ℝ) (Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (qStar : ℕ) (J : ℝ) (n : ℕ) (η : ℝ)
    (U : List ℂ) (sJ sF : ℝ≥0) (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let hgt : ℝ → ℝ := fun t => heightLength (1 - t) η
  let Gof : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    fun t H z g => shiftedResolvent H S t z g
  let Br : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (ℂ → Λ → ℂ) → Prop :=
    fun t H gs => ∀ z ∈ U, M4.IsStabilityBranch H S t z (gs z)
  (∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → ∀ z ∈ U, ∃ g : Λ → ℂ, M4.IsStabilityBranch (Hs s) S s z g) ∧
  ∀ s : ℝ≥0, sJ ≤ s → s ≤ sF → J ^ 2 ≤ hgt s → hgt s ≤ n → ∀ g₀ gs : ℂ → Λ → ℂ,
    Br sJ (Hs sJ) g₀ → Br s (Hs s) gs → ∀ z ∈ U,
    let G₀ := Gof sJ (Hs sJ) z (g₀ z)
    ∀ G' ∈ ({Gof s (Hs s) z (gs z), (Gof s (Hs s) z (gs z))ᴴ} : Set (Matrix (Λ × Fin M) (Λ × Fin M) ℂ)),
    ∀ x₀ : Λ, ∀ ψ : Fin M → ℂ, M3.IsUnitVec ψ →
      ∑ x, M3.columnWeight G' x₀ ψ x ^ 2 ≤ Cm * hgt s * M4.testU G₀ x₀ ψ ^ 2 ∧
      ∀ q : ℕ, q ≤ qStar →
        ∑ x, M7.columnWeightW S (g₀ z) G₀ x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
            M3.columnWeight G' x₀ ψ x ≤ Cm * hgt s ^ 2 * M4.testU G₀ x₀ ψ ∧
        ∀ b b' : Fin 3 → ℤ,
          ∑ x, M7.columnWeightShift S (g₀ z) G₀ b x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
              M3.columnWeight G' x₀ ψ x ≤ Csh b b' * hgt s ^ 2 * M4.testU G₀ x₀ ψ ∧
          ∑ x, M7.columnWeightShift₂ S (g₀ z) G₀ b b' x * (1 + (supDist x.1 x₀.1 : ℝ) / hgt s) ^ q *
              M3.columnWeight G' x₀ ψ x ≤ Csh b b' * hgt s ^ 2 * M4.testU G₀ x₀ ψ

/-- **The event of §18** (x.rows-event, §18.1) for one path `Hs` of cube matrices `H^Λ_s`: for the field `c`, the level `j`
(`J = J_j`), the cube `Λ` of side `n` with the grid `𝒢`, the prescribed family `𝓛` of entries
`(E', η, U)` (`IsRowsEntry`) and the prescribed comparison times `T_a`, with the structural parameters `p`, the constants `κ` and
the precision `μ`. For every entry: (G1)–(G5) of Theorem 3.3 at `s_J` for its datum (`QD.GoodAtLevel`; the list is empty at a real
reference) with the error bounds `𝖺_j, 𝖾_j`; the initial estimate of Definition 10.2 (the event `Init` of Proposition 11.1); the
event of
Proposition 11.1 from `s_J` and from every `s_a ∈ T_a` with `s_a ≤ s_fin` (with `R = J^{ν₀}`, `ν₀ = p.ν₀`: path norms, inverse
trace
Jacobian); those of Proposition 11.6 and Proposition 11.7. -/
def RowsEvent (p : M9.Params) (κ : RowsConstants) (μ : ℝ) (c : Cond) (M j : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ]
    (n : ℕ) (𝒢 : Finpartition Λ) (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0)
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let S := walkMatrix c Λ
  let J := lengthJ M p.B j
  let sJ : ℝ≥0 := (timeOf J).toNNReal
  ∀ e ∈ 𝓛,
    let E' := e.1
    let η := e.2.1
    let U := e.2.2
    let sF : ℝ≥0 := (M7.finalTime n η).toNNReal
    GoodAtLevel κ.Cpr p.ν₀ κ.Cemp (κ.q₀ : ℝ) p.B p.γ₃ κ.CG c j E' 𝒢 (if η = 0 then [] else U)
        (errorBoundA M p.B κ.Ca j) (errorBoundE M p.B κ.Ce p.γ₃ j) (Hs sJ) ∧
    (if η = 0 then M6.InitialEstimateReal S κ.Cpr p.ν₀ κ.Cemp κ.q₀ J μ 𝒢 E' (Hs sJ)
      else M6.InitialEstimateUpper S κ.Cpr p.ν₀ κ.Cemp κ.q₀ J μ 𝒢 U (Hs sJ)) ∧
    (∀ sa ∈ insert sJ Ta, sa ≤ sF →
      PropagationGood S 𝒢 κ.Cprop κ.Cdist κ.δ κ.M₁ μ J (J ^ p.ν₀) n η U κ.qStar κ.Cd κ.further sJ sF sa Hs) ∧
    LongprofileGood S κ.Cpr κ.q₁ J η U sJ sF Hs ∧
    ColumnsGood S κ.Cm κ.Csh κ.qStar J n η U sJ sF Hs

/-- The resolvent at a signed parameter (§18.1): `G_s(z)` for the upper sign and `G_s(z)^*` (the resolvent at `z̄`) for the
lower sign, from the shifted resolvent `G` at the upper representative `z`. -/
def signedRes (up : Bool) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  if up then G else Gᴴ

/-- The signed spectral parameter: `z` for the upper sign and `z̄` for the lower sign. -/
def signedParam (up : Bool) (z : ℂ) : ℂ :=
  if up then z else conj z

/-- The semicircle value at a signed parameter (`mscUp` for the upper sign, `mscLow` for the lower sign). -/
noncomputable def signedMsc (up : Bool) (z : ℂ) : ℂ :=
  if up then mscUp z else mscLow z

/-- The row against a site function, without conjugation (§18.2, "All sums of the row against tests are without
conjugation"): `Y f = ∑_x Y(x) f(x)`. -/
def rowPair (Y f : Λ → ℂ) : ℂ :=
  ∑ x, Y x * f x

/-- **The event of Lemma 18.6** ((18.12)) for one path `Hs`, with the constant `C_t` of its error term: for
every prescribed pair (two upper representatives `z₁, z₂` of one entry with `η > 0`, signs `up₁, up₂`, with
`J^{-ν₁} ≤ r²η ≤ J^{ν₁}` and the
real parts in twice the range of (18.1)), with `s_b = 1 - τ_b` and every choice of the branch solutions at `s_b` and at
time one, every listed test `f`, all sites `x₀, y` and inputs `ψ₂` at `x₀`, `ψ₁` at `y` with `U(ψ₁) = U(ψ₂) = 1` (`QD.rowForm` at
`G_{s_J}(E)`, for every positive branch at `s_J`):
`|r^{-2} Y₁ f_r - r^{-2} Y_{s_b} f_r - τ_b Y_{s_b} S (r^{-2} X̄₁ f_r)| ≤ C_t J^{-0.1}`, with `X̄₁` the continuation of `X_{s_b}`
to time one (5.20). -/
def RowsTestEvent (p : M9.Params) (Ct ν₁ ν₂ : ℝ) (c : Cond) (M j : ℕ) (Λ : Finset (Fin 3 → ℤ)) (r : ℝ) (E : ℝ)
    (𝓛 : List (ℝ × ℝ × List ℂ)) (Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ))
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let S := walkMatrix c Λ
  let J := lengthJ M p.B j
  let sJ : ℝ≥0 := (timeOf J).toNNReal
  ∀ gE : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E gE →
  let GE := shiftedResolvent (Hs sJ) S sJ (E : ℂ) gE
  ∀ e ∈ 𝓛, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
  ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ →
  ∀ up₁ up₂ : Bool,
  let η := e.2.1
  let τb := lastTau r J ν₂ η
  let sb : ℝ≥0 := (lastTime r J ν₂ η).toNNReal
  ∀ gb g1 : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs sb) S sb z (gb z)) →
    (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs 1) S 1 z (g1 z)) →
  let Gb : ℂ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z up =>
    signedRes up (shiftedResolvent (Hs sb) S sb z (gb z))
  let G1 : ℂ → Bool → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun z up =>
    signedRes up (shiftedResolvent (Hs 1) S 1 z (g1 z))
  let Xbar1 := continuation S (1 - sb) (twoRes (Gb z₂ up₂) (Gb z₁ up₁))
  ∀ f ∈ Lf, ∀ x₀ y : Λ, ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
    (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → rowForm J GE ψ₁ = 1 → rowForm J GE ψ₂ = 1 →
    let fr : Λ → ℂ := fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)
    let Y1 := rowVector (G1 z₂ up₂) (G1 z₁ up₁) ψ₂ ψ₁
    let Yb := rowVector (Gb z₂ up₂) (Gb z₁ up₁) ψ₂ ψ₁
    ‖((r ^ 2)⁻¹ : ℂ) * rowPair Y1 fr - ((r ^ 2)⁻¹ : ℂ) * rowPair Yb fr -
        (τb : ℂ) * rowPair Yb (cplx S *ᵥ (((r ^ 2)⁻¹ : ℂ) • (Xbar1 *ᵥ fr)))‖ ≤ Ct * J ^ (-0.1 : ℝ)

/-- **The event of Proposition 17.1 used in Lemma 18.7** (second line of (17.4) for `X₁`, proof of Lemma 18.7,
`QD.PResponse.Stmt`)
for one path `Hs`, with the constants `C_r, c_r` of Proposition 17.1, the exponent `ν` of its spectral range, the coefficients
`(ρ_J, a_J)` (`ρ`, `A`) of Proposition 16.1 and the solution choice at `s_J`: for every positive branch `g` at `s_J` and `E`, with
`υ = Im g / v_*(E)`, for every prescribed pair (as in `RowsTestEvent`, both orders and signs) and every listed test `f`, the
time-one matrix `X₁ = 𝒳(G₁(z₂), G₁(z₁))` satisfies `‖r^{-2}X₁f_r - υ ū_r‖_{(r)} + ‖r^{-2}X₁ᵗf_r - υ ū_r‖_{(r)} ≤ C_r J^{-c_r}` for
opposite signs, with `ū` the decaying solution at `ζ = r²Δ/v_*(E)` (`Δ = (z₊ - z₋)/(2i)`), and the same with `ū = 0` for equal
signs. -/
def RowsResponseEvent (p : M9.Params) (Cr cr ν₁ : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ) (c : Cond) (M j : ℕ)
    (Λ : Finset (Fin 3 → ℤ)) (r : ℝ) (E : ℝ) (𝓛 : List (ℝ × ℝ × List ℂ)) (Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ))
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  let S := walkMatrix c Λ
  let J := lengthJ M p.B j
  let sJ : ℝ≥0 := (timeOf J).toNNReal
  let vs := vStarReal E
  ∀ gE : Λ → ℂ, IsPositiveBranch (Hs sJ) S sJ E gE →
  let υ := massRatio gE vs
  ∀ e ∈ 𝓛, 0 < e.2.1 → J ^ (-ν₁) ≤ r ^ 2 * e.2.1 → r ^ 2 * e.2.1 ≤ J ^ ν₁ →
  ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, r ^ 2 * (|z₁.re - E| + |z₂.re - E|) ≤ 2 * J ^ ν₁ →
  ∀ up₁ up₂ : Bool,
  let w₁ := signedParam up₁ z₁
  let w₂ := signedParam up₂ z₂
  let X1 := twoRes ((Hs 1 - w₂ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)
    ((Hs 1 - w₁ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)
  ∀ f ∈ Lf,
    let fr : Λ → ℂ := fun x => ((sampleScaled r f x.1 : ℝ) : ℂ)
    (up₁ ≠ up₂ →
      let Δ : ℂ := if up₁ then (w₁ - w₂) / (2 * Complex.I) else (w₂ - w₁) / (2 * Complex.I)
      ∀ ubar : EuclideanSpace ℝ (Fin 3) → ℂ,
        IsDecayingSolution A ρ ((r ^ 2 : ℝ) * Δ / vs) (fun x => (f x : ℂ)) ubar →
        let υu : Λ → ℂ := fun x => (υ x : ℂ) * sampleScaled r ubar x.1
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr) - υu) +
          scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1ᵀ *ᵥ fr) - υu) ≤ Cr * J ^ (-cr)) ∧
    (up₁ = up₂ →
      scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1 *ᵥ fr)) +
        scaledNorm r (((r ^ (-2 : ℤ) : ℝ) : ℂ) • (X1ᵀ *ᵥ fr)) ≤ Cr * J ^ (-cr))

/-! ### Examples

A real reference is an entry. The event is vacuous for the empty family (a weak example); a nonempty instance needs a path
satisfying (G1)–(G5), which x.rows-event provides with high probability (not cheap to exhibit). -/

/-- The real reference `(E, 0, [E])` is an entry at every positive length. -/
example (J E r ν₁ : ℝ) (n : ℕ) (hJ : 0 < J) : IsRowsEntry J E r ν₁ n E 0 [(E : ℂ)] :=
  ⟨by simpa using Real.rpow_nonneg hJ.le (-10), Or.inl ⟨rfl, rfl⟩⟩

/-- The signed resolvent of the lower sign is the adjoint. -/
example (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : signedRes false G = Gᴴ := rfl

/-- Weak example: the events of Proposition 11.1, Proposition 11.6 and Proposition 11.7 hold on an empty time interval
(`s_fin < s_J`). -/
example [Nonempty Λ] (S : Matrix Λ Λ ℝ) (𝒢 : Finpartition Λ) (C Cdist μ J R η Cd Cpr Cm : ℝ) (δ M₁ : ℝ → ℝ)
    (n qStar q₁ : ℕ) (U : List ℂ) (further : List (ℕ × ℝ)) (Csh : (Fin 3 → ℤ) → (Fin 3 → ℤ) → ℝ) (sa : ℝ≥0)
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    PropagationGood S 𝒢 C Cdist δ M₁ μ J R n η U qStar Cd further 1 0 sa Hs ∧
      LongprofileGood S Cpr q₁ J η U 1 0 Hs ∧ ColumnsGood S Cm Csh qStar J n η U 1 0 Hs := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> intros <;> simp_all

/-- Weak example: the test and response events of the empty family hold for every path. -/
example (p : M9.Params) (Ct Cr cr ν₁ ν₂ ρ r E : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (c : Cond) (M j : ℕ)
    (Λ : Finset (Fin 3 → ℤ)) (Lf : List (EuclideanSpace ℝ (Fin 3) → ℝ))
    (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    RowsTestEvent p Ct ν₁ ν₂ c M j Λ r E [] Lf Hs ∧ RowsResponseEvent p Cr cr ν₁ A ρ c M j Λ r E [] Lf Hs := by
  simp [RowsTestEvent, RowsResponseEvent]

/-- Weak example: the event of the empty family holds for every path. -/
example (p : M9.Params) (κ : RowsConstants) (μ : ℝ) (c : Cond) (M j : ℕ) (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ]
    (n : ℕ) (𝒢 : Finpartition Λ) (Ta : Finset ℝ≥0) (Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    RowsEvent p κ μ c M j Λ n 𝒢 [] Ta Hs := by
  simp [RowsEvent]

end QD.M13
