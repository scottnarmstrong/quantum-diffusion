module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar
public import QD.Defs.M8.Setup

/-!
# Proposition 14.1 (Count at every positive level): the exact statement

Source: §14.1
(count parameters, (14.2)), proof of Proposition 14.1 (proof "assuming Theorem 3.3 below `j`").
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal

namespace QD.Levelcount

/-- **Proposition 14.1** (printed form, unconditional).

Clause map (paper clause; Lean form; difference and reason):

* "For admissible parameters": the interval, `c_*` and the structural parameters through `C_emp` as in `QD.Induction.Stmt`
  (`C_G` and `D₀` do not occur: the printed proposition is unconditional; its proof uses Theorem 3.3 at some admissible
  `C_G, D₀`, so they are internal), then the count parameters: `∃ NStar : ℕ → ℕ` ("The integer `N_*` depends only on `k_*`, the
  lower trace constant in (13.3) and the diagonal bound in Proposition 13.2", constants fixed by the structural parameters), and
  every
  `cp : QD.M9.CountParams` with `cp.Admissible` (§14.1: `k_* ≥ 1`, `ν_*, c_rad, D₁ > 0`, `C_cnt > 10(1 + D₁)`, `c_box > 0`,
  `3c_box C_cnt < c_rad`) and `NStar cp.kStar ≤ cp.NStar` (a larger `N_*` only weakens the conclusion). `cp.D₁` is the count
  confidence `D1count` . Order: `[Σ, D₁, C_cnt, k_*, ν_*, N_*, c_rad] ∃ M₀`.
* "for all sufficiently large `M` and every `j ≥ 1`": `∃ M₀ ∀ M ≥ M₀ ∀ j ≥ 1`, `J = J_j`.
* "the prescribed data above": a deterministic cube `Λ` of side `n ∈ [J^{80}, 3J^{100}]` (`QD.IsCubeOfSide`), a site
  `x₀ ∈ Λ`, `E ∈ I_j` (`QD.intervalJ`); every field `c` with (C3) and every Brownian family, `H = H^Λ_{s_J}`.
  `G⁰ = (H - z_*)⁻¹` is `QD.scalarResolvent J E H` ((14.2)).
* "outside probability `J^{-D₁}` some set of at most `N_*` sites within distance `⌊c_rad log J/log(eM)⌋` of `x₀` has at least
  `k_*M` eigenvalues of the compression of `Im G⁰` at least `J^{-ν_*}`": `P {¬ ∃ A …} ≤ J^{-D₁}` with `A : Finset Λ` nonempty,
  `A.card ≤ N_*`, `supDist x₀ x ≤ QD.countRadius c_rad J M` for `x ∈ A` (reading: the lattice distance is the maximum norm of the
  profiles, §3.1; the candidates of Lemma 14.9, are "the form of the sets given by Proposition 14.1"), and
  `k_* M ≤ QD.eigCountAtLeast (compress (Im G⁰) (orbitalsOf M A)) (J^{-ν_*})`. The set may depend on `ω`.
  Nonemptiness (added): (`k_* M ≥ 1` eigenvalues need a nonempty set; stated for the candidates of Lemma 14.9).
* "If `M ≤ Θ^{10^{-25}}`, one may prescribe the sites at inward steps `0, …, k_*` from `x₀` along the second coordinate axis of
  the observation cube" (`Θ = C_cnt log J`): second conjunct, for `QD.M8.IsSmallOrbitalCase M Θ`: for each sign `σ = ±1` such
  that the `k_* + 1` sites `x₀ + tσe₂` (`0 ≤ t ≤ k_*`) lie in `Λ` ("inward"; reading: the observation cube may be placed with its
  corner at `x₀` on either side that fits, proof of Proposition 14.1 "the corner cube … with room for `k_* + 1` inward sites"),
  the count holds
  outside probability `J^{-D₁}` on exactly this deterministic set. The second axis is `Fin 3` index `1`.
* Probabilities are outer measures of the failure sets.

Not vacuous: `CountParams.Admissible` is satisfiable (`k_* = 1`, `ν_* = c_rad = 1`, `D₁ = 1`, `C_cnt = 21`, `c_box = 1/100`);
cubes of side `⌈J^{80}⌉` exist; the eigenvalue count is not junk (`matImPart` of the compression is Hermitian).

Uses: Lemma 19.6, Lemma 19.8 (proof of Lemma 19.6, with their own `k_*, ν_*`, "Further uses of Proposition 14.1 may take their own
count parameters before `M₀`", §14.2). Inside §14 the level-`j` lemmas use
`M9CountstepClaim` (`QD.M9CountstepClaim.Stmt`, the form under `IH(j)`) instead, which breaks the cycle. This statement is proved
by
`QD.M9CountstepClaim.Stmt → QD.Induction.Stmt → QD.Levelcount.Stmt`. Words of the paper's proof: the two cases of (13.1);
Lemma 14.8 ((14.9)), Lemma 14.5, Proposition 13.3 with `w₀ = 100(k_* + 2)² + 1`; Cauchy–Schwarz and the random
choice of `N_*` sites; `3c_box C_cnt < c_rad`; the factor `s_J^{-1/2}`; `j = 1` lies in the second case. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∃ NStar : ℕ → ℕ,
  ∀ cp : M9.CountParams, cp.Admissible → NStar cp.kStar ≤ cp.NStar →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ j : ℕ, 1 ≤ j →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (Λ : Finset (Fin 3 → ℤ)) (n : ℕ), IsCubeOfSide Λ n →
    let J := lengthJ M p.B j
    J ^ (80 : ℝ) ≤ n → (n : ℝ) ≤ 3 * J ^ (100 : ℝ) →
  ∀ x₀ : Fin 3 → ℤ, x₀ ∈ Λ → ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
    let H : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω
    -- the count on the set `A` of sites
    let CountAt : Finset Λ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Prop := fun A H' =>
      cp.kStar * M ≤ eigCountAtLeast (compress (matImPart (scalarResolvent J E H')) (orbitalsOf M A)) (J ^ (-cp.νStar))
    P {ω | ¬ ∃ A : Finset Λ, A.Nonempty ∧ A.card ≤ cp.NStar ∧
        (∀ x ∈ A, supDist x₀ x.1 ≤ countRadius cp.cRad J M) ∧ CountAt A (H ω)} ≤
      ENNReal.ofReal (J ^ (-cp.D₁)) ∧
    (M8.IsSmallOrbitalCase M (countTheta cp.Ccnt J) →
      ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        (∀ t : ℕ, t ≤ cp.kStar → x₀ + ((t : ℤ) * σ) • Pi.single 1 1 ∈ Λ) →
        P {ω | ¬ CountAt (Λ.attach.filter fun x => ∃ t : ℕ, t ≤ cp.kStar ∧ x.1 = x₀ + ((t : ℤ) * σ) • Pi.single 1 1)
            (H ω)} ≤
          ENNReal.ofReal (J ^ (-cp.D₁)))

end QD.Levelcount
