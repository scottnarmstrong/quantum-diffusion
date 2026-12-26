module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Scalar

/-!
# Lemma 14.9 (bounds in every orbital direction)

Count parameters §14.1, §14.2.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexOrder

namespace QD.M9Directions

/-- **Lemma 14.9**.

Clause map (paper clause; Lean form; difference and reason):

* Prefix: interval, `c_*`, structural parameters through `C_emp` as in `QD.Induction.Stmt`.
* "with the count parameters of Section 14.2": `k_* = 3`, `0 < ν_* ≤ γ/500`, `N_*` as in
  Proposition 14.1 (`∃ NStar : ℕ → ℕ` after the structural parameters, `NStar 3 ≤ cp.NStar`), "`c_rad` sufficiently small for Lemma
  14.9" (`∃ cRad₀ : ℕ → ℝ`, a threshold depending on `N_*`, `cp.cRad ≤ cRad₀ cp.NStar`; the proof counts
  `C_{N_*}(1 + a)^{3N_*}` regions of `C_{N_*}(1 + a)` sites), and `cp.Admissible` (`3c_box C_cnt < c_rad`, `C_cnt > 10(1 + D₁)`).
  `D₁` is `D1count` (V3). The other conditions of `QD.M9.RunConfidences` relate `D₁` to `D_raw`; they are not needed here.
* "Suppose Theorem 3.3 holds below `j ≥ 1`": `1 ≤ j`, `QD.InductionHypothesis … j`, with `∀ C_G`, `∃ D₀min ∀ D₀ ≥ D₀min`,
  `∀ C_𝖺 C_𝖾` before the count parameters (as in `M9CountstepClaim`, which the proof applies).
* "outside probability `8J^{240-D₁} + 72J^{480-cM}`": `∃ c > 0` after the count parameters,
  then `∃ M₀ ∀ M ≥ M₀` (implicit "for large `M`", from Proposition 14.1 and Proposition 9.2), `J = J_j`.
* "On a prescribed cube of side `⌈J^{80}⌉`": a deterministic `Λ` with `QD.IsCubeOfSide Λ ⌈J^{80}⌉₊`; `E ∈ I_j`
  (the data of §14.1); `G⁰ = QD.scalarResolvent J E H^Λ_{s_J}` ((14.2)).
* "the following estimates hold for every site `x`": one event for all sites (the proof's union bound over the `J^{240}` sites,
  "`8J^{240}(J^{-D₁} + J^{-cM}) + 64J^{480-cM}`"): `max_y ‖G⁰_{xy}‖ ≤ J^γ` as `∀ y, ‖G⁰_{xy}‖ ≤ J^γ`, and
  `(Im G⁰)_{xx} ⪰ J^{-γ} Id` as `PosSemidef ((Im G⁰)_{xx} - J^{-γ} • 1)`, `γ = γ₁/10⁵` (`QD.M9.Params.γ`).

Not vacuous: as `QD.M9CountstepClaim.Stmt`, with `k_* = 3`.

Uses: Lemma 14.20 (Step 1: "Take the events of Lemma 14.9 and Lemma 14.16 for the at most `n³` subcubes"),
Lemma 14.16/Lemma 14.17 (bounds on the inverse at every site). Words of the proof: `u = γ log J/500`; candidates and local
regions (cubes of side five); Proposition 9.2 ((9.5), (9.6)) at `z_*` with `b₀ = ν_* log J`, `b = u`; counting
regions; `M9CountstepClaim` with `k_* = 3`. -/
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
  ∃ (NStar : ℕ → ℕ) (cRad₀ : ℕ → ℝ), (∀ N : ℕ, 0 < cRad₀ N) ∧
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ,
  ∀ cp : M9.CountParams, cp.Admissible → cp.kStar = 3 → cp.νStar ≤ p.γ / 500 → NStar 3 ≤ cp.NStar →
    cp.cRad ≤ cRad₀ cp.NStar →
  ∃ cdir : ℝ, 0 < cdir ∧
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ j : ℕ, 1 ≤ j →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
    let J := lengthJ M p.B j
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ ⌈J ^ (80 : ℝ)⌉₊ →
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
    P {ω | ¬ ∀ x : Λ,
        let G₀ := scalarResolvent J E (hermitianBM (walkMatrix c Λ) W (timeOf J).toNNReal ω)
        (∀ y : Λ, matOpNorm (block G₀ x y) ≤ J ^ p.γ) ∧
        Matrix.PosSemidef (block (matImPart G₀) x x - ((J ^ (-p.γ) : ℝ) : ℂ) • 1)} ≤
      ENNReal.ofReal (8 * J ^ (240 - cp.D₁) + 72 * J ^ (480 - cdir * M))

end QD.M9Directions
