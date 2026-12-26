module

public import QD.Defs.M9.Parameters
public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Lengths
public import UnboundedSpectral.Defs.Calculus

/-!
# Claim `BoundaryAsClaim` (proof of Proposition 15.2, the probability-one event of the boundary values):
the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal

namespace QD.BoundaryAsClaim

/-- **Claim `BoundaryAsClaim`**, proof of Proposition 15.2 ("Applying this bound starting at every later level gives the
uniform Cauchy criterion as `η ↓ 0`. Thus (15.10) holds also at zero, and each limiting block is continuous in `E`. By
Borel–Cantelli, almost surely for each `x` the events `Ω_j(x)` hold for all sufficiently large `j`. We intersect over the
countably many `x`. The first such level may depend on `x`."), with (15.10) and `Ω_j(x)`.

Clause map (paper clause; Lean form; difference and reason):

* Setting of Proposition 15.2 (`QD.PBoundary`): `c_*`, `I' = [a,b]`, the L1 prefix of Theorem 3.3, the realization `H =
  latticeBM cf W 1`. Constants: the `C` of (15.6), (15.10) (`∃ C` after the L1 prefix); "one fixed summable choice of
  the failure probabilities" (proof of Proposition 3.4): `∃ M₀, ∀ M ≥ M₀` (no `D` remains).
* "almost surely": `∀ᵐ ω`, for every Borel calculus `Φ` of the closure of `hamOp (H ω)`.
* "the uniform Cauchy criterion … each limiting block is continuous in `E`": for all sites `x, y` there is `B_xy : ℝ → M×M`
  continuous on `I'` with `G_xy(E+iη) → B_xy(E)` uniformly on `I'` as `η ↓ 0` (`TendstoUniformlyOn`); so `B_xy(E)` is the boundary
  block `G_xy(E+i0)` (`QD.IsBoundaryBlock`) for every `E ∈ I'`.
* "almost surely for each `x` the events `Ω_j(x)` hold for all sufficiently large `j`": `∀ x, ∀ᶠ j in atTop`, `QD.StripBounds Φ I'
  B ν₀ C J_j x`; and (15.10) at `J_j` for those `j` ("Thus (15.10) holds also at zero"): for `E ∈ I'`, `x' ∈ 𝒜_J(x)`, `y`,
  `0 < η ≤ η_J`, both orientations, `‖G_yx'(E+iη) - G_yx'(E+iη_J)‖ ≤ CJ^{-1/4}`, and the same for the boundary blocks. ((15.10)
  holds on `⋂_{k≥j} Ω_k(x)`, which holds for all large `j`.)

Satisfiable: as for `QD.PBoundary`.

Uses: Lemma 15.6 ("the event on which all blocks converge uniformly on `I'`"), Proposition 3.4 (ii)
(limits uniform in `E ∈ I`), Proposition 15.3 (`Ω_k(0)` for `k ≥ j`, (15.8), (15.7),
(15.10) at `J` and `J^B`), Proposition 1.1, Proposition 19.4.

Words of the paper's justification: (15.10) from every later level; uniform Cauchy criterion; Borel–Cantelli; countable
intersection over `x`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let ν₀ := p.ν₀
  let B := p.B
  ∃ C : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
      let G : ℝ → ℝ → Site → Site → Matrix (Fin M) (Fin M) ℂ :=
        fun E η u v => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) u v
      (∀ x y : Site, ∃ Bf : ℝ → Matrix (Fin M) (Fin M) ℂ, ContinuousOn Bf (Set.Icc a b) ∧
        TendstoUniformlyOn (fun η E => G E η x y) Bf (𝓝[>] 0) (Set.Icc a b)) ∧
      ∀ x : Site, ∀ᶠ j in atTop,
        let J := lengthJ M B j
        StripBounds Φ (Set.Icc a b) B ν₀ C J x ∧
        ∀ E ∈ Set.Icc a b, ∀ x' ∈ boxAround x (J ^ (120 : ℝ)), ∀ y : Site,
          (∀ η : ℝ, 0 < η → η ≤ etaOf J →
            matOpNorm (G E η y x' - G E (etaOf J) y x') ≤ C * J ^ (-(1 / 4 : ℝ)) ∧
            matOpNorm (G E η x' y - G E (etaOf J) x' y) ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
          (∀ Bc, IsBoundaryBlock Φ E y x' Bc → matOpNorm (Bc - G E (etaOf J) y x') ≤ C * J ^ (-(1 / 4 : ℝ))) ∧
          (∀ Br, IsBoundaryBlock Φ E x' y Br → matOpNorm (Br - G E (etaOf J) x' y) ≤ C * J ^ (-(1 / 4 : ℝ)))

end QD.BoundaryAsClaim
