module

public import QD.Defs.M9.Parameters
public import QD.Defs.M10.Coupling
public import QD.Defs.M10.Strip
public import QD.Defs.Setting.Boundary
public import QD.Defs.Setting.Lengths
public import UnboundedSpectral.Defs.Calculus

/-!
# Proposition 15.3 (Positivity and moments): the exact statement
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped NNReal ENNReal ComplexOrder

namespace QD.PPositivity

/-- **Proposition 15.3**, with (1.8) of Proposition 1.1
(Proposition 3.4, §3.3).

Clause map (paper clause; Lean form; difference and reason):

* "In the setting of Proposition 15.2": `c_*`, `I' = [a,b]`, `I = [a',b']` in its interior, the realization `H = latticeBM
  cf W 1`, the structural parameters; only `B` occurs (in `J_j`): Theorem 3.3 prefix restricted to the L1 block
  (`p.B`) (reading of `QD.M10Finite`). Order: `∃M_0 ∀M≥M_0: a.s. ∀x ∀E∈I; a.s. ∀j large`.
* "almost surely every site `x` satisfies `[Im G]_xx(E+i0) ≻ 0` for all `E ∈ I`": `∀ᵐ ω`, every calculus `Φ`, `∀ x, ∀ E ∈ I`, the
  boundary block `G_xx(E+i0)` exists (added: the paper's `[Im G]_xx(E+i0)` presupposes it) and `matImPart` of every boundary block
  is positive definite.
* "Almost surely, for all sufficiently large `j` and all `E ∈ I`, the kernel `Im G(E+i0)` is positive definite on every family of
  `⌊J_j^{10}⌋` sites in the box of radius `J_j^{120}` about `0` with mutual distances at least `J_j^{100}`": `∀ᶠ j in atTop`, for
  every `S : Finset Site` with `card S = ⌊J^{10}⌋`, `S ⊆ 𝒜_J(0)` and distinct sites at `|·|_∞`-distance `≥ J^{100}`, the matrix of
  the boundary blocks exists (`QD.IsImBoundaryMatrix`, added as above) and every such matrix is positive definite.
* "For `m ≥ 1`, with the confidence and threshold chosen for `m`, both bounds of (1.8) hold conditionally on `c`, with
  constants uniform over the fields satisfying (C3)": `∃ C'` (the trace constant, independent of `m`: proof of Proposition 15.3
  "leaves the
  constant in this trace estimate independent of `m`"), then `∀ m ≥ 1, ∃ M₀ C_m, ∀ M ≥ M₀`, all fields, all sites `x`:
  - first line: `𝔼[sup_{E∈I, 0<η≤exp(-12M^{0.9})} (‖G_xx(E+iη)‖ + ‖(Im G_xx(E+iη))^{-1}‖)^m] ≤ C_m`. **Reading:** the supremum is
    over `0 < η`; at `η = 0` the paper's quantities are the limits, which exist and have `Im G_xx(E+i0) ≻ 0` almost surely (first
    clause), so the suprema agree. The sup is in `ℝ≥0∞` (no junk value) and the expectation is a lower Lebesgue integral, with
    `AEMeasurable` added as a conclusion so that it is the true expectation. `Im G_xx(E+iη) ≻ 0` for `η > 0` (Ward), so the matrix
    inverse is the true one.
  - second line: `𝔼[sup_{E∈I} |M^{-1} Tr G_xx(E+i0) - m_sc(E+i0)|] ≤ C'M^{-0.46}` with `m_sc(E+i0) = QD.mscBoundary E`, for every
    measurable-or-not selection `Φ_ω` of the calculus and `B_ω(E)` of the boundary blocks (almost surely they exist and are
    unique). The random calculus is a function `Φ : Ω → …` with `IsBorelCalculus` almost surely (unique where it exists, so the
    integrand does not depend on the selection off a null set).

Satisfiable: as for `QD.PBoundary`.

Uses: Proposition 3.4 (iii) (`⌊J^{10}⌋` sites on a grid of spacing `⌈J^{100}⌉` in `𝒜_J(0)`, any `k ≤ ⌊J^{10}⌋` of
them by compression, and `k = 1` at every site), Proposition 1.1 (integrating over the law of `c`), Lemma 17.5,
Lemma 20.3, Proposition 21.1, Proposition 20.1.

Words of the paper's proof: probability-one event of Proposition 15.2; Lemma 15.6; `Ω_k(0)` for `k ≥ j`; (15.8),
(15.10), `B > 100`; Schur test; `D > 30B max{m,2} + 100` in Lemma 15.5; last failing level; Ward identity and
Cauchy–Schwarz; moments of the blocks from Proposition 15.1; (15.9). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a a' b' b : ℝ, -2 < a → a < a' → a' ≤ b' → b' < b → b < 2 →
  -- L1 (Theorem 3.3 prefix)
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  let B := p.B
  -- positivity, almost surely
  (∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
      ∀ᵐ ω ∂P, ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure Φ →
        (∀ x : Site, ∀ E ∈ Set.Icc a' b', (∃ Bxx, IsBoundaryBlock Φ E x x Bxx) ∧
          ∀ Bxx, IsBoundaryBlock Φ E x x Bxx → (matImPart Bxx).PosDef) ∧
        ∀ᶠ j in atTop,
          let J := lengthJ M B j
          ∀ E ∈ Set.Icc a' b', ∀ S : Finset Site, S.card = ⌊J ^ (10 : ℝ)⌋₊ →
            (∀ x ∈ S, (supDist x 0 : ℝ) ≤ J ^ (120 : ℝ)) →
            (∀ x ∈ S, ∀ y ∈ S, x ≠ y → J ^ (100 : ℝ) ≤ (supDist x y : ℝ)) →
            (∃ A, IsImBoundaryMatrix Φ E S A) ∧ ∀ A, IsImBoundaryMatrix Φ E S A → A.PosDef) ∧
  -- the moments (1.8)
  ∃ C' : ℝ, ∀ m : ℕ, 1 ≤ m → ∃ (M₀ : ℕ) (Cm : ℝ), ∀ M : ℕ, M₀ ≤ M →
    ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M,
      (∀ᵐ ω ∂P, IsBorelCalculus (hamOp (latticeBM cf W 1 ω)).closure (Φ ω)) →
    ∀ x : Site,
      let F : Ω → ℝ≥0∞ := fun ω =>
        ⨆ E ∈ Set.Icc a' b', ⨆ η ∈ Set.Ioc (0 : ℝ) (Real.exp (-(12 * (M : ℝ) ^ (0.9 : ℝ)))),
          ENNReal.ofReal (matOpNorm (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x x) +
            matOpNorm (matImPart (latticeResolventBlock (Φ ω) ((E : ℂ) + (η : ℂ) * Complex.I) x x))⁻¹)
      (AEMeasurable F P ∧ ∫⁻ ω, F ω ^ m ∂P ≤ ENNReal.ofReal Cm) ∧
      ∀ Bf : Ω → ℝ → Matrix (Fin M) (Fin M) ℂ,
        (∀ᵐ ω ∂P, ∀ E ∈ Set.Icc a' b', IsBoundaryBlock (Φ ω) E x x (Bf ω E)) →
        let F₂ : Ω → ℝ≥0∞ := fun ω =>
          ⨆ E ∈ Set.Icc a' b', ENNReal.ofReal ‖(M : ℂ)⁻¹ * (Bf ω E).trace - mscBoundary E‖
        AEMeasurable F₂ P ∧ ∫⁻ ω, F₂ ω ∂P ≤ ENNReal.ofReal (C' * (M : ℝ) ^ (-(0.46 : ℝ)))

end QD.PPositivity
