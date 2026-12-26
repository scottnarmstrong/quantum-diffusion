module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M5.Linear
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# The spectral count: setup, lengths, parameters, the initial estimate, the box estimate, orders, corrections (§13.1–13.3)

Source: §13 (the compressions `[Im G₁(E+iη)]_{𝒜𝒜}`) (setup, (13.1), `s₀`, `s_fin`,
`R`, (13.2)), Definition 13.1, Proposition 13.2 ((13.3)), §13.2 (the comparison path and the
correction times) ((13.10), `q_max`).

The resolvent at time one `G₁(z) = (H^Λ_1 - z)⁻¹` ((2.2) at `s = 1`, where `τ = 0` and the trace field drops out) is C2's
`QD.matResolvent`. A matrix `Y` on the orbitals of a set `A` of sites of `Λ` (such as `Y` of (13.3) and (13.5)) is written
as an orbital matrix on `Λ` with `P_A Y P_A = Y` (`QD.orbProjSet`); the order `0 ⪯ Y ⪯ K [Z]_{AA}` of the compressions is then
`0 ⪯ Y ⪯ K P_A Z P_A`, and `Y_{xx}` is `QD.block Y x x` for `x ∈ A`.
-/

@[expose] public section

open scoped Matrix ENNReal ComplexConjugate ComplexOrder

namespace QD.M8

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Setup (§13.1) -/

/-- The setup of §13.1: `2 ≤ b₁ ≤ b₂`, `c_box > 0`, `Θ ≥ M^{0.9}` and `Θ^{b₁} ≤ ℓ ≤ Θ^{b₂}`. -/
def IsSetup (M : ℕ) (b₁ b₂ cbox Θ ℓ : ℝ) : Prop :=
  2 ≤ b₁ ∧ b₁ ≤ b₂ ∧ 0 < cbox ∧ (M : ℝ) ^ (0.9 : ℝ) ≤ Θ ∧ Θ ^ b₁ ≤ ℓ ∧ ℓ ≤ Θ ^ b₂

/-- The side length `n = ⌈ℓ^{100}⌉` of the cube `Λ` (§13.1). -/
noncomputable def sideLength (ℓ : ℝ) : ℕ :=
  ⌈ℓ ^ (100 : ℝ)⌉₊

/-- The cell side `k = ⌊Θ^{1/4}⌋` (§13.1). -/
noncomputable def cellSide (Θ : ℝ) : ℕ :=
  ⌊Θ ^ (1 / 4 : ℝ)⌋₊

/-- The first case of (13.1), `M ≤ Θ^{10^{-25}}` (§13.1). -/
abbrev IsSmallOrbitalCase (M : ℕ) (Θ : ℝ) : Prop :=
  (M : ℝ) ≤ Θ ^ ((10 : ℝ) ^ (-25 : ℤ))

/-- The initial length `ℓ_in` of (13.1) (§13.1): `Θ^{10^{-9}}` if `M ≤ Θ^{10^{-25}}`, `M^{10^{-9}}` otherwise. -/
noncomputable def ellIn (M : ℕ) (Θ : ℝ) : ℝ :=
  if IsSmallOrbitalCase M Θ then Θ ^ ((10 : ℝ) ^ (-9 : ℤ)) else (M : ℝ) ^ ((10 : ℝ) ^ (-9 : ℤ))

/-- The side length `n_obs` of the observation cube of (13.1) (§13.1): `k ⌊Θ^{1.05}/k⌋` if
`M ≤ Θ^{10^{-25}}`, `⌊c_box Θ / log(eM)⌋` otherwise. Statements assert `k ≥ 1` in the first case (Lean's `x / 0 = 0`). -/
noncomputable def nObs (M : ℕ) (Θ cbox : ℝ) : ℕ :=
  if IsSmallOrbitalCase M Θ then cellSide Θ * ⌊Θ ^ (1.05 : ℝ) / (cellSide Θ : ℝ)⌋₊
  else ⌊cbox * Θ / Real.log (Real.exp 1 * M)⌋₊

/-- The starting time `s₀ = 1 - ℓ_in^{-2}` (§13.1). -/
noncomputable def startTime (ℓin : ℝ) : ℝ :=
  1 - ℓin ^ (-2 : ℝ)

/-- The final time `s_fin = 1 - ℓ^{-2}` (§13.1). -/
noncomputable def finTime (ℓ : ℝ) : ℝ :=
  1 - ℓ ^ (-2 : ℝ)

/-- `R = ℓ_in^{10^{-16}}` (§13.1). -/
noncomputable def radius (ℓin : ℝ) : ℝ :=
  ℓin ^ ((10 : ℝ) ^ (-16 : ℤ))

/-- The heights `η_j = 2^j ℓ^{-2}` (§13.1, (13.2)). -/
noncomputable def eta (ℓ : ℝ) (j : ℕ) : ℝ :=
  2 ^ j * ℓ ^ (-2 : ℝ)

/-- The spectral parameters `z_j = √(s_fin) E + i η_j` (§13.1, (13.2)). -/
noncomputable def param (E ℓ : ℝ) (j : ℕ) : ℂ :=
  ((Real.sqrt (finTime ℓ) * E : ℝ) : ℂ) + Complex.I * (eta ℓ j : ℂ)

/-- `j_fin = min{j ≥ 0 : η_j ≥ ℓ_in^{-10}}` (§13.1). The set is nonempty for `ℓ > 0` (then `η_j → ∞`); statements assert
`ℓ > 0` (Lean's `sInf ∅ = 0`). -/
noncomputable def jFin (ℓ ℓin : ℝ) : ℕ :=
  sInf {j : ℕ | ℓin ^ (-10 : ℝ) ≤ eta ℓ j}

/-! ### Definition 13.1 -/

/-- The clauses of Definition 13.1 at one parameter `z = z_j`, for the input `H₀ = H^Λ_{s₀}`, a trace field `g` and its
shifted resolvent `G = G_{s₀}(z)` at `s₀`:
(i) `‖H₀‖ ≤ R` (stated once in the definition, repeated harmlessly here through `QD.CrudeBoundsCore`), `R⁻¹ ⪯ Im G_{xx} ⪯ R` and
`‖G_{xy}‖ ≤ R p_{ℓ_in}(x, y)` with `p_{ℓ_in}` of order `q_in` (`QD.profile`, the profile of (10.1));
(ii) the distance to the reference of the conjugate pair `(z, z̄)` ((5.28) on the prescribed grid, averaging matrix `𝒬`),
that of the repeated pair `(z, z)` (equal signs: `(τ + η)‖X⁺⁺ - K⁺⁺‖`) and the root mean square of `g - msc(z)` on `Λ_obs` are at
most `μ₀`;
(iii) the three normalized pure displacement errors (§3.1, `QD.displacementError`) are at most `1/4`.
The lower parameter `z̄` uses `G(z̄) = G(z)ᴴ` and `g(z̄) = conj g(z)`. -/
def InitialClauses (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (z : ℂ)
    (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ) : Prop :=
  let s₀ := startTime ℓin
  let G := shiftedResolvent H₀ S s₀ z g
  CrudeBoundsCore Cpr qin ℓin (radius ℓin) H₀ G ∧
    distFromWalk S 𝒬 s₀ z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x)) (twoRes G Gᴴ) ≤
      ENNReal.ofReal μ₀ ∧
    distSame (1 - s₀) z.im (twoRes G G) (walkKernel S s₀ (scStieltjes z) (scStieltjes z)) ≤ μ₀ ∧
    rmsDeviation Λobs g (scStieltjes z) ≤ μ₀ ∧
    ∀ i : Fin 3, displacementError (1 - s₀) z.im i (twoRes G Gᴴ)
      (walkKernel S s₀ (scStieltjes z) (scStieltjes (conj z))) ≤ 1 / 4

/-- Definition 13.1 (13.1 ), the initial estimate for the count with order `q_in` and error `μ₀`:
`‖H^Λ_{s₀}‖ ≤ R`, and at `s₀` for every `z_j` (`0 ≤ j ≤ j_fin`) the upper solution `g` (`QD.IsUpperSolution`; unique by
Proposition 5.1) satisfies `QD.M8.InitialClauses`. `S` is the walk on `Λ` (`QD.walkMatrix c Λ`), `𝒬` the averaging matrix of
the
prescribed grid (cells of sides at most `C ℓ_in`), `H₀ = H^Λ_{s₀}`. -/
def InitialEstimate (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (Cpr qin μ₀ E ℓ ℓin : ℝ) (Λobs : Finset (Fin 3 → ℤ))
    (H₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  matOpNorm H₀ ≤ radius ℓin ∧
    ∀ j ≤ jFin ℓ ℓin, ∃ g : Λ → ℂ, IsUpperSolution H₀ S (startTime ℓin) (param E ℓ j) g ∧
      InitialClauses S 𝒬 Cpr qin μ₀ ℓin Λobs (param E ℓ j) H₀ g

/-! ### The box estimate (13.3) (Proposition 13.2) -/

/-- The bounds (13.3) of Proposition 13.2 on a matrix `Y` on the orbitals of `Λ_obs` (written on the
orbitals of `Λ` with `P_{Λ_obs} Y P_{Λ_obs} = Y`), for the time-one matrix `H = H^Λ_1`, with the constants `c, C` of the statement:
`0 ⪯ Y ⪯ ℓ_in [Im G₁(E + iℓ^{-2})]_{Λ_obs Λ_obs}`, `Tr Y ≥ c M n_obs³`, `∑_{x ∈ Λ_obs} (Tr Y_{xx})² ≤ C M² n_obs³` and
`Tr Y² ≤ ℓ_in^{100} M n_obs⁵`. Traces of the positive semidefinite `Y` and of its blocks are real; their real parts are used.
`G₁` is `QD.matResolvent` (statements assert `H` Hermitian, so that it is the inverse). -/
def BoxBounds (c C E ℓ ℓin : ℝ) (nobs : ℕ) (Λobs : Finset (Fin 3 → ℤ)) (H Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  orbProjSet M Λobs * Y * orbProjSet M Λobs = Y ∧ Y.PosSemidef ∧
    ((ℓin : ℂ) • (orbProjSet M Λobs *
        matImPart (matResolvent H ((E : ℂ) + Complex.I * ((ℓ ^ (-2 : ℝ) : ℝ) : ℂ))) * orbProjSet M Λobs) - Y).PosSemidef ∧
    c * M * (nobs : ℝ) ^ 3 ≤ (Y.trace).re ∧
    ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Λobs), ((block Y x x).trace.re) ^ 2 ≤ C * (M : ℝ) ^ 2 * (nobs : ℝ) ^ 3 ∧
    ((Y * Y).trace).re ≤ ℓin ^ (100 : ℝ) * M * (nobs : ℝ) ^ 5

/-- The further bound of Proposition 13.2 in the second case of (13.1): `max_{x ∈ Λ_obs} ‖Y_{xx}‖ ≤ C`. -/
def BoxDiagBound (C : ℝ) (Λobs : Finset (Fin 3 → ℤ)) (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x : Λ, x.1 ∈ Λobs → matOpNorm (block Y x x) ≤ C

/-! ### Orders (§13.2) -/

/-- The orders of (13.10) (§13.2): `Θ + ℓ² + n³ + M² ≤ ℓ_in^{C_vol}`, `q_pol ≥ 2·10⁵ C_vol`,
`10^{-8} q_* > 10^{10} C_vol` and `q_in > 10^{13}(q_* + 1)`. -/
def Orders (M : ℕ) (Θ ℓ ℓin : ℝ) (n : ℕ) (Cvol : ℝ) (qpol qStar qin : ℕ) : Prop :=
  Θ + ℓ ^ 2 + (n : ℝ) ^ 3 + (M : ℝ) ^ 2 ≤ ℓin ^ Cvol ∧ 2 * (10 : ℝ) ^ (5 : ℕ) * Cvol ≤ qpol ∧
    (10 : ℝ) ^ (10 : ℕ) * Cvol < (10 : ℝ) ^ (-8 : ℤ) * qStar ∧ (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < qin

/-- The top order `q_max = q_* + 3m` with `m` corrections remaining (§13.2). An order is retained if it is at most
`q_max - 3` (§13.3). -/
def qMax (qStar m : ℕ) : ℕ :=
  qStar + 3 * m

/-! ### Corrections and the comparison path (§13.2) -/

/-- The correction times (§13.2): the first is `s₀`; the others are the times at which `h̃ = τ^{-1/2}` doubles successively
from `ℓ_in` while staying below `ℓ`, i.e. `1 - (2^i ℓ_in)^{-2}` for `i ≥ 1` with `2^i ℓ_in < ℓ`; and `s_fin` once. -/
def IsCorrectionTime (ℓ ℓin s : ℝ) : Prop :=
  s = startTime ℓin ∨ (∃ i : ℕ, 1 ≤ i ∧ 2 ^ i * ℓin < ℓ ∧ s = 1 - (2 ^ i * ℓin) ^ (-2 : ℝ)) ∨ s = finTime ℓ

/-- The integral `∫_a^b Ḣ_u du` of the drift `Ḣ` of (13.8) over the interval between two consecutive correction times
(§13.2 "let `Y'` be the integral of `Ḣ` since the preceding time, starting at zero for the first integral"), entrywise.
Statements assert that `Ḣ` is integrable. -/
noncomputable def driftIncrement (Hdot : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (a b : ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Matrix.of fun p q => ∫ u in a..b, Hdot u p q

/-- The comparison path `H'_s = Ĥ^Λ_s + ∑_{s' ≤ s} Ỹ'_{s'}` (§13.2), the sum over the correction times `s' ≤ s`, with the
inserted matrices `Ỹ'`. The correction times form a finite set for `ℓ_in > 0`; statements assert `ℓ_in ≥ 1` (Lean's finite sum
`∑ᶠ` is `0` on an infinite support). -/
noncomputable def comparisonPath (ℓ ℓin : ℝ) (Hhat Ytilde : ℝ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (s : ℝ) :
    Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
  Hhat s + ∑ᶠ (s' : ℝ) (_ : IsCorrectionTime ℓ ℓin s' ∧ s' ≤ s), Ytilde s'

end QD.M8
