module

public import QD.Defs.Setting.Inputs
public import QD.Defs.M2.Ito
public import QD.Defs.M4.Bounds

/-!
# The continuation estimate: final times, continuation errors, orders, stopping bounds, radii, root directions (§11)

Source: (`s_fin`), §11.1 (the continuation error from `s_a`) 
((11.5)), §11.2 ((11.7)) ((11.8)) ((11.10),
`𝒜(x,x')`), Lemma 11.3 ((11.11)).

Objects of §11 that §§5–6 already define are imported, not redefined: the continuation `𝒴` ((11.1) restates
(5.20): `QD.continuation`), `C_τ`, `C°_τ` ((11.2) restates (5.26): `QD.centredC`, `QD.centredCirc`), `𝓕`,
`𝒞` ((11.3) restates (5.32): `QD.transfer`, `QD.comparisonC`), `𝒰` ((11.4) is the minimum
(5.46) with `Ψ = TᵗT`: `QD.formU`), the relative error `e(s)` (`QD.relError`, `QD.realC`/`QD.realU`), the
distances (`QD.distOpp`, `QD.distSame`, `QD.distFromWalk`), the roots and their walk parts `S_r` (`QD.Root`, `QD.rootMatrix`), the
noise coefficients `N_ι` (`QD.pairNoise`).

All formulas are literal and total; the conditions under which they are the paper's objects are in each docstring.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.M7

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Times -/

/-- The final time of the continuation (§11): `s_fin = 1 - n^{-2}` at a real parameter (`η = 0`) and `s_fin = 1` for
`n^{-2} ≤ η ≤ J^{-10}`. Statements assert `η = 0` or `n^{-2} ≤ η ≤ J^{-10}` (the two cases of the paper). -/
noncomputable def finalTime (n : ℕ) (η : ℝ) : ℝ :=
  if η = 0 then 1 - (n : ℝ) ^ (-2 : ℝ) else 1

/-! ### Continuation errors (§11.1) -/

/-- The continuation error from `s_a` at the time `s ≥ s_a`, for opposite signs (§11.1): the distance `dist_τ`
((5.28), `τ = 1 - s`) between the data `(v, X)` at `s` and the continuation to `s` of the data `(v_a, X_a)` at `s_a`,
which keeps `v_a` and replaces `X_a` by `(1 - (s - s_a) X_a S)⁻¹ X_a` ((5.20)). `Δ`, `v_*` are those of the pair.
Statements assert that the continuation inverse exists (`IsUnit (1 - (s - s_a) X_a S)`). -/
noncomputable def contErrorOpp (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s sa : ℝ) (Δ vStar : ℂ) (v : Λ → ℂ)
    (X : Matrix Λ Λ ℂ) (va : Λ → ℂ) (Xa : Matrix Λ Λ ℂ) : ℝ≥0∞ :=
  distOpp S 𝒬 (1 - s) Δ vStar v X va (continuation S (s - sa) Xa)

/-- The continuation error from `s_a` at the time `s ≥ s_a`, for equal signs at the height `η` (§11.1, §5.5):
`(τ + η) ‖X - 𝒴‖` with `τ = 1 - s` and `𝒴` the continuation of `X_a` from `s_a` to `s`. Statements assert that the continuation
inverse exists. -/
noncomputable def contErrorSame (S : Matrix Λ Λ ℝ) (s sa η : ℝ) (X Xa : Matrix Λ Λ ℂ) : ℝ :=
  distSame (1 - s) η X (continuation S (s - sa) Xa)

/-- At a real parameter (`Δ = 0`), the further differences of two data `(v, X)`, `(v', X')` at the same time and grid
(§11.1 "the relative norm `‖·‖_τ` of the difference of `𝒞` and the operator norms of the differences of `T` and `𝓕`";
Proposition 11.5): `‖[𝒞_τ]‖_τ + ‖[T]‖ + ‖[𝓕_τ]‖`, with `T = 1 + diag(v/v_* - 𝟙)𝒬` (the transform at `Δ = 0`), `𝓕_τ` the
transfer
matrix ((5.32)), `𝒞_τ = Tᵗ𝓕_τT` and `‖·‖_τ` the relative norm of `ℰ_τ` (`a = 0`). Statements assert that both
transfers are defined (`IsUnit (1 + τX(1 - S))`, likewise for `X'`) and `v_* ≠ 0`. -/
noncomputable def realDataDiff (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (τ : ℝ) (vStar : ℂ) (v : Λ → ℂ) (X : Matrix Λ Λ ℂ)
    (v' : Λ → ℂ) (X' : Matrix Λ Λ ℂ) : ℝ≥0∞ :=
  relNorm (energyForm S τ 0)
      (comparisonC (transformT 𝒬 τ 0 vStar v) (transfer S τ X) -
        comparisonC (transformT 𝒬 τ 0 vStar v') (transfer S τ X')) +
    ENNReal.ofReal (matOpNorm (transformT 𝒬 τ 0 vStar v - transformT 𝒬 τ 0 vStar v')) +
    ENNReal.ofReal (matOpNorm (transfer S τ X - transfer S τ X'))

/-- The continuation error from `s_a` at a real parameter (§11.1): the distance of `QD.M7.contErrorOpp` (at `Δ = 0`)
plus the further differences `QD.M7.realDataDiff` at `τ = 1 - s` between the data at `s` and the continuation of the data at
`s_a`. Statements assert the side conditions of both summands. -/
noncomputable def contErrorReal (S : Matrix Λ Λ ℝ) (𝒬 : Matrix Λ Λ ℂ) (s sa : ℝ) (vStar : ℂ) (v : Λ → ℂ)
    (X : Matrix Λ Λ ℂ) (va : Λ → ℂ) (Xa : Matrix Λ Λ ℂ) : ℝ≥0∞ :=
  contErrorOpp S 𝒬 s sa 0 vStar v X va Xa + realDataDiff S 𝒬 (1 - s) vStar v X va (continuation S (s - sa) Xa)

/-! ### Orders and bounds -/

/-- The constraints (11.5) (§11.1) on the base order `q_*`, the constant `C_d`, the input order `q₀`
and `c_w`: `10^{-6} q_* > 10^8`, `C_d ≥ 100`, `q₀ > 10^{13}(q_* + 1)`, `0 < c_w ≤ C_d^{-4}`. The order of choice
(`C_emp → C_w → C_cor = 1 → ε₂ → q_pol = 10^9 → q_* → C_d → q₀, c_w → μ₀`)   is that of Definition 10.2. -/
def ContinuationOrders (qStar : ℕ) (Cd : ℝ) (q₀ : ℕ) (cw : ℝ) : Prop :=
  (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar ∧ 100 ≤ Cd ∧ (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ ∧ 0 < cw ∧
    cw ≤ Cd ^ (-4 : ℤ)

/-- The two path bounds (11.7) (§11.2): `‖H‖ ≤ R²` and `‖H - ∑ₓ PₓHPₓ‖ ≤ R²` (operator norms on the orbital
space of `Λ`). The second is §8's (8.4) (`QD.M4.OffDiagonalBound`). -/
def PathNormBound (R : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  matOpNorm H ≤ R ^ 2 ∧ QD.M4.OffDiagonalBound R H

/-- The block change bound of the common stop (§11.2; also item (i) of the stopping rule of §13, §13.2): every
block of `G` differs from that of the reference `G₀` by at most `ε` in operator norm, `‖(G - G₀)_{xy}‖ ≤ ε` for all sites. In §11
`G₀ = G_{s_J}` and `ε = J^{-1/4}`; in §13 `G₀` is the initial value `G_{s₀}` and `ε = ℓ_in^{-0.01}`. -/
def BlockChangeBound (ε : ℝ) (G₀ G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ∀ x y : Λ, matOpNorm (block (G - G₀) x y) ≤ ε

/-- The bound (11.8) (§11.2): `h^{-2}‖X⁺ - K⁺‖ + h^{-2}‖X⁺⁺ - K⁺⁺‖ ≤ ε₂`, for the conjugate pair
`X⁺ = X_s(z, z̄)` and the repeated upper pair `X⁺⁺ = X_s(z, z)` of one upper parameter, with their walk references `K⁺`, `K⁺⁺`
(`QD.walkKernel`) and `h = (τ + η)^{-1/2}` (`QD.heightLength`). -/
def ContinuationSmall (ε₂ h : ℝ) (Xp Kp Xpp Kpp : Matrix Λ Λ ℂ) : Prop :=
  h ^ (-2 : ℝ) * matOpNorm (Xp - Kp) + h ^ (-2 : ℝ) * matOpNorm (Xpp - Kpp) ≤ ε₂

/-! ### Localization on a doubling interval -/

/-- The first localization radius `n' = h₀^{1 + 10^{-6}}` on a doubling interval beginning at length `h₀`
(Lemma 11.3, (11.11)). -/
noncomputable def radiusNear (h₀ : ℝ) : ℝ :=
  h₀ ^ ((1 : ℝ) + (10 : ℝ) ^ (-6 : ℤ))

/-- The second localization radius `n'' = h₀^7` (Lemma 11.3, (11.11)). -/
noncomputable def radiusFar (h₀ : ℝ) : ℝ :=
  h₀ ^ (7 : ℝ)

/-- The set `𝒜(x, x')` of the real Brownian directions on one root: on the bond `{x, x'}`, or on the site `x` when `x' = x`
(§11.2). -/
def directionSet (r : Root Λ) : Finset (CubeDirection Λ M) :=
  Finset.univ.filter fun ι => ι.root = r

/-- The remaining drift `Υ_X` of (11.10) (§11.2) for the pair `X = 𝒳(G₁, G₂)`: the drift of `X`
other than the contraction `X S X` of the two uncorrected terms `-G V_ι G`, i.e. the sum over the roots of the coefficients `Ψ_b`
(§6.1), each of which omits that product. For `X⁺` take `G₁ = G_s(z)`, `G₂ = G_s(z)ᴴ`. That
`dX = X S X ds + ∑_ι N_ι dW_ι + Υ_X ds` holds is an Itô computation (a statement), as. -/
noncomputable def remainderDrift (S : Matrix Λ Λ ℝ) (s : ℝ) (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Matrix Λ Λ ℂ :=
  ∑ b : Root Λ, pairRootDrift S s G₁ G₂ b

end QD.M7
