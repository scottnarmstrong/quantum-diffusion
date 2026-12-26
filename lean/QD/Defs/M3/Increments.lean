module

public import QD.Defs.M3.Drift
public import QD.Defs.M2.Displacement
public import QD.Defs.M2.ItoIntegral
public import QD.Defs.M1.Shifted

/-!
# Increments for a group of roots and the damped moment process (§7)

Sources: §7.1 ("For a group of roots the increment of a matrix means the integral of the noise in their
directions and of their contributions to the drift, including the quadratic terms in Itô's formula (Lemma 6.1 and
(6.8)). With all roots this is the difference of the matrices at the two times"), Proposition 7.1 ("on every subinterval up to
`s'`") ("Extend the integrands by zero after the stopping time or `s'`"), §7.6 ("Let `Δᵢ` be the supremum on
the stopped interval of the norm of the solution starting from zero of (7.47)
`dYᵢ = -101h²Yᵢ ds + h^{-202}(∑_ι (X'_ι)^{[200eᵢ]} dW_ι + X_res^{[200eᵢ]} ds)`, with all roots included").

The stochastic integrals are the characterized Itô integral `QD.IsItoIntegral` (`QD/Defs/M2/ItoIntegral.lean`;
existence and uniqueness up to indistinguishability are `QD.Background.ItoIntegralExists.Stmt`), against the Brownian family of the
cube directions, `W ι = W' ι.toLattice` for a lattice family `W'` with `QD.IsBrownianFamily` (statements assert it). Time is `ℝ≥0`
(as for Brownian families); time integrals are entrywise `QD.timeIntegral`s. The coefficient processes are those of §7 and of the
definitions: the noise `G'_ι = QD.resolventNoise` and the drift `QD.M3.resolventDriftOn` of the resolvent, the noise
`X'_ι = QD.pairNoise`
and the drift `QD.M3.pairDriftOn` of `X = 𝒳(G₁, G₂)` (both including the quadratic terms of Itô's formula), the residual drift
`QD.M3.residualDrift`.

* `QD.M3.matTimeIntegral Z a b = ∫ₐᵇ Z(s) ds`, entrywise.
* `QD.M3.IsGroupIncrement P ℱ W 𝒮 sIn σ N D I`: `I_t = ∑_{ι ∈ 𝒮} ∫_{s_in}^t 1_{u ≤ σ} N_ι dW_ι + ∫_{s_in}^t 1_{u ≤ σ} D du`
  (`t ≥ s_in`), for given noise coefficients `N_ι` and drift contributions `D` of the group `𝒮`, the integrands extended by zero
  after `σ` (proof of Proposition 7.1). `σ` is the stopping time of the statement capped at `s'` (`σ = σ_stop ∧ s'`); then
  `I_t = I_{t ∧ σ}`
  is the increment on `[s_in, t ∧ σ]`, and the coefficient processes are only read on the stopped interval, so they may be
  undefined (for instance past `s = 1` at `η = 0`) after it.
* `QD.M3.IsResolventIncrement`, `QD.M3.IsPairIncrement`: the increments of `G` and of `X = 𝒳(G₁, G₂)` over `𝒮` (§7.1). For
  other matrices (the continuation `𝒴`, the centered matrices) the coefficients follow by Itô's formula, and statements pass them
  to `QD.M3.IsGroupIncrement`.
* `QD.M3.IsDampedMoment`: `Yᵢ` solves (7.47) from zero at `s_in` on the stopped interval `[s_in, σ]`, the integrands
  extended by zero after `σ` (so `Y` is constant after `σ`); `QD.M3.dampedSup` is `Δᵢ`.

**Side conditions** statements assert: `QD.IsBrownianFamily` for the lattice family and the filtration; the processes `G`, `G₁`,
`G₂` adapted with continuous paths, given by the shifted resolvents at their parameters (upper solution or positive branch,
`τ + η > 0`) on the stopped interval `[s_in, σ]`; the invertibility of `1 - τX⁺⁺S` (`QD.traceSolve`) there; `σ` an
`ℱ`-stopping time with `s_in ≤ σ` (the stopping time of the statement capped at `s'`); `Δᵢ` read on `[s_in, σ]` with the same `σ`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal

namespace QD.M3

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The entrywise time integral `∫ₐᵇ Z(s) ds` of a matrix-valued function of the time `s ∈ ℝ≥0` (`QD.timeIntegral` in each entry;
`0` in an entry that is not integrable, so statements assert integrability where they read it). -/
noncomputable def matTimeIntegral {m n : Type*} (Z : ℝ≥0 → Matrix m n ℂ) (a b : ℝ≥0) : Matrix m n ℂ :=
  Matrix.of fun i j => timeIntegral (fun s => Z s i j) a b

/-- `I` is the increment from `s_in` over the group `𝒮` of roots (§7.1), up to the stopping time `σ`, of a matrix process
with noise coefficients `N ι` in the directions `ι` and drift contributions `D` of the group: the integrands are extended by zero
after `σ` (proof of Proposition 7.1, "Extend the integrands by zero after the stopping time or `s'`"; pass `σ = σ_stop ∧ s'`), so
for
`t ≥ s_in`, `I_t = ∑_{ι ∈ 𝒮} ∫_{s_in}^t 1_{u ≤ σ} N_ι dW_ι + ∫_{s_in}^t 1_{u ≤ σ} D du`, the increment on `[s_in, t ∧ σ]` (the
stochastic integral is `QD.IsItoIntegral` of the integrand restricted to the directions of `𝒮` and to the times of `(s_in, σ]`). -/
def IsGroupIncrement {α β : Type*} (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ)
    (𝒮 : Finset (Root Λ)) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (N : CubeDirection Λ M → ℝ≥0 → Ω → Matrix α β ℂ)
    (D : ℝ≥0 → Ω → Matrix α β ℂ) (I : ℝ≥0 → Ω → Matrix α β ℂ) : Prop :=
  ∃ Mart : ℝ≥0 → Ω → Matrix α β ℂ,
    IsItoIntegral P ℱ W (fun ι t ω => if ι.root ∈ 𝒮 ∧ sIn < t ∧ t ≤ σ ω then N ι t ω else 0) Mart ∧
      ∀ t ω, sIn ≤ t → I t ω = Mart t ω + matTimeIntegral (fun u => if u ≤ σ ω then D u ω else 0) sIn t

/-- `I` is the increment from `s_in` up to the stopping time `σ` (integrands extended by zero after `σ`, as in
`QD.M3.IsGroupIncrement`) over the group `𝒮` of the shifted resolvent process `G` (§7.1, with (6.5)): noise
coefficients `G'_ι = -G V'_ι G` (`QD.resolventNoise`) in the directions of `𝒮` and the drift `𝒲 = G Υ G` over `𝒮`
(`QD.M3.resolventDriftOn`, which contains the trace-field drift and the quadratic terms). With all roots it is `G_t - G_{s_in}`
(a claim, Lemma 6.1) for `t ≤ σ`. -/
def IsResolventIncrement (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ)
    (S : Matrix Λ Λ ℝ) (𝒮 : Finset (Root Λ)) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (G I : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    Prop :=
  IsGroupIncrement P ℱ W 𝒮 sIn σ (fun ι t ω => resolventNoise S t (G t ω) ι) (fun t ω => resolventDriftOn S t (G t ω) 𝒮) I

/-- `I` is the increment from `s_in` up to the stopping time `σ` (integrands extended by zero after `σ`, as in
`QD.M3.IsGroupIncrement`) over the group `𝒮` of the two-resolvent matrix `X = 𝒳(G₁, G₂)` (§7.1, with
(6.8)): noise coefficients `X'_ι = QD.pairNoise` in the directions of `𝒮` and the drift over `𝒮` (`QD.M3.pairDriftOn`,
including the products of the two noise coefficients of each direction). -/
def IsPairIncrement (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ)
    (𝒮 : Finset (Root Λ)) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (I : ℝ≥0 → Ω → Matrix Λ Λ ℂ) : Prop :=
  IsGroupIncrement P ℱ W 𝒮 sIn σ (fun ι t ω => pairNoise S t (G₁ t ω) (G₂ t ω) ι)
    (fun t ω => pairDriftOn S t (G₁ t ω) (G₂ t ω) 𝒮) I

/-- `Y` is the solution starting from zero at `s_in` of (7.47) (§7.6) in the coordinate `i` on the stopped interval
`[s_in, σ]` ("up to a stopping time" ), for the pair process `X = 𝒳(G₁, G₂)` at the height `η`
(`h = QD.heightLength (1 - s) η`), with all roots included; the integrands are extended by zero after `σ` (proof of Proposition
7.1), so
`Y` is constant after `σ`: for `t ≥ s_in`,
`Y_t = ∫_{s_in}^t 1_{u ≤ σ} h^{-202} ∑_ι (X'_ι)^{[200eᵢ]} dW_ι + ∫_{s_in}^t 1_{u ≤ σ} (-101h²Y + h^{-202} X_res^{[200eᵢ]}) du`,
with `X'_ι = QD.pairNoise`, `X_res = QD.M3.residualDrift` over all roots and `Z^{[k]} = QD.siteDisplace k Z`. -/
def IsDampedMoment (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (W : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (S : Matrix Λ Λ ℝ)
    (η : ℝ) (i : Fin 3) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (G₁ G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ) : Prop :=
  ∃ Mart : ℝ≥0 → Ω → Matrix Λ Λ ℂ,
    IsItoIntegral P ℱ W (fun ι t ω => if sIn < t ∧ t ≤ σ ω then
        (((heightLength (1 - t) η ^ 202)⁻¹ : ℝ) : ℂ) • siteDisplace (Pi.single i 200) (pairNoise S t (G₁ t ω) (G₂ t ω) ι)
      else 0) Mart ∧
      ∀ t ω, sIn ≤ t → Y t ω = Mart t ω + matTimeIntegral (fun u => if u ≤ σ ω then
        ((-(101 * heightLength (1 - u) η ^ 2) : ℝ) : ℂ) • Y u ω +
          (((heightLength (1 - u) η ^ 202)⁻¹ : ℝ) : ℂ) •
            siteDisplace (Pi.single i 200) (residualDrift S u (G₁ u ω) (G₂ u ω) Finset.univ) else 0) sIn t

/-- `Δᵢ` (§7.6): the supremum of `‖Yᵢ‖` over the stopped interval `[s_in, σ]`, for the solution `Yᵢ` of (7.47)
(`QD.M3.IsDampedMoment` with the same `σ`) and the stopping time `σ` supplied by the statement. Valued in `[0, ∞]` (finite for continuous paths). -/
noncomputable def dampedSup (Y : ℝ≥0 → Ω → Matrix Λ Λ ℂ) (sIn : ℝ≥0) (σ : Ω → ℝ≥0) (ω : Ω) : ENNReal :=
  ⨆ t ∈ Set.Icc sIn (σ ω), ENNReal.ofReal (matOpNorm (Y t ω))

end QD.M3
