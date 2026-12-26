module

public import QD.Defs.M13.RowsEvent
public import QD.Defs.M13.Level
public import QD.Defs.M2.ItoIntegral

/-!
# Lemma 18.5 (Evolution of the row)
`QD.M2Ito.Stmt`: clause (1) also gives a strongly progressive `H₀`, almost surely equal to the cube path at all
live times, and `G₁`, `G₂` are built from `H₀`.  -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Matrix NNReal

namespace QD.RowsEvolution

/-- **Lemma 18.5**.

"For inputs fixed at `s_J`, let `Y^m_{s,ι}` be the sum of the two rows obtained by inserting the noise coefficient of (6.5) into
one of the two factors. With `Y^d_s` the drift remaining after subtracting `Y_s S X_s`, the equation for the row is
`dY_s = ∑_ι Y^m_{s,ι} dW_ι + (Y_s S X_s + Y^d_s) ds`. For Euclidean unit inputs, up to the exit time and for `J² ≤ h ≤ n`,
`‖Y^d_s‖₁ ≤ Ch^{3.7}`, `sup_{‖u‖₂=1} ∑_ι |Y^m_{s,ι} u|² ≤ Ch^{2.8}`."

The statement is the conjunction of two clauses.

Clause map (paper clause; Lean form; difference and reason):

* (1) The equation (18.8), in the setting of Lemma 6.1 (`QD.M2Ito.Stmt`): a field (C3), a cube, upper parameters
  `z₁, z₂` with real parts in a bulk interval and signs `up₁, up₂`, a Brownian family, the cube path `H_t = hermitianBM S W t`, a
  Brownian interval `[s_in, s_fin]` with a stopping time `σ` up to which the upper solutions `g_i(t)` exist with the invertibility
  of Lemma 6.1 ("up to the exit time"), and inputs `ψ₂, ψ₁` measurable for `ℱ_{s_in}` ("inputs fixed at `s_J`"; `s_in = s_J` in
  the
  uses). Conclusion: progressive versions `H₀` of the cube path and `g₁', g₂'` of the trace fields, almost surely equal to `H`,
  `g₁`, `g₂` at all live times (as in `QD.M2Ito.Stmt`; since `QD.IsBrownianFamily` gives `W` only adapted with
  almost surely continuous paths, so `H` itself need not be progressive), `G₁`, `G₂` built from them, and an Itô integral `N` of
  the live-time indicator times `Y^m_{s,ι} = QD.rowNoise` (the noise coefficient `QD.resolventNoise` of (6.5) inserted in each
  factor) with, almost surely on the live times, `Y_t = Y_{s_in} + N_t - N_{s_in} + ∫_{s_in}^t (Y_s S X_s + Y^d_s) ds`, `Y^d_s =
  QD.rowDrift` (the drift of the product by Itô's rule with (6.5), minus `Y_s S X_s`), the drift interval integrable.
  The lower parameter is `G_s(z)^*` (`QD.M13.signedRes`); `QD.rowNoise` and `QD.rowDrift` take the noise coefficient and the drift
  at each signed resolvent (proof of Lemma 18.5 "The lower parameter uses adjoints throughout").
* (2) The bounds (18.9): on the event of §18 (`QD.M13.RowsEvent`, prefix as in `QD.RowsInitial.Stmt`), which
  contains the tests and the bounds up to `s_fin` ("up to the exit time": on the event the exit time is not reached; the event
  contains the path norms ((11.7), with (8.4), for Proposition 8.8 and (8.7), §18.1) and the inverse trace
  Jacobian ((11.13), for the shift `V'_ι` and x.rows-rank) of Proposition 11.1, II-4), for every
  prescribed pair of one entry with `η > 0` (signs `up₁, up₂`), `s_J ≤ s ≤ s_fin` with `J² ≤ h ≤ n`, every choice of the stability
  branches, and Euclidean unit inputs `ψ₂` at `x₀`, `ψ₁` at `y`: `∑_x |Y^d_s(x)| ≤ Ch^{3.7}` and, for every `u` with `‖u‖₂ = 1`,
  `∑_ι |∑_x Y^m_{s,ι}(x) u(x)|² ≤ Ch^{2.8}` (sums against tests without conjugation, §18.2).

Not vacuous: (1) has Brownian families (`BrownianFamilyExists`) and upper solutions; (2) as `QD.RowsInitial.Stmt`.

Uses: Lemma 18.6 ((18.15) and the drift and variance bounds).

Words of the paper's proof: Step 1 `V'_ι = V_ι - τ diag(Sξ_ι)`, the covariance identity (18.10) giving `Y_s S X_s`;
Step 2 `υ = R²C_d^{1/2}h^{-1/2}` by (7.15), `‖Gψ‖ ≤ CR²h`, the insertions of `𝒲` by (8.12), the two parts of the noise,
`‖Y^d_s‖₁ ≤ CR^{158}h^{7/2} ≤ Ch^{3.7}`; Step 3 the vector `u₃`, (18.5), fourth-power tests, `‖u₃‖ ≤ CR³h^{7/4}`. -/
def Stmt : Prop :=
  -- (1) the equation
  (∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
    ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ (M : ℕ), 1 ≤ M → ∀ z₁ z₂ : ℂ, z₁.re ∈ Set.Icc a b → z₂.re ∈ Set.Icc a b → 0 < z₁.im → 0 < z₂.im →
    ∀ up₁ up₂ : Bool,
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sIn sFin : ℝ≥0) (σ : Ω → WithTop ℝ≥0), sIn ≤ sFin → (sFin : ℝ) ≤ 1 → IsStoppingTime ℱ σ →
    ∀ (g₁ g₂ : ℝ≥0 → Ω → Λ → ℂ) (ψ₂ ψ₁ : Ω → Λ × Fin M → ℂ), Measurable[ℱ sIn] ψ₂ → Measurable[ℱ sIn] ψ₁ →
      let S := walkMatrix c Λ
      let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
      let H : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => hermitianBM S W t ω
      let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ sFin ∧ (t : WithTop ℝ≥0) ≤ σ ω
      (∀ᵐ ω ∂P, ∀ t, live t ω →
        IsUpperSolution (H t ω) S t z₁ (g₁ t ω) ∧ IsUpperSolution (H t ω) S t z₂ (g₂ t ω) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z₁ (g₁ t ω))
          (shiftedResolvent (H t ω) S t z₁ (g₁ t ω)) * cplx S)) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (shiftedResolvent (H t ω) S t z₂ (g₂ t ω))
          (shiftedResolvent (H t ω) S t z₂ (g₂ t ω)) * cplx S))) →
      ∃ (H₀ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g₁' g₂' : ℝ≥0 → Ω → Λ → ℂ),
        IsStronglyProgressive ℱ (fun t ω => Matrix.of.symm (H₀ t ω)) ∧
        IsStronglyProgressive ℱ g₁' ∧ IsStronglyProgressive ℱ g₂' ∧
        (∀ᵐ ω ∂P, ∀ t, live t ω → H₀ t ω = H t ω ∧ g₁' t ω = g₁ t ω ∧ g₂' t ω = g₂ t ω) ∧
      let G₁ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
        M13.signedRes up₁ (shiftedResolvent (H₀ t ω) S t z₁ (g₁' t ω))
      let G₂ : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω =>
        M13.signedRes up₂ (shiftedResolvent (H₀ t ω) S t z₂ (g₂' t ω))
      let Y : ℝ≥0 → Ω → Λ → ℂ := fun t ω => rowVector (G₂ t ω) (G₁ t ω) (ψ₂ ω) (ψ₁ ω)
      let drift : ℝ≥0 → Ω → Λ → ℂ := fun t ω =>
        (Y t ω ᵥ* cplx S ᵥ* twoRes (G₂ t ω) (G₁ t ω)) + rowDrift S t (G₂ t ω) (G₁ t ω) (ψ₂ ω) (ψ₁ ω)
      ∃ N : ℝ≥0 → Ω → Λ → ℂ,
        IsItoIntegral P ℱ Wc
          (fun ι t ω => {ω' | live t ω'}.indicator (fun ω' => rowNoise S t (G₂ t ω') (G₁ t ω') (ψ₂ ω') (ψ₁ ω') ι) ω) N ∧
        ∀ᵐ ω ∂P, ∀ t, live t ω →
          IntervalIntegrable (fun s : ℝ => drift s.toNNReal ω) volume sIn t ∧
          Y t ω = Y sIn ω + (N t ω - N sIn ω) + timeIntegral (fun s => drift s ω) sIn t) ∧
  -- (2) the bounds on the event
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a₀ b₀ : ℝ, -2 < a₀ → a₀ ≤ b₀ → b₀ < 2 →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ a b : ℝ, a₀ < a → a ≤ b → b < b₀ →
  ∀ κ : M13.RowsConstants, κ.Cemp = Cemp → (κ.qStar : ℝ) = p.qStar → (κ.q₀ : ℝ) = p.q₀ → 1 ≤ κ.Cpr →
  ∃ (C μ₁ : ℝ) (M₀ : ℕ), 0 < C ∧ 0 < μ₁ ∧
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₁ → ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (j : ℕ) (r : ℝ), IsLevelOf M p.B r j →
  ∀ ν₁ : ℝ, 0 < ν₁ →
  ∀ (Λ : Finset (Fin 3 → ℤ)) [Nonempty Λ], IsCubeOfSide Λ ⌈r ^ 4⌉₊ → ∀ 𝒢 : Finpartition Λ,
  ∀ E ∈ Set.Icc a b,
  ∀ (𝓛 : List (ℝ × ℝ × List ℂ)) (Ta : Finset ℝ≥0),
    (E, 0, [(E : ℂ)]) ∈ 𝓛 → (∀ e ∈ 𝓛, M13.IsRowsEntry (lengthJ M p.B j) E r ν₁ ⌈r ^ 4⌉₊ e.1 e.2.1 e.2.2) →
  ∀ Hs : ℝ≥0 → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, (∀ s, (Hs s).IsHermitian ∧ IsRangeOne (Hs s)) →
    M13.RowsEvent p κ μ c M j Λ ⌈r ^ 4⌉₊ 𝒢 𝓛 Ta Hs →
    let J := lengthJ M p.B j
    let S := walkMatrix c Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal

    let n := ⌈r ^ 4⌉₊
    ∀ e ∈ 𝓛, 0 < e.2.1 → ∀ z₁ ∈ e.2.2, ∀ z₂ ∈ e.2.2, ∀ up₁ up₂ : Bool,
    ∀ s : ℝ≥0, sJ ≤ s → (s : ℝ) ≤ M7.finalTime n e.2.1 →
    let h := heightLength (1 - s) e.2.1
    J ^ 2 ≤ h → h ≤ n →
    ∀ gs : ℂ → Λ → ℂ, (∀ z ∈ e.2.2, M4.IsStabilityBranch (Hs s) S s z (gs z)) →
    let G₁ := M13.signedRes up₁ (shiftedResolvent (Hs s) S s z₁ (gs z₁))
    let G₂ := M13.signedRes up₂ (shiftedResolvent (Hs s) S s z₂ (gs z₂))
    ∀ x₀ y : Λ, ∀ ψ₂ ψ₁ : Λ × Fin M → ℂ, (∀ a : Λ × Fin M, a.1 ≠ x₀ → ψ₂ a = 0) →
      (∀ a : Λ × Fin M, a.1 ≠ y → ψ₁ a = 0) → ∑ a, ‖ψ₁ a‖ ^ 2 = 1 → ∑ a, ‖ψ₂ a‖ ^ 2 = 1 →
      ∑ x, ‖rowDrift S s G₂ G₁ ψ₂ ψ₁ x‖ ≤ C * h ^ (3.7 : ℝ) ∧
      ∀ u : Λ → ℂ, ∑ x, ‖u x‖ ^ 2 = 1 →
        ∑ ι : CubeDirection Λ M, ‖∑ x, rowNoise S s G₂ G₁ ψ₂ ψ₁ ι x * u x‖ ^ 2 ≤ C * h ^ (2.8 : ℝ)

end QD.RowsEvolution
