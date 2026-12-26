module

public import QD.Defs.M3.Band
public import QD.Defs.M3.Data
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting

/-!
# Lemma 7.13: the exact statement

Compared with the printed lemma there is one added binder, `(∀ t ω, 0 ≤ β t ω)`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3Cutoff

/-- **Lemma 7.13** (hypotheses proof of Lemma 7.11, §7.6; proof Lemma 7.13).

Setting: the conjugate pair at `z = E + iη` on a stopped Brownian interval as in `QD.M3Moment.Stmt`, with a deterministic end
`s_end ≥ σ` of the interval ("an interval starting at `s_in` with `h₀ = h(s_in) ≥ 1`, `h ≤ 2h₀` and `h ≤ n`"; read at
`s_end`, `h` being increasing), with `s_end ≤ 1` and `s_end < 1` if `η = 0` (the standing time range, as in `QD.Increments.Stmt`;
without it `h(s_end) = 0` at `η = 0`, `s_end ≥ 1` would make `h ≤ 2h₀`, `h ≤ n` hold by a junk value); `R = L^{ν₀}`, `L ≥ L₀`, `ε₂ ≤ ε₂₀` (standing).

Constants: `C, c` depend on `I, c_*`; "The constant `C_200` depends also on the cutoff": `∀ χ ∃ C200`.
The `C` of `b = CR^{2000}(√(wυ_*) + υ_*)` ((7.4), `QD.M3.incrementBound`) is the same `C`.

Clause map (paper clause; Lean form; difference and reason):
* "the pointwise hypotheses of Lemma 7.8 up to the stopping time, with the upper bound `υ_*` known at the start":
  (7.1) with a process `υ`, `0 < υ ≤ υ_* ≤ 1`, `υ_*` `ℱ_{s_in}`-measurable, and (7.2) at `z`, on `[s_in, σ]`.
* "Fix `n' ≥ h₀` and a smooth cutoff equal to one on the unit cube in the maximum norm and zero outside twice that cube":
  `QD.M3.IsCubeCutoff χ`, `h₀ ≤ n'`.
* "Split the two coefficients in parentheses in (7.47), including `h^{-202}`, with this cutoff at `(x-y)/n'` and its
  complement": the complementary noise `h^{-202}(Z - siteCutoff χ n' Z)` for `Z = (X'_ι)^{[200eᵢ]}` and drift for
  `Z = X_res^{[200eᵢ]}` (all roots).
* "the integral of a bound on `𝒱` of the noise is at most `u₁²` … with the bracket bound deterministic given the starting
  information": a process `β` with every `β_t` `ℱ_{s_in}`-measurable, `𝒱(noise_t) ≤ β_t` on `[s_in, σ]` (`QD.familyVariance`),
  `β ≥ 0` (a bound on `𝒱 ≥ 0`, §7.6; without it a negative tail of `β` after `σ` makes `u₁ = 0` admissible),
  `∫_{s_in}^{s_end} β ≤ u₁²` with `u₁ ≥ 0` `ℱ_{s_in}`-measurable; "the time integral of the drift norm is at most `u₂`":
  `∫_{s_in}^{σ} ‖drift‖ ≤ u₂` pathwise, `u₂ ≥ 0`.
* `Δ_i`: for every solution `Yᵢ` of (7.47) (`QD.M3.IsDampedMoment`), `QD.M3.dampedSup Yᵢ s_in σ`.
* "for each `i` and `w ≥ 1`, outside a further event of probability at most `Cn³e^{-cw}`": "All probabilities for this interval are
  conditional on the information at `s_in`" (§7.1): for every `A ∈ ℱ_{s_in}`,
  `P(A ∩ {Δ_i > C_200(n'/h₀)^{200}b + C√w u₁ + u₂}) ≤ Cn³e^{-cw} P(A)`.

Uses: Proposition 11.1 ("with Proposition 7.1 and Lemma 7.13"), proof of Lemma 13.8 (Step 4). 

Not vacuous: on `σ = s_in` the hypotheses reduce to the data at `s_in`; the complementary coefficients vanish when `2n'` exceeds
the diameter of the cube, so `β = 0`, `u₁ = u₂ = 0` are admissible there.

Words of the paper's proof: (7.26), (7.30) give `CR^{1000}υ_*h₀²`; the smooth multiplier bound of Lemma 6.4
gives `C_200(n'/h₀)^{200}`; time at most `h₀^{-2}`; triangle inequality in `L²` of time; the matrix maximal inequality
(Lemma 6.6); integration by parts for the damped martingale. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∃ C c' L₀ ε₂₀ : ℝ, 0 < C ∧ 0 < c' ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ χ : (Fin 3 → ℝ) → ℝ, M3.IsCubeCutoff χ → ∃ C200 : ℝ, 0 < C200 ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sIn sEnd : ℝ≥0) (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) →
    (∀ ω, sIn ≤ σ ω ∧ σ ω ≤ sEnd) → (sEnd : ℝ) ≤ 1 → (η = 0 → (sEnd : ℝ) < 1) →
  ∀ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (υ : ℝ≥0 → Ω → ℝ) (υstar : Ω → ℝ),
  ∀ n' : ℝ,
    let S := walkMatrix c Λ
    let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let R := M3.lengthR L ν₀
    let h : ℝ≥0 → ℝ := fun t => heightLength (1 - t) η
    let h₀ := h sIn
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Gc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => (G t ω)ᴴ
    let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ σ ω
    Measurable[ℱ sIn] (H' sIn) → (∀ ω, (H' sIn ω).IsHermitian) →
    (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι) →
    StronglyAdapted ℱ g → (∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (σ ω))) →
    StronglyAdapted ℱ υ → Measurable[ℱ sIn] υstar →
    1 ≤ h₀ → h sEnd ≤ 2 * h₀ → h sEnd ≤ n → h₀ ≤ n' →
    (∀ t ω, live t ω →
      M4.IsStabilityBranch (H' t ω) S t z (g t ω) ∧ 0 < υ t ω ∧ υ t ω ≤ υstar ω ∧ υstar ω ≤ 1 ∧
      M3.FourthPowerHyp (υ t ω) (h t) (G t ω) ∧ M3.DataBounds S t η m n L R ε₂ (G t ω) (g t ω)) →
    ∀ i : Fin 3,
    let cut : ℝ≥0 → Matrix Λ Λ ℂ → Matrix Λ Λ ℂ := fun t Z =>
      (((h t ^ 202)⁻¹ : ℝ) : ℂ) • (siteDisplace (Pi.single i 200) Z - M3.siteCutoff χ n' (siteDisplace (Pi.single i 200) Z))
    let Nc : CubeDirection Λ M → ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun ι t ω => cut t (pairNoise S t (G t ω) (Gc t ω) ι)
    let Dc : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => cut t (M3.residualDrift S t (G t ω) (Gc t ω) Finset.univ)
    ∀ (β : ℝ≥0 → Ω → ℝ) (u₁ u₂ : Ω → ℝ),
      (∀ t, Measurable[ℱ sIn] (β t)) → (∀ t ω, 0 ≤ β t ω) → Measurable[ℱ sIn] u₁ → (∀ ω, 0 ≤ u₁ ω ∧ 0 ≤ u₂ ω) →
      (∀ t ω, live t ω → familyVariance (fun ι => Nc ι t ω) ≤ β t ω) →
      (∀ ω, IntervalIntegrable (fun u : ℝ => β u.toNNReal ω) volume sIn sEnd ∧
        timeIntegral (fun t => β t ω) sIn sEnd ≤ u₁ ω ^ 2) →
      (∀ ω, IntervalIntegrable (fun u : ℝ => matOpNorm (Dc u.toNNReal ω)) volume sIn (σ ω) ∧
        timeIntegral (fun t => matOpNorm (Dc t ω)) sIn (σ ω) ≤ u₂ ω) →
    ∀ Yi : ℝ≥0 → Ω → Matrix Λ Λ ℂ, M3.IsDampedMoment P ℱ Wc S η i sIn σ G Gc Yi →
    ∀ w : ℝ, 1 ≤ w →
    ∀ A : Set Ω, MeasurableSet[ℱ sIn] A →
      P (A ∩ {ω | ENNReal.ofReal (C200 * (n' / h₀) ^ 200 * M3.incrementBound C R w (υstar ω) + C * √w * u₁ ω + u₂ ω) <
          M3.dampedSup Yi sIn σ ω}) ≤
        ENNReal.ofReal (C * (n : ℝ) ^ 3 * Real.exp (-(c' * w))) * P A

end QD.M3Cutoff
