module

public import QD.Defs.M3.Band
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting
public import QD.Defs.Setting.Inputs

/-!
# Claim `M3MomentconsClaim`: the exact statement

Source: §7.6.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3MomentconsClaim

/-- **Claim `M3MomentconsClaim`**, §7.6 (the consequences of Lemma 7.12).

Setting, constants and hypotheses of (a), (b): those of `QD.M3Moment.Stmt` (the stopped interval with `h₀ = h(s_in) ≥ 1`,
`h ≤ 2h₀`, `h ≤ C₀n`, (7.46), (7.20), the damped process `Yᵢ`), written out, with `𝗆ᵢ = QD.displacementError`,
`Δᵢ = QD.M3.dampedSup`; the same `C₂₀₀`, `ε₂₀`.

Clause map (paper clause; Lean form):
* (a) "If `ε₃ ≤ 1`, `𝗆_in ≤ 1/4` and `Δᵢ ≤ 1/10`, then Lemma 7.12 gives `𝗆_* < 1/2` and the endpoint of a full doubling has value
  below `1/4`": almost surely, for `ω` with `𝗆_in ≤ 1/4`, `Δᵢ ≤ 1/10`: `𝗆ᵢ(t) < 1/2` at every time of the stopped interval (the supremum
  of the continuous `𝗆ᵢ` over the compact interval is attained) and `𝗆ᵢ(t) < 1/4` at a time with `h(t) = 2h₀`.
* (b) "If `ε₂ → 0`, `h₀ → ∞` and `Δᵢ → 0`, … that endpoint [is bounded] by `(2^{-202} + 10/91)𝗆_in + o(1) ≤ (1/4)𝗆_in + o(1)`": for every
  `δ > 0` there are thresholds `ε₂'`, `h₀'`, `Δ'` (after `C₂₀₀`, uniform in everything else) such that `ε₂ ≤ ε₂'`, `h₀ ≥ h₀'`, `Δᵢ ≤ Δ'`
  give at a full doubling `𝗆ᵢ ≤ (2^{-202} + 10/91)𝗆_in + δ` and `𝗆ᵢ ≤ (1/4)𝗆_in + δ`.
* (c) "For the deterministic continuation … Provided the uncorrected bound of (7.46) holds along it, if `ε₃ ≤ 1` and the three
  entering moments are at most one, then `𝗆ᵢ(s) ≤ e^{-101𝗍(s)} + (11/101)(1 - e^{-101𝗍(s)})`": `X⁺ = 𝒳(G, G^*)` at `s_in` (deterministic
  input on the branch), continued to the horizon `t` (`QD.continuation S (t - s_in) X⁺`, invertible), with `‖𝒴(t) - K⁺_t‖ ≤ ε₂h(t)²`,
  `h ≤ 2h₀`, `h ≤ C₀n` on `[s_in, s₁]`, `ε₃ ≤ 1`, `𝗆ᵢ(s_in) ≤ 1` for the three coordinates; conclusion for every `i` and `t ∈ [s_in, s₁]`.

Uses: Proposition 11.1 (§11). Not vacuous: as `QD.M3Moment.Stmt`; in (c) `t = s_in` gives `𝗆ᵢ ≤ 1`.
Words of the proof: (7.49) and (7.48); `∂_sX⁺ = X⁺SX⁺`; a first crossing of `1 + ε`; interpolation gains a factor two;
`ε ↓ 0`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ C₀ : ℝ, 1 ≤ C₀ →
  ∃ C200 ε₂₀ : ℝ, 0 < C200 ∧ 0 < ε₂₀ ∧
  ∀ δ : ℝ, 0 < δ → ∃ ε₂' h₀' Δ' : ℝ, 0 < ε₂' ∧ 0 < h₀' ∧ 0 < Δ' ∧
  -- the stochastic consequences (a), (b)
  (∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
    ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ M : ℕ, 1 ≤ M →
    ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ (sIn : ℝ≥0) (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, sIn ≤ σ ω) →
    ∀ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ),
      let S := walkMatrix c Λ
      let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
      let z : ℂ := ⟨E, η⟩
      let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
      let hr : ℝ → ℝ := fun t => heightLength (1 - t) η
      let h : ℝ≥0 → ℝ := fun t => hr t
      let h₀ := h sIn
      let K : ℝ≥0 → Matrix Λ Λ ℂ := fun t => walkKernel S t m (starRingEnd ℂ m)
      let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
      let Gc : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => (G t ω)ᴴ
      let X : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G t ω) (G t ω)ᴴ
      let mi : Fin 3 → ℝ≥0 → Ω → ℝ := fun i t ω => displacementError (1 - t) η i (X t ω) (K t)
      let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ σ ω
      let ε₃ := C200 * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹)
      Measurable[ℱ sIn] (H' sIn) → (∀ ω, (H' sIn ω).IsHermitian) →
      (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι) →
      StronglyAdapted ℱ g → (∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (σ ω))) →
      1 ≤ h₀ →
      (∀ t ω, live t ω →
        M4.IsStabilityBranch (H' t ω) S t z (g t ω) ∧
        IsUnit (1 - ((1 - t : ℝ) : ℂ) • (twoRes (G t ω) (G t ω) * cplx S)) ∧
        h t ≤ 2 * h₀ ∧ h t ≤ C₀ * n ∧
        -- (7.46)
        matOpNorm (X t ω - K t) ≤ ε₂ * h t ^ 2 ∧ ∀ i, mi i t ω ≤ 1) →
      -- (7.20)
      (∀ ω t, live t ω → IntervalIntegrable
        (fun u : ℝ => Matrix.of.symm (M3.pairDriftOn S u.toNNReal (G u.toNNReal ω) (Gc u.toNNReal ω) Finset.univ))
        volume sIn t) →
      M3.IsPairIncrement P ℱ Wc S Finset.univ sIn σ G Gc (fun t ω => X (min t (σ ω)) ω - X sIn ω) →
      ∀ (i : Fin 3) (Yi : ℝ≥0 → Ω → Matrix Λ Λ ℂ), M3.IsDampedMoment P ℱ Wc S η i sIn σ G Gc Yi →
        ∀ᵐ ω ∂P,
          -- (a)
          (ε₃ ≤ 1 → mi i sIn ω ≤ 1 / 4 → M3.dampedSup Yi sIn σ ω ≤ ENNReal.ofReal (1 / 10) →
            ∀ t, live t ω → mi i t ω < 1 / 2 ∧ (h t = 2 * h₀ → mi i t ω < 1 / 4)) ∧
          -- (b)
          (ε₂ ≤ ε₂' → h₀' ≤ h₀ → M3.dampedSup Yi sIn σ ω ≤ ENNReal.ofReal Δ' →
            ∀ t, live t ω → h t = 2 * h₀ →
              mi i t ω ≤ ((2 : ℝ) ^ (-202 : ℤ) + 10 / 91) * mi i sIn ω + δ ∧ mi i t ω ≤ 1 / 4 * mi i sIn ω + δ)) ∧
  -- (c) the deterministic continuation of `X⁺`
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ (sIn s₁ : ℝ) (H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : Λ → ℂ), 0 ≤ sIn → sIn ≤ s₁ → s₁ ≤ 1 → H'.IsHermitian →
    let S := walkMatrix c Λ
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let hr : ℝ → ℝ := fun t => heightLength (1 - t) η
    let h₀ := hr sIn
    let G := shiftedResolvent H' S sIn z g
    let X := twoRes G Gᴴ
    let 𝒴 : ℝ → Matrix Λ Λ ℂ := fun t => continuation S (t - sIn) X
    let K : ℝ → Matrix Λ Λ ℂ := fun t => walkKernel S t m (starRingEnd ℂ m)
    let mi : Fin 3 → ℝ → ℝ := fun i t => displacementError (1 - t) η i (𝒴 t) (K t)
    let ε₃ := C200 * (ε₂ ^ (1 / 200 : ℝ) + h₀⁻¹)
    M4.IsStabilityBranch H' S sIn z g → 1 ≤ h₀ →
    (∀ t, sIn ≤ t → t ≤ s₁ → 0 < 1 - t + η ∧ hr t ≤ 2 * h₀ ∧ hr t ≤ C₀ * n ∧
      IsUnit (1 - ((t - sIn : ℝ) : ℂ) • (X * cplx S)) ∧ matOpNorm (𝒴 t - K t) ≤ ε₂ * hr t ^ 2) →
    ε₃ ≤ 1 → (∀ i, mi i sIn ≤ 1) →
    ∀ i, ∀ t, sIn ≤ t → t ≤ s₁ →
      let td := M3.dampingTime hr sIn t
      mi i t ≤ Real.exp (-101 * td) + 11 / 101 * (1 - Real.exp (-101 * td))

end QD.M3MomentconsClaim
