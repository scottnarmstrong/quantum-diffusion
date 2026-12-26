module

public import QD.Defs.M3.Band
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting
public import QD.Defs.Setting.Inputs

/-!
# Lemma 7.12: the exact statement

Setting
proof of Lemma 7.11, §7.6, proof Lemma 7.12.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3Moment

/-- **Lemma 7.12** (setting proof of Lemma 7.11, §7.6, (7.43),
(7.20) at §7.3; proof Lemma 7.12).

Setting (standing §7.1): `c_*`, (C3), `I = [a, b]`, a cube of side `n`, `M ≥ 1`, an upper parameter `z = E + iη`
(`E ∈ I`, `0 ≤ η ≤ 1`) and its conjugate pair; a lattice Brownian family `W` for `ℱ`, `W_ι = W ι.toLattice`; a start `s_in` and a
stopping time `σ ≥ s_in` of `ℱ` (the stopped interval `[s_in, σ]`); the input `H'_t = H'_{s_in} + ∑_ι V_ι(W_ι(t) - W_ι(s_in))`;
an adapted trace field `g` continuous on the stopped interval and on the branch there, `G_t = G_t(z)`, `X⁺_t = 𝒳(G_t, G_t^*)`,
`Y = X⁺ - K⁺_s`, `𝗆_i(s) = QD.displacementError τ η i X⁺_s K⁺_s`; `IsUnit (1 - τX⁺⁺S)` there (side condition of the §7 increment
predicates); "`h₀ = h(s_in) ≥ 1`, `h ≤ 2h₀` and `h ≤ n`" on the stopped interval, generalized to `h ≤ C₀n` with `C₀ ≥ 1` ("For
`h ≤ C₀n` the same argument applies with constants depending also on `C₀`", proof of Lemma 7.11).

Constants: `C_200` and `ε₂₀` depend on `I, c_*, C₀` (`∀ C₀ ∃ C200 ε₂₀`); `ε₂ ≤ ε₂₀` is the standing smallness (§7.1).

Clause map (paper clause; Lean form; difference and reason):
* "(7.46)" up to the stopping time: `‖Y‖ ≤ ε₂h²` and `𝗆_i(s) ≤ 1` for all `i`, for `s ∈ [s_in, σ]`.
* "(7.20)" (the paper's hypothesis): `X⁺_{t∧σ} - X⁺_{s_in}` is the increment over all roots
  (`QD.M3.IsPairIncrement … Finset.univ … G G^*`), whose drift `pairDriftOn … univ = XSX + X_res`; with the drift entries
  interval integrable on the stopped interval (side condition).
* `Δ_i`: for every solution `Yᵢ` of (7.47) from zero (`QD.M3.IsDampedMoment`), `Δ_i = QD.M3.dampedSup Yᵢ s_in σ`
  (in `[0, ∞]`; the inequalities are stated in `ℝ≥0∞`).
* `𝗆_* = sup_s 𝗆_i(s)`: every upper bound `mstar` of `𝗆_i` on the stopped interval (the conclusions are monotone in `𝗆_*`, and the
  supremum of the continuous `𝗆_i` on the compact interval is finite, so this is equivalent).
* (7.48) "at every time of the stopped interval", with `𝗍(s) = QD.M3.dampingTime h s_in s` and
  `ε₃ = C_200(ε₂^{1/200} + h₀⁻¹)`; (7.49) in the form `𝗆_i(s) ≤ 𝗆_in + (10/101)mstar + ε₃/101 + Δ_i` for every `s` and every
  upper bound `mstar` (equivalent to the paper's form for the supremum).
* "At a full doubling the coefficient of `𝗆_in` in (7.48) is `2^{-202}`": additional form of the proof's identity
  `𝗍(s) = 2 log(h(s)/h₀)` (proof of Lemma 7.12), and `e^{-101𝗍(s)} = 2^{-202}` when `h(s) = 2h₀`, for `s ≥ s_in` with
  `τ(s) + η > 0`.
* All pathwise conclusions hold almost surely.

Uses: `M3MomentconsClaim` (§7.6), Proposition 11.1 ((7.49) and (7.48) at a full doubling for each
coordinate, with `ε₂` replaced by `C(μ + J^{-0.1})`), proof of Lemma 13.8 (Step 4, "the pure displacement estimate of Lemma 7.12",
with entering value and supremum).

Not vacuous: on the trivial stopped interval `σ = s_in` the hypotheses reduce to the branch and (7.46) at `s_in`,
which hold for the data of Proposition 11.1 at the start of a doubling interval; a Brownian family exists
(`QD.Background.BrownianFamilyExists`).

Words of the paper's proof: `(log h)' = h²/2`, damping at rate `101h²`; `∂_sK⁺_s = K⁺_sSK⁺_s`; the forcing (7.50);
`‖K⁺_s‖ ≤ h²`, `‖X⁺‖ ≤ 4h²`; interpolation (6.14); (7.45); `h^{-j}‖S^{[jeᵢ]}‖ ≤ h^{-1}`; Duhamel with the
damping factor. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ C₀ : ℝ, 1 ≤ C₀ →
  ∃ C200 ε₂₀ : ℝ, 0 < C200 ∧ 0 < ε₂₀ ∧
  ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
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
      ∀ᵐ ω ∂P, ∀ mstar : ℝ, (∀ t, live t ω → mi i t ω ≤ mstar) → ∀ t, live t ω →
        let td := M3.dampingTime hr sIn t
        -- (7.48)
        ENNReal.ofReal (mi i t ω) ≤
          ENNReal.ofReal (Real.exp (-101 * td) * mi i sIn ω + (1 - Real.exp (-101 * td)) / 101 * (10 * mstar + ε₃)) +
            M3.dampedSup Yi sIn σ ω ∧
        -- (7.49)
        ENNReal.ofReal (mi i t ω) ≤
          ENNReal.ofReal (mi i sIn ω + 10 / 101 * mstar + 1 / 101 * ε₃) + M3.dampedSup Yi sIn σ ω ∧
        -- the damping time and a full doubling
        td = 2 * Real.log (h t / h₀) ∧ (h t = 2 * h₀ → Real.exp (-101 * td) = 2 ^ (-202 : ℤ))

end QD.M3Moment
