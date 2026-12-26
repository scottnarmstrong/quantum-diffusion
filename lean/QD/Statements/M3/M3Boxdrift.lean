module

public import QD.Defs.M3.Data
public import QD.Defs.M3.Drift
public import QD.Defs.M3.Increments
public import QD.Defs.M4.Setting

/-!
# Lemma 7.9: the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ComplexOrder NNReal

namespace QD.M3Boxdrift

/-- **Lemma 7.9** (standing assumptions §7.1; (7.22) at §7.3;
proof Lemma 7.9, §7.4).

Standing assumptions of §7 written out as in `QD.M3Ward.Stmt`. The stochastic setting: a lattice
Brownian family `W` for `ℱ` (`QD.IsBrownianFamily`), cube directions `W_ι = W ι.toLattice`; a start `s_in` and a stopping time `σ`
of `ℱ` with `s_in ≤ σ ≤ 1` (users take `ℱ.rightCont` for exit times, `QD.BrownianRightCont`); the input `H'_t = H'_{s_in} +
∑_ι V_ι (W_ι(t) - W_ι(s_in))` with `H'_{s_in}` Hermitian and `ℱ_{s_in}`-measurable; an adapted trace field `g_t`, continuous on
the stopped interval and on the branch of Proposition 5.1 there, `G_t = G_t(z)`; `υ` a process with `0 < υ ≤ 1` ("`υ` allowed to
vary" ).

Constants: `C_V` is the constant of Lemma 7.8, here of `QD.M3Residual.Stmt`. Since `C_V` enters a hypothesis
(`32C_VR^{1000}υ ≤ 1`), the lemma is stated for every `C_V ≥ CV₀(I, c_*)` (`∃ CV₀` after `∀ cstar`): the proof uses `C_V` only
through the two box estimates, which stay true for a larger constant; a single existential `C_V` could make the hypotheses
unsatisfiable. `C_P > 0` is given (`∀ CP`). `L₀, ε₂₀` depend on `I, c_*` (standing).

The constant `C_V` of Lemma 7.8 depends on `I` and `c_*`, so `∃ CV₀` stands after `∀ cstar`, in the block `∃ CV₀ L₀ ε₂₀`.

The paper's times are `s ∈ [0, 1]` (§5.1, Proposition 5.1; horizon
proof of Lemma 5.2), and Lemma 7.8 (`QD.M3Residual.Stmt`, `s ≤ 1`) is applied at every time of the stopped interval. Without the bound
the statement is false: for `1 < t < 1 + η` all hypotheses can hold with `τ = 1 - t < 0` at a fold of the trace equation, where
`∑_ι κ_ι²` is unbounded. It gives `s_in ≤ 1` (`Ω` is nonempty,
`P` being a probability measure), so every live time lies in `[0, 1]`; for `η = 0` the positive branch already gives `t < 1`. No
other change.

Clause map (paper clause; Lean form; difference and reason):
* "Fix an upper parameter and the set `𝒜` … before the evolution": `z = E + iη` and `𝒜 ⊆ Λ` deterministic; `f = 𝟙_𝒜`.
* "assume the hypotheses of Lemma 7.8 for the conjugate pair": (7.1) with `υ_t` and (7.2) at `z`, for
  every `t ∈ [s_in, σ]` (both orientations are inside `FourthPowerHyp`; the data at `z̄` are those at `z`).
* (7.33) on `[s_in, σ]`: `‖X⁺ - K⁺_s‖ ≤ h²/16`, `‖K⁺_s‖_{1→2} ≤ C_P√h` (every column of `K⁺_s = walkKernel S s m m̄` has
  Euclidean norm `≤ C_P√h`), `32 C_V R^{1000} υ ≤ 1`.
* "With all roots included, write `d𝖰_f = 𝒜_f ds + d𝓜_f`": there are a drift `A` and martingale coefficients `κ_ι` with
  `𝖰_f(t) = 𝖰_f(s_in) + ∫_{s_in}^t A + ∑_ι ∫_{s_in}^t κ_ι dW_ι` for `t ∈ [s_in, σ]` a.s. (the Itô integral is
  `QD.IsItoIntegral` of the integrand cut to `(s_in, σ]`, `A` interval integrable). The decomposition of a continuous
  semimartingale is unique, so the existential form is the paper's; `d⟨𝓜_f⟩/ds = ∑_ι κ_ι²`.
* (7.34): `A ≤ -½h²𝖰_f + 32C_P²R⁸h|𝒜|² + 4C_VR^{1000}υh²b_f` and `∑_ι κ_ι² ≤ 8C_VR^{1000}υh²𝖰_f(b_f + 𝖰_f)` on
  `[s_in, σ]` a.s., with `b_f = QD.M3.boxMass X⁺ f`, `𝖰_f = QD.M3.boxQ h X⁺ f` at each time.
* Not included: the remark proof of Lemma 5.10 ("applies also under the preceding alternative hypotheses with the bounds supplied for all
  roots"); the statement has no users, and `M3BoxaltClaim` carries the alternative box estimates.

Uses: none (the method recurs in Lemma 13.10, which cites Lemma 7.7 and
Lemma 7.8 directly).

Not vacuous: at a large `L` the data, (7.1) with `υ = υ_*` small and (7.33) hold at `H' = 0`-type inputs on short
intervals; a Brownian family exists (`QD.Background.BrownianFamilyExists`).

Words of the paper's proof: `d(h^{-2}) = -ds`; Itô's formula with (7.20) gives (7.35); Cauchy–Schwarz and
Lemma 7.7 for the bracket; `u_j ≥ 0`, `‖Su_j‖₁ = ‖u_j‖₁ ≤ R⁴h²|𝒜|`; symmetry of the reference; Young's inequality;
Lemma 7.8, Lemma 7.7; coefficient `-1 + 3/16 + 1/4 = -9/16`. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ CV₀ L₀ ε₂₀ : ℝ, 0 < CV₀ ∧ 2 ≤ L₀ ∧ 0 < ε₂₀ ∧
  ∀ CV : ℝ, CV₀ ≤ CV → ∀ CP : ℝ, 0 < CP →
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 1 / 10 ^ 16 →
  ∀ L : ℝ, L₀ ≤ L → ∀ ε₂ : ℝ, 0 < ε₂ → ε₂ ≤ ε₂₀ →
  ∀ (n : ℕ) (Λ : Finset (Fin 3 → ℤ)), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ M : ℕ, 1 ≤ M →
  ∀ E η : ℝ, E ∈ Set.Icc a b → 0 ≤ η → η ≤ 1 →
  ∀ 𝒜 : Finset (Fin 3 → ℤ), 𝒜 ⊆ Λ →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ (sIn : ℝ≥0) (σ : Ω → ℝ≥0), IsStoppingTime ℱ (fun ω => (σ ω : WithTop ℝ≥0)) → (∀ ω, sIn ≤ σ ω) →
    (∀ ω, (σ ω : ℝ) ≤ 1) →
  ∀ (H' : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (g : ℝ≥0 → Ω → Λ → ℂ) (υ : ℝ≥0 → Ω → ℝ),
    let S := walkMatrix c Λ
    let Wc : CubeDirection Λ M → ℝ≥0 → Ω → ℝ := fun ι => W ι.toLattice
    let z : ℂ := ⟨E, η⟩
    let m : ℂ := if 0 < η then scStieltjes z else mscBoundary E
    let R := M3.lengthR L ν₀
    let h : ℝ≥0 → ℝ := fun t => heightLength (1 - t) η
    let G : ℝ≥0 → Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun t ω => shiftedResolvent (H' t ω) S t z (g t ω)
    let Xp : ℝ≥0 → Ω → Matrix Λ Λ ℂ := fun t ω => twoRes (G t ω) (G t ω)ᴴ
    let f : Λ → ℂ := indicator 𝒜
    let live : ℝ≥0 → Ω → Prop := fun t ω => sIn ≤ t ∧ t ≤ σ ω
    Measurable[ℱ sIn] (H' sIn) → (∀ ω, (H' sIn ω).IsHermitian) →
    (∀ t ω, sIn ≤ t → H' t ω = H' sIn ω + ∑ ι : CubeDirection Λ M, ((Wc ι t ω - Wc ι sIn ω : ℝ) : ℂ) • direction S ι) →
    StronglyAdapted ℱ g → (∀ ω, ContinuousOn (fun t => g t ω) (Set.Icc sIn (σ ω))) →
    StronglyAdapted ℱ υ →
    (∀ t ω, live t ω →
      M4.IsStabilityBranch (H' t ω) S t z (g t ω) ∧ 0 < υ t ω ∧ υ t ω ≤ 1 ∧
      M3.FourthPowerHyp (υ t ω) (h t) (G t ω) ∧ M3.DataBounds S t η m n L R ε₂ (G t ω) (g t ω) ∧
      -- (7.33)
      matOpNorm (Xp t ω - walkKernel S t m (starRingEnd ℂ m)) ≤ h t ^ 2 / 16 ∧
      (∀ y : Λ, √(∑ x : Λ, ‖walkKernel S t m (starRingEnd ℂ m) x y‖ ^ 2) ≤ CP * √(h t)) ∧
      32 * CV * R ^ 1000 * υ t ω ≤ 1) →
    ∃ (A : ℝ≥0 → Ω → ℝ) (κ : CubeDirection Λ M → ℝ≥0 → Ω → ℝ) (Mart : ℝ≥0 → Ω → ℝ),
      IsItoIntegral P ℱ Wc (fun ι t ω => if sIn < t ∧ t ≤ σ ω then κ ι t ω else 0) Mart ∧
      ∀ᵐ ω ∂P, ∀ t, live t ω →
        IntervalIntegrable (fun u : ℝ => A u.toNNReal ω) volume sIn t ∧
        M3.boxQ (h t) (Xp t ω) f =
          M3.boxQ (h sIn) (Xp sIn ω) f + (Mart t ω - Mart sIn ω) + timeIntegral (fun u => A u ω) sIn t ∧
        A t ω ≤ -(1 / 2) * h t ^ 2 * M3.boxQ (h t) (Xp t ω) f + 32 * CP ^ 2 * R ^ 8 * h t * (𝒜.card : ℝ) ^ 2 +
          4 * CV * R ^ 1000 * υ t ω * h t ^ 2 * M3.boxMass (Xp t ω) f ∧
        ∑ ι, κ ι t ω ^ 2 ≤ 8 * CV * R ^ 1000 * υ t ω * h t ^ 2 * M3.boxQ (h t) (Xp t ω) f *
          (M3.boxMass (Xp t ω) f + M3.boxQ (h t) (Xp t ω) f)

end QD.M3Boxdrift
