module

public import QD.Defs.M9.Event

/-!
# Lemma 14.3 (estimates at earlier lengths): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Earlier

/-- **Lemma 14.3** (setting §14.3; proof Lemma 14.3).

Clause map (paper clause; Lean form; difference and reason):

* Setting "Fix `j ≥ 1` and assume Theorem 3.3 at every level below `j`": `1 ≤ j`, `QD.InductionHypothesis … j`;
  prefix Σ of `QD.Induction.Stmt`, then `∀ C_G`, `∃ D₀min ∀ D₀ ≥ D₀min`, `∀ C_𝖺 C_𝖾`.
* `o_M(1)`: `∀ ε > 0` before `M₀`. The order of (11.17) ("holds with initial length `J_i`", Proposition 11.6 "fix
  `q₁ ≥ 1`"): `∀ q₁ ≥ 1` before `M₀` (the further family of that order is internal to the proof).
* "`i < j`, `J_i^{90} ≤ n' ≤ J_i^{B³}`, `E' ∈ I_i`, `(n')^{-2} ≤ η ≤ J_i^{-10}`; a prescribed `E' + iη` on a cube of side `n'`":
  deterministic `Λ'` with `IsCubeOfSide Λ' n'`, `z = E' + iη`; "a fixed grid of level `i`": `IsGridOfLevel (ellOf J_i) Λ' 𝒢`.
* "outside probability `3(n')^{-D₀}`": `P {¬ Concl} ≤ 3(n')^{-D₀}`.
* `Concl`, "from `s_{J_i}` to time one": for every time `s ∈ [s_{J_i}, 1]` and every upper solution `g` at `z` of `H^{Λ'}_s`
  (unique by Proposition 5.1; stated for every one), with `G = G_s(z)`, `τ = 1 - s`, `h = (τ + η)^{-1/2}` (`QD.heightLength`):
  - the conjugate distance `𝖽(z, z̄) ≤ ε` on `𝒢` (`QD.distFromWalk`) and the repeated distance `(τ + η)‖X⁺⁺ - K⁺⁺‖ ≤ ε`
    (`QD.distSame`);
  - the root mean square of `g - msc(z)` on every product box of sides at least `2J_i + 2` is at most `ε`;
  - `J_i^{-1} Id ⪯ (Im G)_{xx} ⪯ J_i Id`;
  - "At `h ≥ J_i^{40}` the displacement errors are `o_M(1)`": `h ≥ J_i^{40} → displacementError ≤ ε`;
  - (11.17) with initial length `J_i`, also under `h ≥ J_i^{40}` (Proposition 11.6: "at every time with `h ≥ J^{40}`"):
    `‖G_{xy}‖ ≤ J_i^{25} p_h(x, y)`, `p_h` of order `q₁` (`QD.profile Cpr q₁ h`).
  the existence of the upper solution at every such time (`∃ g`), which the paper's quantities presuppose.

Not vacuous: as `QD.Induction.Stmt`; cubes of side `⌈J_i^{90}⌉` and grids of level `i` exist.

Uses: Lemma 14.4 (§14.3, through the choice of `J_-`), Lemma 14.16 (continuation from `J_-`), Lemma 14.21/
`M9PrecedingClaim`. Words of the proof: (G5) for the datum with `Z = {E' + iη}`; conditioning at `s_{J_i}` in Proposition 11.1;
Proposition 11.6 (block change `J_i^{-1/4}`); (G1), (G2); Lemma 14.2; Proposition 12.1 from `E' + iη` to `E'`; bounded
derivative
of `msc`; failure of the datum plus `exp(-J_i^{0.00003})`; `log n' ≤ B³ log J_i`. -/
def Stmt : Prop :=
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∃ Cpr₀ Cbulk₀ : ℝ, ∀ Cpr Cbulk : ℝ, Cpr₀ ≤ Cpr → Cbulk₀ ≤ Cbulk →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ,
  ∀ ε : ℝ, 0 < ε → ∀ q₁ : ℝ, 1 ≤ q₁ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ i : ℕ, i < j →
    let Ji := lengthJ M p.B i
  ∀ (Λ' : Finset (Fin 3 → ℤ)) (n' : ℕ), IsCubeOfSide Λ' n' → Ji ^ (90 : ℝ) ≤ n' → (n' : ℝ) ≤ Ji ^ (p.B ^ 3) →
  ∀ E' : ℝ, E' ∈ intervalJ (Set.Icc a b) M p.B Cbulk i →
  ∀ η : ℝ, (n' : ℝ) ^ (-2 : ℝ) ≤ η → η ≤ Ji ^ (-10 : ℝ) →
  ∀ 𝒢 : Finpartition Λ', IsGridOfLevel (ellOf Ji) Λ' 𝒢 →
    let S := walkMatrix c Λ'
    let z : ℂ := ⟨E', η⟩
    let Concl : Ω → Prop := fun ω =>
      ∀ s : ℝ, timeOf Ji ≤ s → s ≤ 1 →
        let H := hermitianBM S W s.toNNReal ω
        (∃ g : Λ' → ℂ, IsUpperSolution H S s z g) ∧
        ∀ g : Λ' → ℂ, IsUpperSolution H S s z g →
          let G := shiftedResolvent H S s z g
          let h := heightLength (1 - s) η
          distFromWalk S (cellAverage 𝒢) s z (conj z) (scStieltjes z) (scStieltjes (conj z)) g (fun x => conj (g x))
              (twoRes G Gᴴ) ≤ ENNReal.ofReal ε ∧
          distSame (1 - s) η (twoRes G G) (walkKernel S s (scStieltjes z) (scStieltjes z)) ≤ ε ∧
          (∀ Q ⊆ Λ', IsBoxWithSidesAtLeast (2 * Ji + 2) Q → rmsDeviation Q g (scStieltjes z) ≤ ε) ∧
          (∀ x : Λ', Matrix.PosSemidef (matImPart (block G x x) - ((Ji⁻¹ : ℝ) : ℂ) • 1) ∧
            Matrix.PosSemidef ((Ji : ℂ) • 1 - matImPart (block G x x))) ∧
          (Ji ^ (40 : ℝ) ≤ h → (∀ k : Fin 3,
            displacementError (1 - s) η k (twoRes G Gᴴ) (walkKernel S s (scStieltjes z) (scStieltjes (conj z))) ≤ ε) ∧
          ∀ x y : Λ', matOpNorm (block G x y) ≤ Ji ^ (25 : ℝ) * profile Cpr q₁ h x.1 y.1)
    P {ω | ¬ Concl ω} ≤ ENNReal.ofReal (3 * (n' : ℝ) ^ (-D₀))

end QD.M9Earlier
