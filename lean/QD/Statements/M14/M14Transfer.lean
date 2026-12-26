module

public import QD.Defs.M14.Exterior
public import QD.Defs.M5.Linear
public import QD.Defs.M10.Coupling
public import QD.Defs.M9.Parameters
public import QD.Defs.M2.Directions

/-!
# Lemma 19.9 (Comparison on a fixed support): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix NNReal ENNReal ComplexOrder

namespace QD.M14Transfer

/-- **Lemma 19.9** (setting §19.1, §19.4; proof Lemma 19.9).

"With the probability of Lemma 19.6, on any prescribed energy mesh of polynomial size in `I'`,
`‖A‖ + ‖A^{-1}‖ + ‖ℛ‖ + ‖[Im G_{s_J}(E)]_{𝒮𝒮}‖ ≤ J^{ν₄}`, `ℛ^* Im G_{s_J}(E) ℛ ⪰ J^{-ν₄} Id`, `min_{0≤k≤l} s_min(𝒲_k(1)) ≥ ½J^{-ν₅}`.
On the same event, for a prescribed polynomial list of `E' + iη` with `n^{-2} ≤ η` and `|E' - E| + η ≤ J^{-10}`,
`‖[Im G₁(E' + iη) - Im G_{s_J}(E)]_{𝒮𝒮}‖ ≤ C_l J^{-1/4}`. The bounds of (14.1) hold on the energy mesh."

Clause map (paper clause; Lean form; difference and reason):

* Prefix as in `QD.M14Exterior.Stmt`, with the item `C_pr` of Theorem 3.3 (read by (14.1)): `∃ Cpr₀, ∀ C_pr ≥ Cpr₀` after
  `I''`, in the order of Theorem 3.3.
* `ν₄ = 1/100` and "`ν₅ > 0` with `C^el_l ν₅ + 3ν₀ < ν₄`" (§19.1): `∃ ν₅max > 0, ∀ ν₅ ∈ (0, ν₅max]` after `p` and `l`; then
  "The auxiliary exponents in the exterior and hopping estimates below are fixed after `ν₅` and before the confidence exponent":
  `∃ νe₀ > 0, ∀ ν_e ∈ (0, νe₀]` (`ν_e` occurs only in the proof; it is kept so that the order matches the paper's).
  `C_l` (the constant of (19.9)) depends on `l` and the fixed choices, not on `M`: `∃ C_l` before `D'`.
* The probability convention of §19.2 (`∀ D' ∃ M₀ C ∀ M ≥ M₀`, `C` not depending on `M`, failure `≤ CJ^{-D'}` for each prescribed energy and each test
  of a prescribed list): one mesh energy `E ∈ I'` and one listed parameter `E' + iη` per probability bound.
* "`Λ` the coupled cube of side `n = ⌈J^{800}⌉` centered within one site of `x₀`" (§19.1): `IsCubeCenteredNear`; the cube
  paths `H^Λ_{s_J}`, `H^Λ₁ = hermitianBM (walkMatrix c Λ) W` at `s_J` and `1`. `A = A(E)`, `ℛ` of Definition 19.1 for `H = H^Λ₁` (the
  comparison "on the same sample with the resolvents at time one", §19.4): `ballMatrix`, `shellLoad` of `cubeToMat H^Λ₁`;
  `𝒲_k(1) = hoppingBlock H^Λ₁ x₀ k`; `𝒮 = 𝖢 ∪ ∂⁺𝖢 = shellBall x₀ (l+1)`.
* `G_{s_J}(E)`: the shifted resolvent at every positive branch at `(s_J, E)`; **Added conclusion**: one exists. `G₁(E' + iη) =
  (H^Λ₁ - (E' + iη))^{-1}` (the shifted resolvent at time one). `A` invertible (added). `‖ℛ‖` (rectangular) is read through a
  bound `R` with `‖ℛu‖ ≤ R‖u‖` for all `u`.
* "The bounds of (14.1) hold on the energy mesh": `IsR1Bounds C_pr ν₀ q₀ J H^Λ_{s_J} G_{s_J}(E)`.

Not vacuous: as `QD.M14Exterior.Stmt`.

Uses: Proposition 19.4 ((i) by `‖A(E')^{-1}‖ ≤ L^{1/100}` and the singular values, (iii) by (19.9) and
(19.8)).

Words of the paper's proof: Step 1 `G^sc` and `G^0` agree on `𝒮` by the weighted conjugation; Step 2 Theorem 3.3 on `Λ`, (G1),
`‖G^{sc}v‖ ≤ CJ^{ν₀}‖G_{s_J}(E)v‖`, the Ward identities, Lemma 19.8; the increments to time one by Proposition 15.1; Step 3
Proposition 12.1, Proposition 5.1, Proposition 11.1 and Proposition 11.6 (`J^{-1/4}` per block). -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a'' b'' : ℝ, -2 < a'' → a'' < b'' → b'' < 2 →
  ∃ Cpr₀ : ℝ, ∀ Cpr : ℝ, Cpr₀ ≤ Cpr →
  ∃ ν₀max γ₂max : ℝ, 0 < ν₀max ∧ 0 < γ₂max ∧
  ∃ (Cemp₀ : ℝ → ℝ → ℝ → ℝ) (qStar₀ m₀ : ℝ → ℝ),
  ∀ p : M9.Params, p.Admissible →
    (∃ k : ℕ, p.qStar = k) → (∃ k : ℕ, p.m = k) → (∃ k : ℕ, p.q₀ = k) → (∃ k : ℕ, p.qMid = k) →
    p.ν₀ ≤ ν₀max → p.γ₂ ≤ γ₂max →
  ∀ Cemp : ℝ, Cemp₀ p.ν₀ p.b p.b₃ ≤ Cemp → qStar₀ Cemp ≤ p.qStar → p.qStar ≤ p.m → m₀ p.qStar ≤ p.m →
  ∀ l : ℕ,
  ∀ a' b' : ℝ, a'' < a' → a' ≤ b' → b' < b'' →
  ∃ ν₅max : ℝ, 0 < ν₅max ∧ ∀ ν₅ : ℝ, 0 < ν₅ → ν₅ ≤ ν₅max →
  ∃ νe₀ : ℝ, 0 < νe₀ ∧ ∀ νe : ℝ, 0 < νe → νe ≤ νe₀ →
  ∃ Cl : ℝ, 0 < Cl ∧
  ∀ D' : ℝ, 0 < D' → ∃ (M₀ : ℕ) (C : ℝ), ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j → ∀ E ∈ Set.Icc a' b', ∀ x₀ : Site,
    let J := lengthJ M p.B j
    let n := ⌈J ^ (800 : ℝ)⌉₊
  ∀ Λ : Finset Site, IsCubeCenteredNear x₀ n Λ →
  ∀ E' η : ℝ, (n : ℝ) ^ (-2 : ℝ) ≤ η → |E' - E| + η ≤ J ^ (-10 : ℝ) →
    let S := walkMatrix c Λ
    let sJ : ℝ≥0 := (timeOf J).toNNReal
    let Hs : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W sJ ω
    let H1 : Ω → Matrix (Λ × Fin M) (Λ × Fin M) ℂ := fun ω => hermitianBM S W 1 ω
    P {ω | ¬ ((∃ g : Λ → ℂ, IsPositiveBranch (Hs ω) S sJ E g) ∧
        ∀ g : Λ → ℂ, IsPositiveBranch (Hs ω) S sJ E g →
        let G := shiftedResolvent (Hs ω) S sJ (E : ℂ) g
        let A := ballMatrix (cubeToMat (H1 ω)) x₀ l (E : ℂ)
        let ℛ := shellLoad (cubeToMat (H1 ω)) x₀ l
        let Y := matCompress (cubeToMat (matImPart G)) (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1))
        -- (19.8)
        IsUnit A ∧
        (∃ R : ℝ, (∀ u : shellSet x₀ l × Fin M → ℂ, vecNorm2 (ℛ *ᵥ u) ≤ R * vecNorm2 u) ∧
          matOpNorm A + matOpNorm A⁻¹ + R + matOpNorm Y ≤ J ^ (1 / 100 : ℝ)) ∧
        (ℛᴴ * Y * ℛ - ((J ^ (-(1 / 100 : ℝ)) : ℝ) : ℂ) • 1).PosSemidef ∧
        (∀ k ≤ l, J ^ (-ν₅) / 2 ≤ leastSingularValue (hoppingBlock (H1 ω) x₀ k)) ∧
        -- (19.9)
        matOpNorm (matCompress (cubeToMat (matImPart
            ((H1 ω - ((E' : ℂ) + (η : ℂ) * Complex.I) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹)))
            (shellBall x₀ (l + 1)) (shellBall x₀ (l + 1)) - Y) ≤
          Cl * J ^ (-(1 / 4 : ℝ)) ∧
        -- (14.1) at the mesh energy
        IsR1Bounds Cpr p.ν₀ p.q₀ J (Hs ω) G)} ≤
      ENNReal.ofReal (C * J ^ (-D'))

end QD.M14Transfer
