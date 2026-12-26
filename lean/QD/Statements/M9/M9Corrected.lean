module

public import QD.Defs.M9.Event
public import QD.Defs.M9.Removal

/-!
# Lemma 14.16 (continuation of the corrected matrix on a subcube): the exact statement
-/

@[expose] public section

open MeasureTheory
open scoped Matrix ENNReal NNReal ComplexConjugate ComplexOrder

namespace QD.M9Corrected

/-- **Lemma 14.16** (setting §14.11; proof Lemma 14.16).

Clause map (paper clause; Lean form; difference and reason):

* Setting "Fix `j ≥ 1` and assume Theorem 3.3 at every preceding level. `J_- = J_{j-1}`, `τ = J^{-2}`,
  `Θ_sel = C_sel log J`": `1 ≤ j`, `IH(j)`, `QD.selTheta`; prefix Σ, the lemma's `∃ C_cor` (before `C_G`;
  b6-b7, E1), `∀ C_G`, `∃ D₀min ∀ D₀` ("`D₀` via Lemma 14.12"),
  `∀ C_𝖺 C_𝖾`, `∀ C_sel > 0` (it enters only the probability; the proof needs `Θ_sel ≤ J_-`, true for large `M`); `o_M(1)` as
  `∀ ε > 0`; "(11.17) holds from `J_-` at all the chosen orders": `∀ q₁ ≥ 1`; then `∃ M₀`.
* "On each prescribed subcube": the full cube `cube a₀ n` with `J^{90} ≤ n ≤ J^{B³}` (a datum's cube), a site `x` of it, the
  subcube `Λ = QD.inwardSubcube a₀ n x ⌈J^{80}⌉` ("of side `⌈J^{80}⌉` centered there and shifted inwards"), with "the same Gaussian
  paths inside": `H^Λ_s = QD.hermitianBM (walkMatrix c Λ) W s` (same law as the paper's completion at the
  artificial faces, agreeing in the interior). "a grid of level `j` on the subcube": `IsGridOfLevel (ellOf J) Λ 𝒢` (the agreement
  with the prescribed grid away from the cuts is not needed by the conclusions); `E ∈ I_j`.
* "a correction `V` as in (14.7) chosen at `s_{J_-}`": `∃ Vsel`, a function of the matrix `H^Λ_{s_{J_-}}` ("measurable in
  `H^Λ_{s_{J_-}}`", Lemma 14.6; `Measurable Vsel`), `V = Vsel(H^Λ_{s_{J_-}})`.
* "outside probability `e^{-4Θ_sel} + exp(-J_-^{0.00002})` … gives a shifted resolvent `G̃` of `H^Λ_{s_J} - V` on that subcube at
  `E` with …": `P {¬ ∃ g̃, CorrEv (H^Λ_{s_J}) V g̃} ≤ e^{-4Θ_sel} + exp(-J_-^{0.00002})`.
* The conclusions of Lemma 14.16 (`CorrEv`, the same predicate as in `QD.M9Corrected.Stmt`): `V` is a correction as in
  (14.7) (`QD.IsSmallCorrection B_s J_- V`), `g̃` the positive branch of `H - V` at `E`, (14.26) with constant
  `C_cor`, `o_M(1)` as `≤ ε`, displacement errors `≤ ε`, (11.17) from `J_-` at order `q₁` (`h = τ^{-1/2} = J`), and the
  (G2) quantities on boxes of sides at least `ℓ_{J_-}` at most `𝖺_{j-1} + C_cor J_-^{-0.1}`. `1 + τX̃⁺(1 - S)` invertible.

Not vacuous: as `QD.Induction.Stmt`; `V = 0` is a correction.

Uses: Lemma 14.20 (Step 1), Lemma 14.17, Lemma 14.18 (their hypotheses). Words of the proof: Lemma 14.6 with
`u = Θ_sel` (probability `> 1/4` from `IH`), Proposition 11.1 from `J_-` (`exp(-J_-^{0.00002})`), Proposition 11.6, Lemma 14.12
((14.16)), Lemma 5.15 (change of grid), Lemma 14.3. -/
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
  ∃ Ccor : ℝ,
  ∀ CG : ℝ,
  ∃ D₀min : ℝ, ∀ D₀ : ℝ, D₀min ≤ D₀ →
  ∀ Ca Ce : ℝ, 0 ≤ Ce →
  ∀ Csel : ℝ, 0 < Csel →
  ∀ ε : ℝ, 0 < ε → ∀ q₁ : ℝ, 1 ≤ q₁ →
  ∃ M₀ : ℕ, ∀ M : ℕ, M₀ ≤ M →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
  ∀ j : ℕ, 1 ≤ j →
    InductionHypothesis (Set.Icc a b) Cpr p.ν₀ Cemp p.q₀ p.B p.γ₃ CG Cbulk Ca Ce D₀ M c P W j →
  ∀ (a₀ : Fin 3 → ℤ) (n : ℕ), lengthJ M p.B j ^ (90 : ℝ) ≤ n → (n : ℝ) ≤ lengthJ M p.B j ^ (p.B ^ 3) →
  ∀ x : Fin 3 → ℤ, x ∈ cube a₀ n →
    let Λ := inwardSubcube a₀ n x ⌈lengthJ M p.B j ^ (80 : ℝ)⌉₊
  ∀ E : ℝ, E ∈ intervalJ (Set.Icc a b) M p.B Cbulk j →
  ∀ 𝒢 : Finpartition Λ, IsGridOfLevel (ellOf (lengthJ M p.B j)) Λ 𝒢 →
    let S := walkMatrix c Λ
    let J := lengthJ M p.B j
    let Jm := lengthJ M p.B (j - 1)
    let s := timeOf J
    let τ := tauOf J
    let 𝒬 := cellAverage 𝒢
    let m := mscBoundary E
    -- the conclusions of Lemma 14.16 for the correction `V` and the branch `gt` of `H - V`
    let CorrEv : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ → (Λ → ℂ) → Prop :=
      fun H V gt =>
        let Gt := shiftedResolvent (H - V) S s (E : ℂ) gt
        let Xp := twoRes Gt Gtᴴ
        let Xpp := twoRes Gt Gt
        let a' := errorBoundA M p.B Ca (j - 1) + Ccor * Jm ^ (-0.1 : ℝ)
        IsSmallCorrection p.Bs Jm V ∧ IsPositiveBranch (H - V) S s E gt ∧
        IsUnit (1 + (τ : ℂ) • (Xp * (1 - cplx S))) ∧
        relNorm (realU S 𝒬 s E gt) (realC S 𝒬 s E gt Gt - realU S 𝒬 s E gt) ≤
          ENNReal.ofReal (errorBoundE M p.B Ce p.γ₃ (j - 1) + Ccor * (Jm ^ (-0.1 : ℝ) + J ^ (-0.4 : ℝ))) ∧
        matOpNorm (transfer S τ Xp - (transfer S τ Xp)ᵀ) ≤ Ccor * (J ^ (-p.γ₂) + Jm ^ (-0.1 : ℝ)) ∧
        τ * matOpNorm (Xp - walkKernel S s m (conj m)) ≤ ε ∧
        τ * matOpNorm (Xpp - walkKernel S s m m) ≤ Ccor * ((Jm / J) ^ 2 + Jm ^ (-0.1 : ℝ)) ∧
        (∀ k : Fin 3, displacementError τ 0 k Xp (walkKernel S s m (conj m)) ≤ ε) ∧
        (∀ x y : Λ, matOpNorm (block Gt x y) ≤ Jm ^ (25 : ℝ) * profile Cpr q₁ J x.1 y.1) ∧
        ∀ Q ⊆ Λ, IsBoxWithSidesAtLeast (ellOf Jm) Q → rmsDeviation Q gt m ≤ a' ∧ ExcessesAtMost Cemp a' Q Gt gt
    ∃ Vsel : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Measurable Vsel ∧
      P {ω | ¬ ∃ gt : Λ → ℂ, CorrEv (hermitianBM S W s.toNNReal ω)
          (Vsel (hermitianBM S W (timeOf Jm).toNNReal ω)) gt} ≤
        ENNReal.ofReal (Real.exp (-4 * selTheta Csel J) + Real.exp (-(Jm ^ (0.00002 : ℝ))))

end QD.M9Corrected
