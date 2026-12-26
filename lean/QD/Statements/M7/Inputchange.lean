module

public import QD.Defs.M6.Initial
public import QD.Defs.M7.Continuation
public import QD.Defs.M3.Band

/-!
# Proposition 12.3 (Change of the input): the exact statement
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal ENNReal

namespace QD.Inputchange

/-- **Proposition 12.3** (gloss §12.2; proof Proposition 12.3).

Clause map (paper clause; Lean form; difference and reason):

* Setting ("We return to `s = s_J` and `τ = J^{-2}` ... We keep the spectral parameters, the averaging grids and `S` fixed"):
  the §11 setting of `QD.Propagation.Stmt` at the time `s_J` only (cube, field with (C3), `M6.IsInitialSetup`, grid `𝒢` of
  diameter `≤ C_grid J`, parameters `U` at `η = 0` or `η > 0`); the constant chain of Definition 10.2 up to `μ₀` (the proof uses
  `μ₀` small), then `ν₀`.
* "Assume the initial estimate of Definition 10.2 with `μ ≤ μ₀` for a range-one Hermitian input": `M6.InitialEstimateUpper` /
  `M6.InitialEstimateReal` for `H` (which contain Hermitian and range one).
* "Let `B₀ ≥ 10⁶(q₀+201)` and change the input by a range-one Hermitian matrix of norm at most `J^{-B₀}`": `H₂ = H + V`, `V`
  Hermitian, `IsRangeOne V`, `‖V‖ ≤ J^{-B₀}`. "For large `J`": `∃ J₀` after `B₀`.
* "the branch persists": upper solutions for `H₂` at each `z ∈ U`, resp. the positive branch at `E`.
* "Every quantity bounded in that definition ... changes by at most `J^{-100}` in its normalized units" (gloss §12.2: "For the
  profile the change is measured after division by `p_J`, and for the empirical tests in the indicated normalized `L^{1000}`
  norms"): for every old solution and every new solution (unique by Proposition 5.1), `‖H₂‖ - ‖H‖`; `‖g' - g‖_∞`;
  `‖(G' - G)_{xy}‖ / p_J(x,y)` (order `q₀`); `‖Im G'_{xx} - Im G_{xx}‖`; the two excess norms on every box of sides `≥ J`; the
  displacement errors; at `η = 0` the relative error, the cell root mean squares; each change `≤ J^{-100}`.
* "and every relative distance of Section 5": the distance between the old and the new data of every pair, `distOpp`
  (opposite signs, `Δ, v_*` of the pair) and `distSame` (equal signs), at most `J^{-100}`; at `η = 0` also
  `M7.realDataDiff` (`‖[𝒞]‖_τ + ‖[T]‖ + ‖[𝓕]‖`). This controls the change of each distance to the reference by the triangle
  inequality.
* "At a real parameter the two deterministic continuations differ in `𝓕` by at most `CJ^{-100}` in operator norm for every remaining
  time `0 < τ' ≤ τ`": `‖𝓕_{τ'}(𝒴') - 𝓕_{τ'}(𝒴)‖ ≤ CJ^{-100}` with `𝒴 = continuation S (τ - τ') X⁺`. Added: the
  continuation and transfer inverses exist.

Uses: Lemma 14.6 (Lemma 14.16, correction at `s_J`).

Not vacuous: `V = 0`.

Words of the proof: relaxed bounds (12.5), implicit function theorem; exponential conjugation (slope `cJ^{-4}`);
truncated Neumann series; (12.6), (12.7) via `M7bTraceEndsClaim`; per-root cancellations; (6.27),
(6.26); (5.48); Lemma 5.14; `M7aFourierCutoffClaim`. -/
def Stmt : Prop :=
  ∀ cstar : ℝ, 0 < cstar → cstar ≤ 1 / 12 →
  ∀ a b : ℝ, -2 < a → a ≤ b → b < 2 →
  ∀ Cpr : ℝ, 1 ≤ Cpr → ∀ Cgrid : ℝ, 0 < Cgrid → ∀ Cemp : ℝ, 0 < Cemp →
  ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
  ∃ Cd₀ : ℝ, ∀ Cd : ℝ, Cd₀ ≤ Cd → 100 ≤ Cd →
  ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
  ∃ μ₀ : ℝ, 0 < μ₀ ∧ μ₀ ≤ 1 ∧
  ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
  ∀ B₀ : ℝ, (10 : ℝ) ^ (6 : ℕ) * ((q₀ : ℝ) + 201) ≤ B₀ →
  ∃ C J₀ : ℝ, 0 < C ∧ ∀ M : ℕ, ∀ J : ℝ, J₀ ≤ J →
  ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
  ∀ Λ : Finset (Fin 3 → ℤ), IsCubeOfSide Λ n →
  ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
  ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
  ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
  ∀ H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, V.IsHermitian → IsRangeOne V → matOpNorm V ≤ J ^ (-B₀) →
    let S := walkMatrix c Λ
    let 𝒬 := cellAverage 𝒢
    let sJ := timeOf J
    let τ := tauOf J
    let H₂ := H + V
    let Gof : Matrix (Λ × Fin M) (Λ × Fin M) ℂ → ℂ → (Λ → ℂ) → Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
      fun H z g => shiftedResolvent H S sJ z g
    -- the changes of the quantities of Definition 10.2 for one parameter, from `(H, g)` to `(H₂, g')`
    let Changes : ℂ → ℂ → (Λ → ℂ) → (Λ → ℂ) → Prop := fun z mz g g' =>
      |matOpNorm H₂ - matOpNorm H| ≤ J ^ (-100 : ℝ) ∧
      (∀ x, ‖g' x - g x‖ ≤ J ^ (-100 : ℝ)) ∧
      (∀ x y, matOpNorm (block (Gof H₂ z g' - Gof H z g) x y) ≤ J ^ (-100 : ℝ) * profile Cpr q₀ J x.1 y.1) ∧
      (∀ x, matOpNorm (matImPart (block (Gof H₂ z g') x x) - matImPart (block (Gof H z g) x x)) ≤ J ^ (-100 : ℝ)) ∧
      (∀ Q ⊆ Λ, IsBoxWithSidesAtLeast J Q →
        |excessNorm Q Cemp (fun x => matOpNorm (block (Gof H₂ z g') x x)) -
            excessNorm Q Cemp (fun x => matOpNorm (block (Gof H z g) x x))| ≤ J ^ (-100 : ℝ) ∧
        |excessNorm Q Cemp (fun x => ((g' x).im)⁻¹) - excessNorm Q Cemp (fun x => ((g x).im)⁻¹)| ≤ J ^ (-100 : ℝ)) ∧
      (∀ i : Fin 3,
        |displacementError τ z.im i (twoRes (Gof H₂ z g') (Gof H₂ z g')ᴴ) (walkKernel S sJ mz (conj mz)) -
          displacementError τ z.im i (twoRes (Gof H z g) (Gof H z g)ᴴ) (walkKernel S sJ mz (conj mz))| ≤
          J ^ (-100 : ℝ))
    -- upper parameters
    (∀ η : ℝ, 0 < η → ∀ U : List ℂ, M6.IsInitialParams J n U → (∀ z ∈ U, z.im = η) → (∀ z ∈ U, z.re ∈ Set.Icc a b) →
      M6.InitialEstimateUpper S Cpr ν₀ Cemp q₀ J μ 𝒢 U H →
      (∀ z ∈ U, ∃ g' : Λ → ℂ, IsUpperSolution H₂ S sJ z g') ∧
      ∀ gU gU' : ℂ → Λ → ℂ, (∀ z ∈ U, IsUpperSolution H S sJ z (gU z)) → (∀ z ∈ U, IsUpperSolution H₂ S sJ z (gU' z)) →
        (∀ z ∈ U, Changes z (scStieltjes z) (gU z) (gU' z)) ∧
        ∀ z₁ ∈ U, ∀ z₂ ∈ U,
          distOpp S 𝒬 τ (specGap z₁ (conj z₂)) (vStarPair (scStieltjes z₁) (scStieltjes (conj z₂)))
              (traceGap (gU' z₁) fun x => conj (gU' z₂ x)) (twoRes (Gof H₂ z₁ (gU' z₁)) (Gof H₂ z₂ (gU' z₂))ᴴ)
              (traceGap (gU z₁) fun x => conj (gU z₂ x)) (twoRes (Gof H z₁ (gU z₁)) (Gof H z₂ (gU z₂))ᴴ) ≤
            ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
          distSame τ η (twoRes (Gof H₂ z₁ (gU' z₁)) (Gof H₂ z₂ (gU' z₂))) (twoRes (Gof H z₁ (gU z₁)) (Gof H z₂ (gU z₂))) ≤
            J ^ (-100 : ℝ)) ∧
    -- a real parameter
    (∀ E : ℝ, E ∈ Set.Icc a b → M6.InitialEstimateReal S Cpr ν₀ Cemp q₀ J μ 𝒢 E H →
      (∃ g' : Λ → ℂ, IsPositiveBranch H₂ S sJ E g') ∧
      ∀ g g' : Λ → ℂ, IsPositiveBranch H S sJ E g → IsPositiveBranch H₂ S sJ E g' →
        let m := mscBoundary E
        let vS := vStarPair m (conj m)
        let X := twoRes (Gof H E g) (Gof H E g)ᴴ
        let X' := twoRes (Gof H₂ E g') (Gof H₂ E g')ᴴ
        let v := traceGap g fun x => conj (g x)
        let v' := traceGap g' fun x => conj (g' x)
        Changes E m g g' ∧
        IsUnit (realT 𝒬 sJ E g') ∧ IsUnit (1 + (τ : ℂ) • (X' * (1 - cplx S))) ∧
        relError S τ (realT 𝒬 sJ E g') X' ≤ relError S τ (realT 𝒬 sJ E g) X + ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        relError S τ (realT 𝒬 sJ E g) X ≤ relError S τ (realT 𝒬 sJ E g') X' + ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        (∀ Q ∈ 𝒢.parts, |rmsDeviation Q g' m - rmsDeviation Q g m| ≤ J ^ (-100 : ℝ)) ∧
        distOpp S 𝒬 τ 0 vS v' X' v X ≤ ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        distSame τ 0 (twoRes (Gof H₂ E g') (Gof H₂ E g')) (twoRes (Gof H E g) (Gof H E g)) ≤ J ^ (-100 : ℝ) ∧
        M7.realDataDiff S 𝒬 τ vS v' X' v X ≤ ENNReal.ofReal (J ^ (-100 : ℝ)) ∧
        ∀ τ' : ℝ, 0 < τ' → τ' ≤ τ →
          IsUnit (1 - ((τ - τ' : ℝ) : ℂ) • (X * cplx S)) ∧ IsUnit (1 - ((τ - τ' : ℝ) : ℂ) • (X' * cplx S)) ∧
          IsUnit (1 + (τ' : ℂ) • (continuation S (τ - τ') X * (1 - cplx S))) ∧
          IsUnit (1 + (τ' : ℂ) • (continuation S (τ - τ') X' * (1 - cplx S))) ∧
          matOpNorm (transfer S τ' (continuation S (τ - τ') X') - transfer S τ' (continuation S (τ - τ') X)) ≤
            C * J ^ (-100 : ℝ))

end QD.Inputchange
