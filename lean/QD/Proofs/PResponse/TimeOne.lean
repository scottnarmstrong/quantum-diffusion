module

public import QD.Statements.M7.Propagation
public import QD.Lib.ContMeasurable
public import QD.Lib.RangeOne
public import QD.Lib.M8Stretch.Stop
public import QD.Lib.M8Stretch.StopPath
public import QD.Lib.M9CellsTools
public import QD.Proofs.PResponse.Solve
public import QD.Lib.GoodInitial

/-!
# Proposition 17.1, Step 1 and Step 4: Proposition 11.1 from `s_J` to time one (proof of Proposition 17.1)

"Given the input at `s_J`, the later increments are fresh, and on the initial event Proposition 11.1 applies to this
list with conditional failure at most `exp(-J^{0.00002})`." and "The estimate from this starting time in Proposition 11.1 gives
`‖X_1 - 𝒴‖ ≤ CJ^{-0.1}/η`."

`time_one`: for a fixed field, upper parameters `U` (`η > 0`) and the cube input `H_s = hermitianBM S W s`, the probability that
the initial estimate holds at `s_J` but the time-one continuation clauses `QD.Lib.ContMeasurable.contClauses` (with
`b = C h(s_J)^{-0.1}`) fail is at most `exp(-J^{0.00003})`. Here Proposition 11.1 is used with `s = 1` (`s_F = 1` since
`η > 0`), `s_a = s_J`, `A = Ω` and `further = []`; at time one `G_s` is `(H_1 - z)⁻¹` whatever the trace field
(`QD.Lib.M9CellsTools.shiftedResolvent_one`), and the distances give `|Δ|‖X_1 - 𝒴‖`, `η‖X_1 - 𝒴‖` (`Solve.lean`).
-/

@[expose] public section

open MeasureTheory
open scoped NNReal Matrix ComplexConjugate

namespace QD.PResponse

/-- From `Good` of Proposition 11.1 at `s = 1`, `s_a = s_J`: the time-one continuation clauses. -/
lemma contBody_of_good {Λ : Finset Site} {M : ℕ} {S : Matrix Λ Λ ℝ} {sJ : ℝ} {U : List ℂ} {b η : ℝ} (hb : 0 ≤ b)
    (hU : ∀ z ∈ U, z.im = η) {H₀ H₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ga : ℂ → Λ → ℂ}
    (h : ∀ z₁ ∈ U, ∀ z₂ ∈ U,
      IsUnit (1 - ((1 - sJ : ℝ) : ℂ) • (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁))
        (shiftedResolvent H₀ S sJ z₂ (ga z₂))ᴴ * cplx S)) ∧
      IsUnit (1 - ((1 - sJ : ℝ) : ℂ) • (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁))
        (shiftedResolvent H₀ S sJ z₂ (ga z₂)) * cplx S)) ∧
      M7.contErrorSame S 1 sJ η (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂))
        (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ z₂ (ga z₂))) ≤ b ∧
      ∃ (𝒬 : Matrix Λ Λ ℂ) (vs : ℂ) (v va : Λ → ℂ),
        M7.contErrorOpp S 𝒬 1 sJ (specGap z₁ (conj z₂)) vs v (twoRes (matResolvent H₁ z₁) (matResolvent H₁ z₂)ᴴ) va
          (twoRes (shiftedResolvent H₀ S sJ z₁ (ga z₁)) (shiftedResolvent H₀ S sJ z₂ (ga z₂))ᴴ) ≤ ENNReal.ofReal b) :
    QD.Lib.ContMeasurable.contBody S sJ U b H₀ H₁ ga := by
  intro z₁ h₁ z₂ h₂
  obtain ⟨u₁, u₂, hs, 𝒬, vs, v, va, ho⟩ := h z₁ h₁ z₂ h₂
  refine ⟨u₁, u₂, norm_mul_sub_continuation_le_of_opp hb ho, ?_⟩
  rw [hU z₁ h₁]
  exact mul_sub_continuation_le_of_same hs

/-- **Proposition 11.1 to time one** at a fixed field (proof of Proposition 17.1). -/
theorem time_one (hprop : QD.Propagation.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12) {a b : ℝ}
    (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) {Cpr : ℝ} (hCpr : 1 ≤ Cpr) {Cgrid : ℝ} (hCg : 0 < Cgrid) {Cemp : ℝ}
    (hCemp : 0 < Cemp) :
    ∃ qStar₀ : ℕ, ∀ qStar : ℕ, qStar₀ ≤ qStar → (10 : ℝ) ^ (8 : ℕ) < (10 : ℝ) ^ (-6 : ℤ) * qStar →
    ∀ q₀ : ℕ, (10 : ℝ) ^ (13 : ℕ) * ((qStar : ℝ) + 1) < q₀ →
    ∃ μ₀ : ℝ, 0 < μ₀ ∧ ∀ ν₀ : ℝ, 0 < ν₀ → ν₀ ≤ 10 ^ (-16 : ℝ) →
    ∃ C : ℝ, 0 < C ∧ ∃ M₀ J₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ J : ℝ, J₀ ≤ J →
    ∀ n : ℕ, M6.IsInitialSetup ν₀ J n M →
    ∀ Λ : Finset (Fin 3 → ℤ), [Nonempty Λ] → IsCubeOfSide Λ n →
    ∀ c : Cond, (∀ x j, cstar ≤ c x j) → (∀ x, c.degree x ≤ 1 / 2) →
    ∀ 𝒢 : Finpartition Λ, (M3.gridDiameter 𝒢 : ℝ) ≤ Cgrid * J →
    ∀ (η : ℝ) (U : List ℂ), 0 < η → M6.IsInitialParams J n U → (∀ z ∈ U, z.im = η) →
      (∀ z ∈ U, z.re ∈ Set.Icc a b) →
    ∀ μ : ℝ, 0 < μ → μ ≤ μ₀ →
    ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
      (W : LatticeDirection M → ℝ≥0 → Ω → ℝ), IsBrownianFamily P ℱ W →
    ∀ sJ : ℝ≥0, (sJ : ℝ) = timeOf J →
      P {ω | M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q₀ J μ 𝒢 U
          (hermitianBM (walkMatrix c Λ) W sJ ω) ∧
        ¬ QD.Lib.ContMeasurable.contClauses (walkMatrix c Λ) (sJ : ℝ) U
          (C * heightLength (1 - (sJ : ℝ)) η ^ (-0.1 : ℝ)) (hermitianBM (walkMatrix c Λ) W sJ ω)
          (hermitianBM (walkMatrix c Λ) W 1 ω)} ≤
        ENNReal.ofReal (Real.exp (-(J ^ (0.00003 : ℝ)))) := by
  obtain ⟨Cdist, -, qStar₀, hq⟩ := hprop cstar hc0 hc12 a b ha hab hb Cpr hCpr Cgrid hCg Cemp hCemp
  refine ⟨qStar₀, fun qStar hqs hq8 q₀ hq₀ => ?_⟩
  obtain ⟨Cd₀, hCd⟩ := hq qStar hqs hq8
  obtain ⟨μ₀, hμ₀, -, Cfam₀, hfam⟩ := hCd (max Cd₀ 100) (le_max_left _ _) (le_max_right _ _) q₀ hq₀
  refine ⟨μ₀, hμ₀, fun ν₀ hν₀ hν₁₆ => ?_⟩
  obtain ⟨C, hC, δ, M₁, -, M₀, J₀, hmain⟩ := hfam [] (by simp) ν₀ hν₀ hν₁₆
  refine ⟨C, hC, M₀, J₀, fun M hM J hJ n hsetup Λ _ hΛ c hc hdeg 𝒢 h𝒢 η U hη hU hUη hUre μ hμ hμle Ω mΩ P ℱ W hW
    sJ hsJ => ?_⟩
  have hJ2 : (2 : ℝ) ≤ J := hsetup.1
  have hsJ1 : sJ ≤ 1 := by
    rw [← NNReal.coe_le_coe, hsJ, NNReal.coe_one, timeOf]
    have : 0 ≤ J ^ (-2 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hsF : ((1 : ℝ≥0) : ℝ) = M7.finalTime n η := by
    rw [NNReal.coe_one, M7.finalTime, ite_eq_right hη.ne']
  have hBI : IsBrownianInterval ℱ (walkMatrix c Λ) W (fun u ω => hermitianBM (walkMatrix c Λ) W u ω) sJ 1 := by
    refine ⟨?_, fun ω => QD.Lib.M8Stretch.isHermitian_hermitianBM _ W _ ω, fun u _ _ ω => ?_⟩
    · exact QD.Lib.M8Stretch.measurable_hermitianBM _ fun i => hW.2.2.2.1 i _
    · simp only [hermitianBM, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
      abel
  have hrange : ∀ ω, IsRangeOne (hermitianBM (walkMatrix c Λ) W sJ ω) := fun ω =>
    QD.Lib.RangeOne.isRangeOne_sum_direction _ _
  have hm := hmain M hM J hJ n hsetup Λ hΛ c hc hdeg 𝒢 h𝒢 η U (Or.inr ⟨hη, hU, hUη⟩) hUre μ hμ hμle Ω mΩ P ℱ W hW
    sJ 1 hsJ hsF (fun u ω => hermitianBM (walkMatrix c Λ) W u ω) hBI hrange sJ le_rfl hsJ1
  have hm' := hm Set.univ MeasurableSet.univ
  have : IsProbabilityMeasure P := hW.1
  rw [measure_univ, mul_one, Set.univ_inter] at hm'
  refine (measure_mono fun ω hω => ?_).trans hm'
  obtain ⟨hinit, hnot⟩ := hω
  refine ⟨?_, fun hGood => hnot ?_⟩
  · simp only [ite_eq_right hη.ne']
    exact hinit
  intro ga hga
  obtain ⟨hex, -, -, hcl⟩ := hGood
  choose! gs hgs using hex 1 hsJ1 le_rfl
  have hBr0 : ∀ z ∈ U, M4.IsStabilityBranch (hermitianBM (walkMatrix c Λ) W sJ ω) (walkMatrix c Λ) (sJ : ℝ) z (ga z) :=
    fun z hz => Or.inl (hga z hz)
  have h1s : (0 : ℝ) ≤ 1 - sJ := by
    rw [sub_nonneg, ← NNReal.coe_one, NNReal.coe_le_coe]
    exact hsJ1
  have hb0 : 0 ≤ C * heightLength (1 - (sJ : ℝ)) η ^ (-0.1 : ℝ) := by
    refine mul_nonneg hC.le (Real.rpow_nonneg ?_ _)
    unfold heightLength
    exact Real.rpow_nonneg (by linarith) _
  obtain ⟨-, -, -, -, -, -, hcont⟩ := hcl 1 hsJ1 le_rfl ga gs ga hBr0 hgs hBr0
  refine contBody_of_good hb0 hUη fun z₁ h₁ z₂ h₂ => ?_
  obtain ⟨u₁, u₂, hsame, hopp, -⟩ := hcont hsJ1 z₁ h₁ z₂ h₂
  simp only [NNReal.coe_one, QD.Lib.M9CellsTools.shiftedResolvent_one] at u₁ u₂ hsame hopp
  exact ⟨u₁, u₂, hsame, _, _, _, _, hopp hη⟩

/-- **The initial event of Proposition 11.1 from `GoodAtLevel`** ((G5) gives Definition 10.2,
`QD.Lib.GoodInitial`). -/
lemma init_of_good {Λ : Finset Site} {M : ℕ} {Cpr ν₀ Cemp q₀ B γ₃ CG μ a e E : ℝ} {c : Cond} {j : ℕ}
    {𝒢 : Finpartition Λ} {U : List ℂ} {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hJ : 1 ≤ lengthJ M B j) (hν : 0 ≤ ν₀)
    (hCpr : 0 ≤ Cpr) (hq₀ : 0 ≤ q₀) (hform : CG * (M : ℝ) ^ (-Numbers.formBoundExp) ≤ μ)
    (hsame : CG * (M : ℝ) ^ (-Numbers.sameSignExp) ≤ μ)
    (hG : GoodAtLevel Cpr ν₀ Cemp q₀ B γ₃ CG c j E 𝒢 U a e H) :
    M6.InitialEstimateUpper (walkMatrix c Λ) Cpr ν₀ Cemp q₀ (lengthJ M B j) μ 𝒢 U H := by
  obtain ⟨hH, hr, g, -, -, gZ, hsol, hcl⟩ := hG
  exact QD.Lib.GoodInitial.initialEstimateUpper_of_goodClauses hH hr hsol hcl hJ hν hCpr hq₀ hform hsame

end QD.PResponse
