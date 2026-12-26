module

public import QD.Lib.RandomTwo.TheoremTwo
public import QD.Lib.DiagMixture
public import QD.Statements.Main
public import QD.Statements.RandomLocal
public import QD.Statements.P1.Boundaryvalues
public import QD.Statements.P1.Coefficients
public import QD.Statements.P1.Evolution
public import QD.Statements.P1.Onelength
public import QD.Statements.P1.Preparations
public import QD.Statements.P1.DMIndepClaim
public import QD.Statements.P1.DMScalarClaim
public import QD.Statements.P1.AhomConstantClaim
public import QD.Statements.P1.MscEquationClaim
public import QD.Statements.Exist.ExistHamLaw
public import QD.Statements.Background.WeakMomentConvergence
public import UnboundedSpectral.Statements.BorelCalculusAlgebra
public import UnboundedSpectral.Statements.BorelCalculusConvergence
public import UnboundedSpectral.Statements.BorelCalculusExists
public import UnboundedSpectral.Statements.BorelCalculusFourier
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.BorelCalculusUnique
public import UnboundedSpectral.Statements.EssSelfAdjointCriterion
public import UnboundedSpectral.Statements.MultiplicityEquivalence
public import UnboundedSpectral.Statements.PurelyACCriterion
public import UnboundedSpectral.Statements.PurelyACOfBoundedResolvent
public import UnboundedSpectral.Statements.SpectralMeasureExists
public import UnboundedSpectral.Statements.SpectralMeasureUnique
public import UnboundedSpectral.Statements.SpectralSupport
public import UnboundedSpectral.Statements.StieltjesInversion
public import UnboundedSpectral.Statements.StoneFormula
public import UnboundedSpectral.Statements.UnitaryGroup

/-!
# Theorem 1 from the inputs

Target: `QD.Main.proof : (28 inputs) → QD.Main.Stmt`.

Map of the paper's proof (§4, §4.1, proof of Theorem 1) onto the inputs:
* "Theorem 1 is the case `c_xy = κ` of Theorem 2": `QD.AhomConstantClaim.Stmt` gives (C1)–(C3) for
  `δ_{constCond κ}` with `c_* = κ`, `R = 1`; (1.1) ⇒ (H) with the constant field; `ā = κ Id_3`.
* Theorem 2 with its matrix `D = (2v_*/ρ_M) a_M`: library `QD.Lib.RandomTwo.exists_theorem_two`
  (a helper of Theorem 2), from Boundaryvalues, Coefficients,
  Evolution, Preparations, WeakMomentConvergence and eight UnboundedSpectral inputs. It gives `C > 0`, the bounds on an
  interval containing `I`, `IsDiffusionMatrix P Φ E (D E)` for every a.s. family of calculi, and clauses (i)–(iii) of
  Theorem 2 on `I`.
* `d_M(E) := D_M(E)₀₀`. Positivity: `C⁻¹ Id ⪯ D` (1.4). Hölder and the rate `|d_M - κ√(4-E²)| ≤ C M^{-1/3}`: the
  `(0,0)` entry is bounded by the operator norm (`QD.Lib.DiagMixture`), with `ā = κ Id_3`.
* Symmetry, "`𝒟_M(E) = d_M(E) Id_3`" (§4.1): `QD.DMScalarClaim.Stmt`, applied with a family `Φ₀` of calculi
  chosen from the a.s. existence clause. Then clause (ii) of Theorem 2 is clause (ii) of Theorem 1 (the mixture depends on
  `D` on `I` only), and `2 Tr D_M = 6 d_M` (proof of Theorem 1) gives clause (iii).

Unused inputs: `QD.RandomLocal.Stmt` (its `D` carries no `IsDiffusionMatrix`, so the library bundle is used instead),
`QD.Onelength.Stmt`, `QD.DMIndepClaim.Stmt`, `QD.ExistHamLaw.Stmt`, `QD.MscEquationClaim.Stmt`, and
`BorelCalculusConvergence`, `BorelCalculusExists`, `EssSelfAdjointCriterion`, `MultiplicityEquivalence`,
`PurelyACOfBoundedResolvent`, `SpectralMeasureExists`, `SpectralMeasureUnique`, `StieltjesInversion`.
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Main

/-- `D = D₀₀ Id_3` on `I` for the Wegner Hamiltonian, by `DMScalarClaim` with a family of calculi chosen from the
almost
sure existence clause (§4.1). -/
theorem eq_smul_one_of_scalar (hScal : QD.DMScalarClaim.Stmt) {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 12) {M : ℕ}
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → Mat M}
    (hW : IsWegnerHamiltonian κ M P H) {a b : ℝ} (ha : -2 < a) (hb : b < 2) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hex : ∀ᵐ w ∂P, ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ)
    (hdiff : ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
      ∀ E ∈ Set.Icc a b, IsDiffusionMatrix P Φ E (D E)) :
    ∀ E ∈ Set.Icc a b, D E = D E 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  classical
  set Φ₀ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun w =>
    if h : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ then h.choose else 0
  have hΦ₀ : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ₀ w) := by
    filter_upwards [hex] with w hw
    simp only [Φ₀, dite_eq_left hw]
    exact hw.choose_spec
  intro E hE
  exact hScal κ hκ hκ' M Ω P H hW Φ₀ hΦ₀ E (by linarith [hE.1]) (by linarith [hE.2]) (D E) (hdiff Φ₀ hΦ₀ E hE)

/-- `∫_I 2 Tr D dμ = 6 ∫_I D₀₀ dμ` when `D = D₀₀ Id_3` on `I` (proof of Theorem 1). -/
theorem integral_two_trace_eq {a b : ℝ} {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hD : ∀ E ∈ Set.Icc a b, D E = D E 0 0 • (1 : Matrix (Fin 3) (Fin 3) ℝ)) (μ : Measure ℝ) :
    ∫ s in Set.Icc a b, 2 * (D s).trace ∂μ = 6 * ∫ s in Set.Icc a b, D s 0 0 ∂μ := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Icc fun s hs => ?_
  conv_lhs => rw [hD s hs]
  simp [Matrix.trace_smul]
  ring

end QD.Main

open QD.Main in
/-- **Theorem 1**, proof §4. -/
theorem QD.Main.proof : QD.Boundaryvalues.Stmt → QD.Coefficients.Stmt → QD.Evolution.Stmt → QD.Onelength.Stmt →
    QD.Preparations.Stmt → QD.RandomLocal.Stmt → QD.DMIndepClaim.Stmt → QD.DMScalarClaim.Stmt →
    QD.AhomConstantClaim.Stmt → QD.ExistHamLaw.Stmt → QD.MscEquationClaim.Stmt → QD.WeakMomentConvergence.Stmt →
    UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.BorelCalculusConvergence.Stmt →
    UnboundedSpectral.BorelCalculusExists.Stmt → UnboundedSpectral.BorelCalculusFourier.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    UnboundedSpectral.EssSelfAdjointCriterion.Stmt → UnboundedSpectral.MultiplicityEquivalence.Stmt →
    UnboundedSpectral.PurelyACCriterion.Stmt → UnboundedSpectral.PurelyACOfBoundedResolvent.Stmt →
    UnboundedSpectral.SpectralMeasureExists.Stmt → UnboundedSpectral.SpectralMeasureUnique.Stmt →
    UnboundedSpectral.SpectralSupport.Stmt → UnboundedSpectral.StieltjesInversion.Stmt →
    UnboundedSpectral.StoneFormula.Stmt → UnboundedSpectral.UnitaryGroup.Stmt → QD.Main.Stmt := by
  intro hBV hcoef hEvo _ hPrep _ _ hScal hAhom _ _ hWMC hAlg _ _ hFour hMeas hUnq _ _ hAC _ _ _ hSupp _ hStone hUni
    κ hκ hκ' a b ha hab hb
  obtain ⟨hadm, hwc, hhom⟩ := hAhom κ hκ hκ'
  obtain ⟨M₀, C, hC, hM⟩ := QD.Lib.RandomTwo.exists_theorem_two hBV hcoef hEvo hPrep hWMC hAlg hFour hMeas hUnq hAC
    hSupp hStone hUni (hadm 1 le_rfl) ha hab hb
  obtain ⟨hδ0, -, -, -, -, -⟩ := QD.Lib.RandomTwo.delta0_spec ha hb
  have hsub : Set.Icc a b ⊆ Set.Icc (a - 2 * QD.Lib.RandomTwo.delta0 a b) (b + 2 * QD.Lib.RandomTwo.delta0 a b) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨M₀, C, fun M hM' => ?_⟩
  obtain ⟨D, -, -, -, -, hhol, hlo, hrate, hall⟩ := hM M hM'
  refine ⟨fun E => D E 0 0, fun E hE => ?_, ?_, fun E hE => ?_, fun Ω _ P _ H hW => ?_⟩
  · exact (inv_pos.2 hC).trans_le (QD.Lib.DiagMixture.le_apply_self_of_isLoewnerBetween (hlo E (hsub hE)) 0)
  · obtain ⟨K, α, h0, h1, hK⟩ := hhol
    refine ⟨K, α, h0, h1, fun s hs t ht => ?_⟩
    have h := QD.Lib.DiagMixture.abs_apply_self_le_matOpNorm (D s - D t) 0
    rw [Matrix.sub_apply] at h
    exact h.trans (hK s (hsub hs) t (hsub ht))
  · have h := QD.Lib.DiagMixture.abs_apply_self_le_matOpNorm (D E - Real.sqrt (4 - E ^ 2) • κ • 1) 0
    have he : (D E - Real.sqrt (4 - E ^ 2) • κ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 0 0 =
        D E 0 0 - κ * Real.sqrt (4 - E ^ 2) := by
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
      ring
    rw [he] at h
    exact h.trans (hrate _ hhom E (hsub hE))
  · obtain ⟨hmap, hcond⟩ := (hwc M Ω P H).1 hW
    obtain ⟨hdiff, hblock⟩ := hall Ω P _ H hmap hcond
    have hscal := eq_smul_one_of_scalar hScal hκ hκ' hW ha hb (hblock.mono fun w hw => hw.2.2.1)
      fun Φ hΦ E hE => hdiff Φ hΦ E (hsub hE)
    filter_upwards [hblock] with w hw
    refine ⟨hw.1, hw.2.1, hw.2.2.1, fun Φ hΦ => ⟨(hw.2.2.2 Φ hΦ).1, fun ψ hψ hn μ hμ => ?_,
      fun F hF hFs ψ hψ μ hμ => ?_⟩⟩
    · rw [← QD.Lib.DiagMixture.gaussianMixture_congr measurableSet_Icc hscal]
      exact (hw.2.2.2 Φ hΦ).2.1 ψ hψ hn μ hμ
    · rw [← integral_two_trace_eq hscal]
      exact (hw.2.2.2 Φ hΦ).2.2 F hF hFs ψ hψ μ hμ
