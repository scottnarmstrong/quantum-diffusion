module

public import QD.Proofs.RandomLocal.TheoremThree
public import QD.Lib.AhomExistence
public import QD.Lib.AhomEnergy
public import QD.Statements.RandomLocal
public import QD.Statements.P1.Boundaryvalues
public import QD.Statements.P1.Coefficients
public import QD.Statements.P1.Evolution
public import QD.Statements.P1.Onelength
public import QD.Statements.P1.Preparations
public import QD.Statements.P1.DMIndepClaim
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
# Theorems 2 and 3 from the inputs

Target: `QD.RandomLocal.proof : Boundaryvalues → Coefficients → Evolution → Onelength → Preparations → DMIndepClaim →
ExistHamLaw → WeakMomentConvergence → (16 UnboundedSpectral inputs) →
QD.RandomLocal.Stmt`. The core of the proof is in `QD.Lib.RandomLocalCore`.

Choices (§4). `I = [a,b]`, `m_I`, `I'`, `δ₀ = m_I/12`, `F₀ = ∑_K θ((·-E_k)/δ₀)`: elementary. `M₀`: maxima of the
thresholds below. Constants of the theorem may depend on `ā` (law only), so `‖ā‖ ≤ ½` is not needed.

`ā` and the matrix (§4.1, (4.3)). Existence of `ā` (conjunct `∃ A, IsHomogenizedMatrix μc A`): library lemma
`QD.Lib.AhomExistence.exists_isHomogenizedMatrix` (no hypotheses).
`c_* ≤ ā`: `QD.Lib.AhomEnergy.le_ahomQuad_of_stationary`. `a_M, ρ_M`, Hölder, symmetric, `ρ_M > 0`, deterministic, and
`‖a_M - ā‖ + |ρ_M - 1| ≤ C M^{-0.38}`: `QD.Coefficients.Stmt` (no `J → ∞` needed), applied on
`I'' = I' + [-δ₀, δ₀]`. `D := (2 v_*/ρ_M) a_M`. `IsDiffusionMatrix P Φ E (D E)` on `I''` for every space: Coefficients'
second assertion (`AreLimitCoefficients`), by definition of `IsDiffusionMatrix`. Bounds, rate `≤ C M^{-1/3}`, Hölder:
elementary (`v_* = √(4-E²)/2`). Uniqueness of `D` across calculi/spaces: `QD.DMIndepClaim.Stmt` (also for Theorem 1).

Clause (i) (proof of Theorem 1). Random-field form of `QD.Boundaryvalues.Stmt` on `I'`: finite columns, essential
self-adjointness, existence of a calculus, `G0` (uniform limit, continuous), density `π⁻¹ Im q` of `μ_ψ` on `I'` for
finitely supported `ψ`, positivity on `k` sites and on one site. Absolute continuity: `PurelyACCriterion` (dense set
`finSupp`) or `PurelyACOfBoundedResolvent`. `I ⊆` spectrum: positive density ⇒ `μ_ψ(E-ε,E+ε) > 0` ⇒ `E ∉ resolventSet`
(`SpectralSupport`; `BorelCalculusMeasures` identifies `IsSpectralMeasureOfCalculus` with `IsSpectralMeasure`).
Multiplicity (rank of densities over `siteBasis`): cross densities by polarization = `StoneFormula` with
`G = Φ((s-z)⁻¹)` (`BorelCalculusMeasures`: resolvent), `L = π⁻¹·[Im G0]`; positive definite `kM` Gram block ⇒ rank ≥ kM
a.e. for any density family (a.e. uniqueness). `MultiplicityEquivalence` not needed.

Clause (ii) (proof of Theorem 1). `QD.Evolution.Stmt` with `F = F₀`, `D` from the core (needs `IsDiffusionMatrix` on
`tsupport F₀ ⊆ I''`), the family `Φ₀ w` chosen from Boundaryvalues' existence clause. Borel–Cantelli on the bounds
`C_M r^{-3}` (Mathlib `measure_limsup_atTop_eq_zero`, outer measure, no measurability needed). Step 1: sum over the support
of `u`; identify `π⁻¹∫ F₀² e^{-|t|q·Dq} Im G0` with `⟨u, Φ(F₀² e^{-|t|q·Dq}) u⟩` by `StoneFormula` (G0 = `IsBoundaryBlock`
limit, unique), `BorelCalculusAlgebra` (products, adjoints, `μ_{F₀u} = F₀²μ_u` also from `BorelCalculusMeasures`),
`UnitaryGroup` (`evol` unitary, group law). Step 2: density of `finSupp`, `F₀ 1_I = 1_I`, norm bounds
(`BorelCalculusAlgebra`). Step 3 and Lévy: Mathlib `ProbabilityMeasure.tendsto_iff_tendsto_charFun`,
`charFun_multivariateGaussian` (gaussianLaw = multivariateGaussian), `gaussianMixture` = bind; probability of
`posMeasure`: `QD.ExistHamLaw.Stmt` (P). Any calculus `Φ` at `w` agrees with `Φ₀ w`: `BorelCalculusUnique`.

Clause (iii) (proof of Theorem 1). Step 1: `QD.Preparations.Stmt` on `I'`, `χ = θ`, `l = 0`, `δ₀` (fourth moments ≤ `C_M`),
Borel–Cantelli, triangle inequality over `K`, unitarity. Step 2: `BorelCalculusFourier` (`Φ(F̂-transform) = ∫ ĝ e^{-iaH}`,
`F F₀ = F`), Minkowski with truncated weight. Step 3: clause (ii) for `φ/‖φ‖`, then `QD.WeakMomentConvergence.Stmt`
(`p = 2`, `q = 4`, `f = |x|²`) for the second moments; finiteness conjunct from the fourth-moment bound.

Theorem 3. `QD.Preparations.Stmt` on `I` (or `I'`) with the theorem's `χ, l` and `δ₀`; `M₁ χ l` := its
threshold (chosen by `dite` on the hypotheses). Borel–Cantelli over integer `n`. `Z_H > 0` and the `d_BL` bound against
`mixtureComparison` from the proposition; coupling `N(x₀/n, 2|t|D(λ))` vs `D(E)` through one standard Gaussian (Mathlib's
`multivariateGaussian` is the image of the standard Gaussian under `√S`; continuity of the matrix square root, uniform on
the compact `I'`, `D ≻ 0`). Second moments: Lipschitz cutoff + fourth moments `≤ C_M`. Dilation `n = ⌈R r⌉`: by the
definitions `filteredState … r t = filteredState … n t'` (`r² t = n² t'`) and `positionLaw` is the dilated image.

Unused inputs (expected): `QD.Onelength.Stmt` (Coefficients carries the `M^{-0.38}` clause), `EssSelfAdjointCriterion`,
`BorelCalculusExists` (Boundaryvalues gives a calculus), `MultiplicityEquivalence`, `SpectralMeasureExists`,
`SpectralMeasureUnique`, `StieltjesInversion`, possibly `BorelCalculusConvergence`, `PurelyACOfBoundedResolvent`.
On `I' = [a', b'] ⊋ I`, then extended by `clampD` (`DiffMatrix`).
* Clause (i): `RandomLocal/{Spectrum,Multiplicity,ClauseOne}.lean` (`clause_one`).
* Clause (ii) (`ClauseTwoAS.clause_two`):
  `QuadForm`, `Sandwich`; `PosMeasure` (`charFun_posMeasure`), `GaussMixture` (`charFun_gaussianMixture`,
  Markov kernel `mixKernel`), `Levy` (`tendstoWeakly_of_charFun`), `StepOne` (entries → quadratic forms, `scaleFilter`),
  `StepTwo` (density), `CharEstimate` (`tendsto_char`: (4.4) for one sample from Proposition 3.7's estimate),
  `Rescale` (`tendstoWeakly_posMeasure`: real times + Lévy), `BorelCantelli` (`ae_eventually_notMem_of_rpow`),
  `Choices` (`exists_cutoff`, `evol_congr`, `isSpectralMeasureOfCalculus_congr`), `DiffMatrix` (`clampD`, continuity,
  PSD), `ClauseTwo` (`clause_two_sample`), `ClauseTwoAS` (`clause_two`: a.s., every calculus, any measurable PSD `D` that is
  the diffusion matrix on `I'`).
* Clause (iii) (`ClauseThree.clause_three`: a.s., every calculus, given clause (ii) a.s., a chosen a.s.
  family `Φ₀`, and `D` measurable PSD and the diffusion matrix of `Φ₀` on `[a-δ₀, b+2δ₀]`; needs `b + 4δ₀ < 2`,
  `-2 < a - 3δ₀`, `δ₀ ≤ 1`): `Partition` (`θ`, `cutF0` = ∑ θ((·-E_k)/δ₀), = 1 on `[a,b]`), `Weight` (`wOp L`: truncated weight
  `|x|²`, `summable_of_wOp`, `norm_wOp_le_of_lintegral`), `FourthStep` (Step 1, deterministic, `fourth_step`), `FourierRep`
  (`exists_fourier_rep`, `fourier_rep_shift`), `FourthTransfer` (Step 2, `fourth_transfer`, via `BorelCalculusFourier`),
  `GaussMoment` (`integral_norm_sq_gaussianMixture`), `MomentLimit` (Step 3, `moment_limit`, via `WeakMomentConvergence`).
* Theorem 2 assembled: `TheoremTwo` (`exists_diffusion_clamped`; `theorem_two`; `ThmTwoBlock` = the a.s. block of Theorem 2;
  `delta0 a b = min 1 ((a+2)/5) ((2-b)/5)`; `exists_theorem_two`: D measurable, continuous, PSD on ℝ, bounds and
  `IsDiffusionMatrix` on `[a-2δ₀, b+2δ₀]`, and `ThmTwoBlock`; `theorem_two_bundle`: the Theorem 1 library theorem).

  Theorem 3 (`TheoremThree.theorem_three`): `LawMass` (`π_t`, `Π_t` probability measures;
calculus congruence), `Coupling` + `OneEnergy` (mixture vs one Gaussian; `d_BL` tests, triangle), `SqrtModulus` (`√(cS) = √c √S`,
uniform modulus of `λ ↦ √D(λ)`), `MomentCompare` (clamped cutoff, Gaussian covariance, `matOpNorm ≤ ∑ |entries|`),
`SecondMoment` (fourth moments, finite displacement, entries of `secondMomentMatrix`), `IntegerScale` ((4.6) and second
moments at one scale), `Dilation` (`n = ⌈R r⌉`, `t' = t r²/n²`), `ThreeScale`, `ThreeSample` (`ThreeClause` for one sample from
`PrepGood` for all large `n`), `TheoremThree` (Preparations with `δ₀ = delta0 a b`, Borel–Cantelli, `BorelCalculusUnique`).
`QD.RandomLocal.proof` (below) follows from `exists_theorem_two` + `theorem_three`; `M₁ χ l` is the
threshold of `theorem_three` chosen by `dite` on the hypotheses on `χ`.
 Unused inputs: `Onelength`, `DMIndepClaim`, `ExistHamLaw`, `BorelCalculusConvergence`, `BorelCalculusExists`,
`EssSelfAdjointCriterion`, `MultiplicityEquivalence`, `PurelyACOfBoundedResolvent`, `SpectralMeasureExists`,
`SpectralMeasureUnique`, `StieltjesInversion`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral Filter Topology
open scoped ContDiff

namespace QD.RandomLocal

open QD.Lib.RandomTwo

/-- **Theorems 2 and 3** (Theorem 2, Theorem 3). -/
theorem proof : QD.Boundaryvalues.Stmt → QD.Coefficients.Stmt → QD.Evolution.Stmt → QD.Onelength.Stmt →
    QD.Preparations.Stmt → QD.DMIndepClaim.Stmt → QD.ExistHamLaw.Stmt → QD.WeakMomentConvergence.Stmt →
    UnboundedSpectral.BorelCalculusAlgebra.Stmt → UnboundedSpectral.BorelCalculusConvergence.Stmt →
    UnboundedSpectral.BorelCalculusExists.Stmt → UnboundedSpectral.BorelCalculusFourier.Stmt →
    UnboundedSpectral.BorelCalculusMeasures.Stmt → UnboundedSpectral.BorelCalculusUnique.Stmt →
    UnboundedSpectral.EssSelfAdjointCriterion.Stmt → UnboundedSpectral.MultiplicityEquivalence.Stmt →
    UnboundedSpectral.PurelyACCriterion.Stmt → UnboundedSpectral.PurelyACOfBoundedResolvent.Stmt →
    UnboundedSpectral.SpectralMeasureExists.Stmt → UnboundedSpectral.SpectralMeasureUnique.Stmt →
    UnboundedSpectral.SpectralSupport.Stmt → UnboundedSpectral.StieltjesInversion.Stmt →
    UnboundedSpectral.StoneFormula.Stmt → UnboundedSpectral.UnitaryGroup.Stmt → QD.RandomLocal.Stmt := by
  intro hBV hcoef hEvo _ hPrep _ _ hWMC hAlg _ _ hFour hMeas hUnq _ _ hAC _ _ _ hSupp _ hStone hUni μc cstar R
    hμ a b ha hab hb
  classical
  obtain ⟨M₀, C, -, hM⟩ := exists_theorem_two hBV hcoef hEvo hPrep hWMC hAlg hFour hMeas hUnq hAC hSupp hStone hUni
    hμ ha hab hb
  obtain ⟨hδ0, -, -, -, -, -⟩ := delta0_spec ha hb
  have hsub : Set.Icc a b ⊆ Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hsub' : Set.Icc (a - delta0 a b) (b + delta0 a b) ⊆ Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨M₀, C, fun χ l => if h : ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Ioo (-1) 1 ∧ χ ≠ 0 then
    (theorem_three hPrep hMeas hUni hUnq hμ ha hab hb h.1 h.2.1 h.2.2 l).choose else 0, ?_, fun M hM' => ?_⟩
  · have : IsProbabilityMeasure μc := hμ.1
    exact QD.Lib.AhomExistence.exists_isHomogenizedMatrix
      (QD.Lib.AhomEnergy.condBounds hμ.2.1 hμ.2.2.2.2.2.2)
  obtain ⟨D, hDm, hDc, hpsd, hsym, hhol, hlo, hrate, hall⟩ := hM M hM'
  refine ⟨D, fun E hE => hsym E (hsub hE), isHolderMatOn_mono hhol hsub, fun E hE => hlo E (hsub hE),
    fun A hA E hE => hrate A hA E (hsub hE), fun Ω _ P _ c H hmap hcond => ?_⟩
  obtain ⟨hdiff, h2⟩ := hall Ω P c H hmap hcond
  unfold ThmTwoBlock at h2
  refine ⟨h2, fun χ hχ hsupp hne l hl => ?_⟩
  have hh : ContDiff ℝ ∞ χ ∧ tsupport χ ⊆ Set.Ioo (-1) 1 ∧ χ ≠ 0 := ⟨hχ, hsupp, hne⟩
  beta_reduce at hl
  rw [dite_eq_left hh] at hl
  have h3 := (theorem_three hPrep hMeas hUni hUnq hμ ha hab hb hh.1 hh.2.1 hh.2.2 l).choose_spec M hl D hDm hDc hpsd
    Ω P c H hmap hcond (fun Φ hΦ s hs => hdiff Φ hΦ s (hsub' hs)) (h2.mono fun w hw => hw.2.2.1)
  filter_upwards [h2, h3] with w hw2 hw3
  exact ⟨hw2.1, hw2.2.2.1, fun Φ hΦ => hw3 Φ hΦ⟩

end QD.RandomLocal
