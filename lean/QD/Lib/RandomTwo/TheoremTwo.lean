module

public import QD.Lib.RandomTwo.ClauseOne
public import QD.Lib.RandomTwo.ClauseTwoAS
public import QD.Lib.RandomTwo.ClauseThree
public import QD.Lib.RandomTwo.DiffMatrix
public import QD.Lib.RandomLocalCore

/-!
# Theorem 2, assembled

proof of Theorem 1. The matrix: `QD.Lib.RandomLocalCore.exists_diffusionMatrix` on a larger interval
`I''`, extended off `I''` by `clampD` (measurable, continuous, positive semidefinite everywhere). The clauses: `clause_one`,
`clause_two` (on `I' = [a - δ₀, b + δ₀]`), `clause_three` (with `δ₀`), and a family `Φ₀` of calculi chosen from the almost
sure existence clause.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped ContDiff

namespace QD.Lib.RandomTwo

theorem isHolderMatOn_mono {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {S T : Set ℝ} (h : IsHolderMatOn D S) (hTS : T ⊆ S) :
    IsHolderMatOn D T := by
  obtain ⟨C, α, h0, h1, hC⟩ := h
  exact ⟨C, α, h0, h1, fun s hs t ht => hC s (hTS hs) t (hTS ht)⟩

/-- The diffusion matrix of the core on `[a', b']`, clamped: measurable, continuous and positive semidefinite on `ℝ`. -/
theorem exists_diffusion_clamped (hcoef : QD.Coefficients.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ}
    (hμ : IsAdmissibleLaw μc cstar R) {a' b' : ℝ} (ha : -2 < a') (hab : a' ≤ b') (hb : b' < 2) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∀ M : ℕ, M₀ ≤ M → ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Measurable D ∧ Continuous D ∧ (∀ s, (D s).PosSemidef) ∧
      (∀ E ∈ Set.Icc a' b', (D E).IsSymm) ∧ IsHolderMatOn D (Set.Icc a' b') ∧
      (∀ E ∈ Set.Icc a' b', IsLoewnerBetween C⁻¹ C (D E)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A → ∀ E ∈ Set.Icc a' b',
        matOpNorm (D E - Real.sqrt (4 - E ^ 2) • A) ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (cf : Ω → Cond) (H : Ω → Mat M),
        P.map cf = μc → IsConditionalHamiltonian M P cf H →
        ∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
          ∀ E ∈ Set.Icc a' b', IsDiffusionMatrix P Φ E (D E) := by
  obtain ⟨M₀, C, hC, hM⟩ := QD.Lib.RandomLocalCore.exists_diffusionMatrix hcoef hμ ha hab hb
  refine ⟨M₀, C, hC, fun M hM' => ?_⟩
  obtain ⟨D, hsym, hhol, hlo, hrate, hdiff⟩ := hM M hM'
  have hcont : Continuous (clampD a' b' D) := continuous_clampD hab (continuousOn_of_isHolderMatOn hhol)
  refine ⟨clampD a' b' D, hcont.measurable, hcont, posSemidef_clampD hab (inv_pos.2 hC).le hsym hlo,
    fun E hE => by rw [clampD_eq D hE]; exact hsym E hE, ?_, fun E hE => by rw [clampD_eq D hE]; exact hlo E hE,
    fun A hA E hE => by rw [clampD_eq D hE]; exact hrate A hA E hE,
    fun Ω _ P _ cf H hmap hcond Φ hΦ E hE => by rw [clampD_eq D hE]; exact hdiff Ω P cf H hmap hcond Φ hΦ E hE⟩
  obtain ⟨K, α, h0, h1, hK⟩ := hhol
  exact ⟨K, α, h0, h1, fun s hs t ht => by rw [clampD_eq D hs, clampD_eq D ht]; exact hK s hs t ht⟩

/-- **Theorem 2** (proof of Theorem 1) for any measurable positive semidefinite `D` which is the diffusion
matrix on
`[a - 2δ₀, b + 2δ₀]` for every almost sure family of calculi. -/
theorem theorem_two (hBV : QD.Boundaryvalues.Stmt) (hEvo : QD.Evolution.Stmt) (hPrep : QD.Preparations.Stmt)
    (hWMC : QD.WeakMomentConvergence.Stmt) (hAlg : BorelCalculusAlgebra.Stmt) (hFour : BorelCalculusFourier.Stmt)
    (hMeas : BorelCalculusMeasures.Stmt) (hUnq : BorelCalculusUnique.Stmt) (hAC : PurelyACCriterion.Stmt)
    (hSupp : SpectralSupport.Stmt) (hStone : StoneFormula.Stmt) (hUni : UnitaryGroup.Stmt)
    {μc : Measure Cond} {cstar : ℝ} {R : ℕ} (hμ : IsAdmissibleLaw μc cstar R)
    {a b δ₀ : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) (hδ₀ : 0 < δ₀) (hδ₁ : δ₀ ≤ 1) (h3 : -2 < a - 3 * δ₀)
    (h4 : b + δ₀ + 3 * δ₀ < 2) :
    ∃ M₀ : ℝ, ∀ M : ℕ, M₀ ≤ M → ∀ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ, Measurable D → (∀ s, (D s).PosSemidef) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
        P.map c = μc → IsConditionalHamiltonian M P c H →
        (∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
          ∀ s ∈ Set.Icc (a - 2 * δ₀) (b + 2 * δ₀), IsDiffusionMatrix P Φ s (D s)) →
      (∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
        IsEssentiallySelfAdjoint (hamOp (H w)) ∧
        (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
        ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
          ((∀ E ∈ Set.Icc a b, (E : ℂ) ∈ UnboundedSpectral.spectrum (hamOp (H w)).closure) ∧
            IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b)) ∧
          (∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
            ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
              TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
                (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D)) ∧
          (∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
            ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
              (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
              Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
                (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ s in Set.Icc a b, 2 * (D s).trace ∂μ)))) := by
  classical
  obtain ⟨M₁, hM₁⟩ := clause_one hBV hAC hSupp hMeas hStone hμ ha hab hb
  obtain ⟨M₂, hM₂⟩ := clause_two hBV hEvo hAlg hStone hMeas hUni hUnq hμ (a' := a - δ₀) (b' := b + δ₀)
    (by linarith) (by linarith) hab (by linarith) (by linarith)
  obtain ⟨M₃, hM₃⟩ := clause_three hPrep hAlg hFour hUni hUnq hWMC hμ ha hab hδ₀ hδ₁ h3 h4
  refine ⟨max M₁ (max M₂ M₃), fun M hM D hDm hpsd Ω _ P _ cf H hmap hcond hDiff => ?_⟩
  have hM1 : M₁ ≤ M := (le_max_left _ _).trans hM
  have hM2 : M₂ ≤ M := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM3 : M₃ ≤ M := ((le_max_right _ _).trans (le_max_right _ _)).trans hM
  have h1 := hM₁ M hM1 Ω P cf H hmap hcond
  set Φ₀ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M := fun w =>
    if h : ∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ then h.choose else 0
  have hΦ₀ : ∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ₀ w) := by
    filter_upwards [h1] with w hw
    have h := hw.2.2.1
    simp only [Φ₀, dite_eq_left h]
    exact h.choose_spec
  have h2 := hM₂ M hM2 D hDm hpsd Ω P cf H hmap hcond fun Φ hΦ s hs =>
    hDiff Φ hΦ s ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h3' := hM₃ M hM3 D hDm hpsd Ω P cf H hmap hcond Φ₀ hΦ₀
    (fun s hs => hDiff Φ₀ hΦ₀ s ⟨by linarith [hs.1], by linarith [hs.2]⟩) h2
  filter_upwards [h1, h2, h3'] with w hw1 hw2 hw3
  exact ⟨hw1.1, hw1.2.1, hw1.2.2.1, fun Φ hΦ => ⟨hw1.2.2.2 Φ hΦ, hw2 Φ hΦ, hw3 Φ hΦ⟩⟩

/-- The almost sure conclusion of Theorem 2 (clauses (i)–(iii)) for `M`, `[a, b]`, `D` and the Hamiltonian field `H`. -/
def ThmTwoBlock (M : ℕ) (a b : ℝ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (H : Ω → Mat M) : Prop :=
  (∀ᵐ w ∂P, (∀ b : Site × Fin M, (Function.support fun a => H w a b).Finite) ∧
    IsEssentiallySelfAdjoint (hamOp (H w)) ∧
    (∃ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ) ∧
    ∀ Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M, IsBorelCalculus (hamOp (H w)).closure Φ →
      ((∀ E ∈ Set.Icc a b, (E : ℂ) ∈ UnboundedSpectral.spectrum (hamOp (H w)).closure) ∧
        IsPurelyACOn Φ (Set.Icc a b) ∧ HasInfiniteMultiplicityAE Φ (siteBasis M) (Set.Icc a b)) ∧
      (∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
        ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
          TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
            (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D)) ∧
      (∀ F : ℝ → ℂ, ContDiff ℝ ∞ F → tsupport F ⊆ Set.Ioo a b →
        ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ (Φ F ψ) μ →
          (∀ᶠ t in comap (fun t : ℝ => |t|) atTop, HasFiniteSqDisplacement M (evol Φ t (Φ F ψ)) 0) ∧
          Tendsto (fun t : ℝ => |t|⁻¹ * sqDisplacement M (evol Φ t (Φ F ψ)) 0)
            (comap (fun t : ℝ => |t|) atTop) (𝓝 (∫ s in Set.Icc a b, 2 * (D s).trace ∂μ))))

/-- The width `δ₀` used for `[a, b]`: `min 1 ((a + 2)/5) ((2 - b)/5)`. -/
noncomputable def delta0 (a b : ℝ) : ℝ :=
  min 1 (min ((a + 2) / 5) ((2 - b) / 5))

theorem delta0_spec {a b : ℝ} (ha : -2 < a) (hb : b < 2) :
    0 < delta0 a b ∧ delta0 a b ≤ 1 ∧ -2 < a - 3 * delta0 a b ∧ b + delta0 a b + 3 * delta0 a b < 2 ∧
      -2 < a - 2 * delta0 a b ∧ b + 2 * delta0 a b < 2 := by
  have h1 : delta0 a b ≤ 1 := min_le_left _ _
  have h2 : delta0 a b ≤ (a + 2) / 5 := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : delta0 a b ≤ (2 - b) / 5 := (min_le_right _ _).trans (min_le_right _ _)
  have h0 : 0 < delta0 a b := lt_min one_pos (lt_min (by linarith) (by linarith))
  refine ⟨h0, h1, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Theorem 2 with its matrix** (proof of Theorem 1): the clamped core matrix `D` on `[a - 2δ₀, b + 2δ₀]`, its bounds
there,
`IsDiffusionMatrix` there for every almost sure family of calculi, and the conclusion of Theorem 2 on `[a, b]`. -/
theorem exists_theorem_two (hBV : QD.Boundaryvalues.Stmt) (hcoef : QD.Coefficients.Stmt) (hEvo : QD.Evolution.Stmt)
    (hPrep : QD.Preparations.Stmt) (hWMC : QD.WeakMomentConvergence.Stmt) (hAlg : BorelCalculusAlgebra.Stmt)
    (hFour : BorelCalculusFourier.Stmt) (hMeas : BorelCalculusMeasures.Stmt) (hUnq : BorelCalculusUnique.Stmt)
    (hAC : PurelyACCriterion.Stmt) (hSupp : SpectralSupport.Stmt) (hStone : StoneFormula.Stmt)
    (hUni : UnitaryGroup.Stmt) {μc : Measure Cond} {cstar : ℝ} {R : ℕ} (hμ : IsAdmissibleLaw μc cstar R)
    {a b : ℝ} (ha : -2 < a) (hab : a ≤ b) (hb : b < 2) :
    ∃ M₀ C : ℝ, 0 < C ∧ ∀ M : ℕ, M₀ ≤ M → ∃ D : ℝ → Matrix (Fin 3) (Fin 3) ℝ,
      Measurable D ∧ Continuous D ∧ (∀ s, (D s).PosSemidef) ∧
      (∀ E ∈ Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b), (D E).IsSymm) ∧
      IsHolderMatOn D (Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b)) ∧
      (∀ E ∈ Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b), IsLoewnerBetween C⁻¹ C (D E)) ∧
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ, IsHomogenizedMatrix μc A →
        ∀ E ∈ Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b),
          matOpNorm (D E - Real.sqrt (4 - E ^ 2) • A) ≤ C * (M : ℝ) ^ (-(1 / 3 : ℝ))) ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (c : Ω → Cond) (H : Ω → Mat M),
        P.map c = μc → IsConditionalHamiltonian M P c H →
        (∀ Φ : Ω → (ℝ → ℂ) → Hil M →L[ℂ] Hil M, (∀ᵐ w ∂P, IsBorelCalculus (hamOp (H w)).closure (Φ w)) →
          ∀ E ∈ Set.Icc (a - 2 * delta0 a b) (b + 2 * delta0 a b), IsDiffusionMatrix P Φ E (D E)) ∧
        ThmTwoBlock M a b D P H := by
  obtain ⟨hδ0, hδ1, h3, h4, h5, h6⟩ := delta0_spec ha hb
  obtain ⟨M₁, C, hC, hM₁⟩ := exists_diffusion_clamped hcoef hμ h5 (by linarith) h6
  obtain ⟨M₂, hM₂⟩ := theorem_two hBV hEvo hPrep hWMC hAlg hFour hMeas hUnq hAC hSupp hStone hUni hμ ha hab hb hδ0 hδ1
    h3 h4
  refine ⟨max M₁ M₂, C, hC, fun M hM => ?_⟩
  obtain ⟨D, hDm, hDc, hpsd, hsym, hhol, hlo, hrate, hdiff⟩ := hM₁ M ((le_max_left _ _).trans hM)
  refine ⟨D, hDm, hDc, hpsd, hsym, hhol, hlo, hrate, fun Ω _ P _ c H hmap hcond => ⟨hdiff Ω P c H hmap hcond, ?_⟩⟩
  exact hM₂ M ((le_max_right _ _).trans hM) D hDm hpsd Ω P c H hmap hcond (hdiff Ω P c H hmap hcond)

end QD.Lib.RandomTwo
