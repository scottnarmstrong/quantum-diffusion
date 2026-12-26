module

public import QD.Lib.RandomTwo.Rescale
public import QD.Lib.RandomTwo.GaussMixture
public import QD.Lib.RandomTwo.PosMeasure
public import UnboundedSpectral.Statements.UnitaryGroup

/-!
# Clause (ii) of Theorem 2 for one sample

proof of Theorem 1. On a sample where the estimate of Proposition 3.7 (for a cutoff `F` with `F = 1` on
`I`) holds for all large integers `r`: for every unit vector `ψ` in the range of `1_I(H)` and its spectral measure `μ`, the
position laws `posMeasure (e^{-itH}ψ) |t|^{1/2}` converge weakly to `∫_I N(0, 2D(λ)) μ(dλ)` as `|t| → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology UnboundedSpectral
open scoped InnerProductSpace

namespace QD.Lib.RandomTwo

variable {M : ℕ}

theorem quadForm_nonneg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.PosSemidef) (q : R3) : 0 ≤ quadForm A q := by
  simpa [quadForm] using hA.dotProduct_mulVec_nonneg (WithLp.ofLp q)

theorem norm_phaseMultiplier_le (q : R3) (r : ℝ) : ‖phaseMultiplier M q r‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, phaseMultiplier]
  exact QD.Lib.DistanceMultiplier.norm_siteMultiplier_le (fun x => by rw [Complex.norm_exp]; simp) v

theorem isProbabilityMeasure_posMeasure {v : Hil M} (hv : ‖v‖ = 1) (r : ℝ) : IsProbabilityMeasure (posMeasure M v r) :=
  ⟨by rw [posMeasure_univ, hv, one_pow, ENNReal.ofReal_one]⟩

/-- The spectral measure of a vector in the range of `1_I(H)` lives on `I` and has mass `‖ψ‖²`. -/
theorem spectralMeasure_restrict (hAlg : BorelCalculusAlgebra.Stmt) {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {T : E →ₗ.[ℂ] E} {Φ : (ℝ → ℂ) → E →L[ℂ] E} (hΦ : IsBorelCalculus T Φ)
    {I : Set ℝ} (hI : MeasurableSet I) {v : E} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ (Φ (I.indicator 1) v) μ) :
    μ.restrict I = μ ∧ μ Set.univ = ENNReal.ofReal (‖Φ (I.indicator 1) v‖ ^ 2) := by
  have hA := hAlg E T Φ hΦ
  have hχ : Measurable (I.indicator (1 : ℝ → ℂ)) := measurable_one.indicator hI
  have hχb : ∃ C : ℝ, ∀ s, ‖I.indicator (1 : ℝ → ℂ) s‖ ≤ C := ⟨1, fun s => by by_cases hs : s ∈ I <;> simp [hs]⟩
  have hχc : Measurable (Iᶜ.indicator (1 : ℝ → ℂ)) := measurable_one.indicator hI.compl
  have hχcb : ∃ C : ℝ, ∀ s, ‖Iᶜ.indicator (1 : ℝ → ℂ) s‖ ≤ C := ⟨1, fun s => by by_cases hs : s ∈ Iᶜ <;> simp [hs]⟩
  have hzero : Iᶜ.indicator (1 : ℝ → ℂ) * I.indicator 1 = (0 : ℂ) • I.indicator 1 := by
    funext s
    by_cases hs : s ∈ I <;> simp [hs]
  have hc : μ Iᶜ = 0 := by
    rw [hμ _ hI.compl]
    have e : Φ (Iᶜ.indicator 1) (Φ (I.indicator 1) v) = 0 := by
      change (Φ (Iᶜ.indicator 1) * Φ (I.indicator 1)) v = 0
      rw [← (hA.2 _ _ hχc hχcb hχ hχb).2.2.1, hzero, (hA.2 _ _ hχ hχb hχ hχb).2.1]
      simp
    rw [e, norm_zero]
    simp
  refine ⟨Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hc), ?_⟩
  rw [hμ _ MeasurableSet.univ]
  have e : (Set.univ : Set ℝ).indicator (1 : ℝ → ℂ) = 1 := Set.indicator_univ _
  rw [e, hA.1]
  rfl

/-- **Clause (ii) for one sample** (proof of Theorem 1). -/
theorem clause_two_sample (hAlg : BorelCalculusAlgebra.Stmt) (hStone : StoneFormula.Stmt)
    (hMeas : BorelCalculusMeasures.Stmt) (hUni : UnitaryGroup.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {a b a' b' : ℝ}
    {F : ℝ → ℝ} (hFm : Measurable F) (hF1 : ∀ s, |F s| ≤ 1) (hF : ∀ s ∈ Set.Icc a b, F s = 1)
    (hFs : tsupport F ⊆ Set.Icc a' b')
    {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ} (hDm : Measurable D) (hpsd : ∀ s, (D s).PosSemidef)
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ}
    (hG : ∀ x y : Site, TendstoUniformlyOn
      (fun (η : ℝ) (E : ℝ) => latticeResolventBlock Φ ((E : ℂ) + (η : ℂ) * Complex.I) x y) (G0 x y) (𝓝[>] 0)
      (Set.Icc a' b'))
    {b₀ c K : ℝ} (hb : 0 < b₀) (hc : 0 < c)
    (hEv : ∀ᶠ r : ℕ in atTop, ∀ t : ℝ, |t| ≤ 1 → ∀ q : R3, ‖q‖ ≤ (r : ℝ) ^ b₀ → ∀ x y : Site,
      Site.norm x ≤ r → Site.norm y ≤ r →
      matOpNorm (siteBlock M (evolOp Φ F r t q) x y -
          (Complex.exp (Complex.I * (inner ℝ q ((r : ℝ)⁻¹ • Site.toE x) : ℂ)) / (Real.pi : ℂ)) •
            Matrix.of fun o o' => ∫ s in tsupport F, ((F s ^ 2 * Real.exp (-(|t| * quadForm (D s) q)) : ℝ) : ℂ) *
              ((2 * Complex.I)⁻¹ * (G0 x y s o o' - star (G0 y x s o' o)))) ≤ K * (r : ℝ) ^ (-c)) :
    ∀ ψ : Hil M, (∃ v : Hil M, Φ ((Set.Icc a b).indicator 1) v = ψ) → ‖ψ‖ = 1 →
      ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
        TendstoWeakly (fun t : ℝ => posMeasure M (evol Φ t ψ) (Real.sqrt |t|))
          (comap (fun t : ℝ => |t|) atTop) (gaussianMixture μ (Set.Icc a b) D) := by
  rintro ψ ⟨v, rfl⟩ hψ μ hμ
  set I := Set.Icc a b
  have hA := hAlg _ T Φ hΦ
  have hχ : Measurable (I.indicator (1 : ℝ → ℂ)) := measurable_one.indicator measurableSet_Icc
  have hχb : ∃ C : ℝ, ∀ s, ‖I.indicator (1 : ℝ → ℂ) s‖ ≤ C := ⟨1, fun s => by by_cases hs : s ∈ I <;> simp [hs]⟩
  have hFψ : (Φ fun s => (F s : ℂ)) (Φ (I.indicator 1) v) = Φ (I.indicator 1) v := by
    change ((Φ fun s => (F s : ℂ)) * Φ (I.indicator 1)) v = _
    rw [← (hA.2 _ _ (measurable_realC hFm) ⟨1, norm_realC_le hF1⟩ hχ hχb).2.2.1]
    congr 2
    funext s
    by_cases hs : s ∈ I
    · simp [hs, hF s hs]
    · simp [hs]
  obtain ⟨hres, huniv⟩ := spectralMeasure_restrict hAlg hΦ measurableSet_Icc hμ
  rw [hψ, one_pow, ENNReal.ofReal_one] at huniv
  have hμ' := ((hMeas _ T Φ hΦ).2.2.1 _ μ).1 hμ
  have : IsFiniteMeasure μ := hμ'.1
  have hIprob : IsProbabilityMeasure (μ.restrict I) := ⟨by rw [hres, huniv]⟩
  have := isProbabilityMeasure_gaussianMixture hDm hIprob
  have hD : ∀ s q, 0 ≤ quadForm (D s) q := fun s q => quadForm_nonneg (hpsd s) q
  refine tendstoWeakly_posMeasure (μ := μ) (I := I) (charFun_posMeasure) (fun t => isProbabilityMeasure_posMeasure ?_ _)
    (fun t q => ?_) (tendsto_char hAlg hStone hMeas hΦ hFm hF1 hFs hDm hD hG norm_phaseMultiplier_le hb hc hEv hFψ)
    fun q => ?_
  · exact (ContinuousLinearMap.norm_map_of_mem_unitary ((hUni _ T Φ hΦ).1 t) _).trans hψ
  · rw [((hMeas _ T Φ hΦ).2.2.2 _ (measurable_heatFn hDm t q) ⟨1, norm_heatFn_le hD t q⟩ _ μ hμ').1, hres]
    rfl
  · rw [charFun_gaussianMixture hDm hpsd μ I q]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [Complex.ofReal_exp, Complex.ofReal_neg]

end QD.Lib.RandomTwo
