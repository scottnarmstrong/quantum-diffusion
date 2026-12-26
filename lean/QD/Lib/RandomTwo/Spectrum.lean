module

public import QD.Statements.P1.Boundaryvalues
public import QD.Lib.LatticeSelfAdjoint
public import UnboundedSpectral.Statements.BorelCalculusMeasures
public import UnboundedSpectral.Statements.PurelyACCriterion
public import UnboundedSpectral.Statements.SpectralSupport

/-!
# Clause (i) of Theorem 2: purely absolutely continuous spectrum and `I ⊆ spec`

proof of Theorem 1, from the conclusions of Proposition 3.4 on a larger interval `I'` for one
matrix (the density (4.2) of `μ_ψ`, `ψ` finitely supported, and positivity of `[Im G]_{xx}(E+i0)`).
-/

@[expose] public section

open MeasureTheory Filter Topology UnboundedSpectral
open scoped ENNReal ComplexOrder ComplexConjugate

namespace QD.Lib.RandomTwo

variable {M : ℕ}

/-- Absolute continuity (proof of Theorem 1): if the spectral measure of every finitely supported vector has a density
on `J ⊇ I`,
the spectrum is purely absolutely continuous in `I`. -/
theorem isPurelyACOn_of_density (hAC : PurelyACCriterion.Stmt) (hMeas : BorelCalculusMeasures.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {I J : Set ℝ}
    (hI : MeasurableSet I) (hIJ : I ⊆ J)
    (hd : ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
      ∃ f : ℝ → ℝ≥0∞, μ.restrict J = (volume.restrict J).withDensity f) :
    IsPurelyACOn Φ I := by
  refine ((hAC _ T Φ hΦ I hI).2 (finSupp M) ?_).2 fun ψ hψ μ hμ => ?_
  · rw [Submodule.span_eq]
    exact QD.Lib.LatticeSelfAdjoint.dense_finSupp M
  · obtain ⟨f, hf⟩ := hd ψ hψ μ (((hMeas _ T Φ hΦ).2.2.1 ψ μ).2 hμ)
    have e : μ.restrict I = (μ.restrict J).restrict I := by
      rw [Measure.restrict_restrict hI, Set.inter_eq_left.2 hIJ]
    rw [e, hf]
    refine (Measure.AbsolutelyContinuous.restrict (withDensity_absolutelyContinuous _ _) I).trans ?_
    refine Measure.absolutelyContinuous_of_le ?_
    exact Measure.restrict_le_self.trans Measure.restrict_le_self

/-- `I ⊆ spec` (proof of Theorem 1): a point where the spectral measure of some vector has a density positive and
continuous near it
lies in the spectrum (`SpectralSupport`). -/
theorem mem_spectrum_of_density (hSupp : SpectralSupport.Stmt) (hMeas : BorelCalculusMeasures.Stmt)
    {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T Φ) {J : Set ℝ} {E : ℝ}
    (hJ : J ∈ 𝓝 E) {ψ : Hil M} {μ : Measure ℝ} (hμ : IsSpectralMeasureOfCalculus Φ ψ μ) {f : ℝ → ℝ}
    (hf : μ.restrict J = (volume.restrict J).withDensity fun s => ENNReal.ofReal (f s)) (hfc : ContinuousAt f E)
    (hpos : 0 < f E) : (E : ℂ) ∈ UnboundedSpectral.spectrum T := by
  intro hE
  obtain ⟨ε, hε, hzero⟩ := hSupp _ T hΦ.1 E hE
  have hsm : IsSpectralMeasure T ψ μ := ((hMeas _ T Φ hΦ).2.2.1 ψ μ).1 hμ
  obtain ⟨δ, hδ, hfδ⟩ := Metric.eventually_nhds_iff.1 (hfc.eventually (lt_mem_nhds (half_lt_self hpos)))
  obtain ⟨r, hr, hrJ⟩ := Metric.mem_nhds_iff.1 hJ
  set d := min δ (min ε r) with hd
  have hd0 : 0 < d := lt_min hδ (lt_min hε hr)
  set U := Set.Ioo (E - d) (E + d) with hU
  have hUJ : U ⊆ J := fun s hs => hrJ (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hs.1, hs.2, min_le_right δ (min ε r), min_le_right ε r])
  have hdε : d ≤ ε := (min_le_right δ (min ε r)).trans (min_le_left ε r)
  have h0 : μ U = 0 :=
    measure_mono_null (fun s (hs : s ∈ U) => (⟨by linarith [hs.1], by linarith [hs.2]⟩ : s ∈ Set.Ioo (E - ε) (E + ε)))
      (hzero ψ μ hsm)
  have hlow : ENNReal.ofReal (f E / 2) * ENNReal.ofReal (2 * d) ≤ μ U := by
    calc ENNReal.ofReal (f E / 2) * ENNReal.ofReal (2 * d)
        = ∫⁻ _ in U, ENNReal.ofReal (f E / 2) ∂(volume.restrict J) := by
          rw [setLIntegral_const, Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.2 hUJ, hU,
            Real.volume_Ioo]
          ring_nf
      _ ≤ ∫⁻ s in U, ENNReal.ofReal (f s) ∂(volume.restrict J) := by
          refine setLIntegral_mono' measurableSet_Ioo fun s hs => ENNReal.ofReal_le_ofReal ?_
          refine (hfδ ?_).le
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hs.1, hs.2, min_le_left δ (min ε r)]
      _ = μ.restrict J U := by rw [hf, withDensity_apply _ measurableSet_Ioo]
      _ ≤ μ U := Measure.restrict_apply_le _ _
  rw [h0, nonpos_iff_eq_zero, mul_eq_zero, ENNReal.ofReal_eq_zero, ENNReal.ofReal_eq_zero] at hlow
  rcases hlow with h | h <;> linarith

theorem basisVec_apply (x : Site) (o : Fin M) (a : Site × Fin M) :
    (basisVec x o : Hil M) a = if a = (x, o) then 1 else 0 := by
  simp [basisVec, lp.single_apply, Pi.single_apply]

theorem basisVec_mem (x : Site) (o : Fin M) : basisVec x o ∈ finSupp M := by
  change (Function.support (basisVec x o : Site × Fin M → ℂ)).Finite
  refine (Set.finite_singleton (x, o)).subset fun a ha => ?_
  by_contra h
  rw [Set.mem_singleton_iff] at h
  simp [basisVec_apply, h] at ha

/-- The quadratic form `⟨ψ, B ψ⟩` of (4.2) at a basis vector is a diagonal entry. -/
theorem tsum_basisVec (G : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ) (E : ℝ) (x : Site) (o : Fin M) :
    ∑' p : (Site × Fin M) × (Site × Fin M),
      conj ((basisVec x o : Hil M) p.1) * G p.1.1 p.2.1 E p.1.2 p.2.2 * (basisVec x o : Hil M) p.2 = G x x E o o := by
  rw [tsum_eq_single ((x, o), (x, o))]
  · simp [basisVec_apply]
  · rintro ⟨p₁, p₂⟩ hp
    by_cases h₁ : p₁ = (x, o)
    · have h₂ : p₂ ≠ (x, o) := fun h₂ => hp (by rw [h₁, h₂])
      simp [basisVec_apply, h₂]
    · simp [basisVec_apply, h₁]

/-- A diagonal entry of a positive definite `[Im B]` has positive imaginary part. -/
theorem im_pos_of_posDef {S : Finset Site} {B : S → S → Matrix (Fin M) (Fin M) ℂ} (h : (imBoundaryMatrix B).PosDef)
    (y : S) (o : Fin M) : 0 < (B y y o o).im := by
  have hd := h.diag_pos (i := (y, o))
  have e : imBoundaryMatrix B (y, o) (y, o) = ((B y y o o).im : ℂ) := by
    simp only [imBoundaryMatrix]
    have e1 : star (B y y o o) = conj (B y y o o) := rfl
    rw [e1, Complex.sub_conj]
    field_simp
    push_cast
    ring
  rw [e] at hd
  exact Complex.zero_lt_real.1 hd

/-- **Clause (i), first two parts** (proof of Theorem 1), from the conclusions of Proposition 3.4 on `[a', b'] ⊋ [a, b]`:
every
`E ∈ [a, b]` is in the spectrum, and the spectrum is purely absolutely continuous in `[a, b]`. -/
theorem spectrum_and_purelyAC (hAC : PurelyACCriterion.Stmt) (hSupp : SpectralSupport.Stmt)
    (hMeas : BorelCalculusMeasures.Stmt) (hM : 1 ≤ M) {T : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}
    (hΦ : IsBorelCalculus T Φ) {a b a' b' : ℝ} (ha : a' < a) (hb : b < b')
    {G0 : Site → Site → ℝ → Matrix (Fin M) (Fin M) ℂ} (hcont : ∀ x y : Site, ContinuousOn (G0 x y) (Set.Icc a' b'))
    (hdens : ∀ ψ ∈ finSupp M, ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
      let q : ℝ → ℂ := fun E =>
        ∑' p : (Site × Fin M) × (Site × Fin M), conj (ψ p.1) * G0 p.1.1 p.2.1 E p.1.2 p.2.2 * ψ p.2
      (∀ E ∈ Set.Icc a' b', 0 ≤ (q E).im) ∧
      μ.restrict (Set.Icc a' b') =
        (volume.restrict (Set.Icc a' b')).withDensity fun E => ENNReal.ofReal (Real.pi⁻¹ * (q E).im))
    (hone : ∀ x : Site, ∀ E ∈ Set.Icc a' b',
      (imBoundaryMatrix fun x' y' : ({x} : Finset Site) => G0 x'.1 y'.1 E).PosDef) :
    (∀ E ∈ Set.Icc a b, (E : ℂ) ∈ UnboundedSpectral.spectrum T) ∧ IsPurelyACOn Φ (Set.Icc a b) := by
  have hsub : Set.Icc a b ⊆ Set.Icc a' b' := Set.Icc_subset_Icc ha.le hb.le
  refine ⟨fun E hE => ?_, isPurelyACOn_of_density hAC hMeas hΦ measurableSet_Icc hsub
    fun ψ hψ μ hμ => ⟨_, (hdens ψ hψ μ hμ).2⟩⟩
  set o : Fin M := ⟨0, hM⟩
  set ψ : Hil M := basisVec 0 o
  obtain ⟨μ, hμ, -⟩ := hΦ.2 ψ
  have hμc : IsSpectralMeasureOfCalculus Φ ψ μ := ((hMeas _ T Φ hΦ).2.2.1 ψ μ).2 hμ
  have hJ : Set.Icc a' b' ∈ 𝓝 E := Icc_mem_nhds (ha.trans_le hE.1) (hE.2.trans_lt hb)
  have hq := (hdens ψ (basisVec_mem 0 o) μ hμc).2
  simp only [ψ, tsum_basisVec] at hq
  refine mem_spectrum_of_density hSupp hMeas hΦ hJ hμc hq ?_ ?_
  · have hc : ContinuousAt (G0 0 0) E := (hcont 0 0).continuousAt hJ
    have hc' : ContinuousAt (fun s => G0 0 0 s o o) E :=
      (continuous_id.matrix_elem o o).continuousAt.comp hc
    exact continuousAt_const.mul (Complex.continuous_im.continuousAt.comp hc')
  · exact mul_pos (inv_pos.2 Real.pi_pos)
      (im_pos_of_posDef (hone 0 E (hsub hE)) ⟨0, Finset.mem_singleton_self 0⟩ o)

end QD.Lib.RandomTwo
