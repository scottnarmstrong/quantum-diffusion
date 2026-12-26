module

public import QD.Proofs.RandomLocal.Dilation

/-!
# Theorem 3 at one real scale, from the estimates at the integer scale `n = ⌈R r⌉`

proof of Theorem 3. `PrepGood` is the event of Proposition 3.8 at the integer scale `n` (for one
sample and its calculus). From it, at the real scale `r` with `n ≥ R r`, `R² ≥ T`, `|x₀| ≤ C_supp r ≤ n`, `|t| ≤ T`: `Z_H > 0`,
finite squared displacement, and the two quantities of (1.7) bounded by `(n/r)` resp. `(n/r)²` times the integer-scale
bounds (`dBL_gaussian_le`, `secondMoment_close`, dilation).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnboundedSpectral Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator

namespace QD.RandomLocal

open QD.Lib.RandomTwo

variable {M : ℕ}

/-- The event of Proposition 3.8 at the integer scale `n`, for one calculus `Φ`. -/
def PrepGood (Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M) (χ : ℝ → ℝ) (a b δ₀ : ℝ) (l : ℕ) (D : ℝ → Matrix (Fin 3) (Fin 3) ℝ)
    (c C K : ℝ) (n : ℕ) : Prop :=
  ∀ E ∈ Set.Icc a b, ∀ δ ∈ Set.Icc ((n : ℝ) ^ 2)⁻¹ δ₀, ∀ x₀ : Site, Site.norm x₀ ≤ n →
    ∀ t : ℝ, |t| ≤ 1 → ∀ ψ : Hil M, IsLocalPreparation M l x₀ ψ →
      0 < filterMass Φ χ E δ ψ ∧
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 4) ∂(positionLaw Φ χ E δ n t ψ) ≤ ENNReal.ofReal K ∧
      ∀ μ : Measure ℝ, IsSpectralMeasureOfCalculus Φ ψ μ →
        dBL (positionLaw Φ χ E δ n t ψ) (mixtureComparison Φ μ χ E δ ψ x₀ D n t) ≤
          C / Real.sqrt ((n : ℝ) ^ 2 * δ) + K * (n : ℝ) ^ (-c)

/-- The time `t' = t r²/n²` at the integer scale. -/
theorem abs_rescaled_time_le {r n t T R : ℝ} (hr : 0 < r) (hR : 0 < R) (hRT : T ≤ R ^ 2) (hn : R * r ≤ n)
    (ht : |t| ≤ T) : |t * r ^ 2 / n ^ 2| ≤ 1 ∧ r ^ 2 * t = n ^ 2 * (t * r ^ 2 / n ^ 2) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  refine ⟨?_, by field_simp⟩
  rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg r), abs_of_nonneg (sq_nonneg n), div_le_one (by positivity)]
  have h1 : (R * r) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
  have h2 : |t| * r ^ 2 ≤ R ^ 2 * r ^ 2 := mul_le_mul_of_nonneg_right (ht.trans hRT) (sq_nonneg r)
  nlinarith

/-- **One real scale.** -/
theorem three_at_scale (hMeas : BorelCalculusMeasures.Stmt) (hUni : UnitaryGroup.Stmt) {T₀ : Hil M →ₗ.[ℂ] Hil M}
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : IsBorelCalculus T₀ Φ) {χ : ℝ → ℝ} (hχ : Continuous χ)
    (hc : HasCompactSupport χ) (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) {D : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    (hDm : Measurable D) (hpsd : ∀ s, (D s).PosSemidef) {a b δ₀ : ℝ} {l : ℕ} {c C K : ℝ} (hK : 0 ≤ K) {n : ℕ}
    (hgood : PrepGood Φ χ a b δ₀ l D c C K n) {r δ R T Csupp : ℝ} (hr : 0 < r) (hR1 : 1 ≤ R) (hRT : T ≤ R ^ 2)
    (hRC : Csupp ≤ R) (hn : R * r ≤ n) (hδ : δ ∈ Set.Icc ((n : ℝ) ^ 2)⁻¹ δ₀) {E : ℝ} (hE : E ∈ Set.Icc a b)
    {x₀ : Site} (hx₀ : Site.norm x₀ ≤ Csupp * r) {ψ : Hil M} (hψ : IsLocalPreparation M l x₀ ψ) {t : ℝ}
    (ht : |t| ≤ T) {ε Dmax L : ℝ}
    (hmod : ∀ s ∈ Set.Icc (E - δ) (E + δ), ∀ c' : ℝ, 0 ≤ c' → c' ≤ 2 →
      2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c' • D s)) -
        Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (c' • D E))‖ ≤ ε)
    (hDmax : ‖D E‖ ≤ Dmax) (hL : 2 ≤ L) :
    0 < filterMass Φ χ E δ ψ ∧ HasFiniteSqDisplacement M (filteredState Φ χ E δ r t ψ) x₀ ∧
      dBL (positionLaw Φ χ E δ r t ψ) (gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E)) ≤
        n / r * (C / Real.sqrt ((n : ℝ) ^ 2 * δ) + K * (n : ℝ) ^ (-c) + ε) ∧
      matOpNorm ((r ^ 2 * filterMass Φ χ E δ ψ)⁻¹ • secondMomentMatrix M (filteredState Φ χ E δ r t ψ) x₀ -
        (2 * |t|) • D E) ≤ (n / r) ^ 2 * (9 * (L ^ 2 * (C / Real.sqrt ((n : ℝ) ^ 2 * δ) + K * (n : ℝ) ^ (-c) + ε) +
          2 / L ^ 2 * (8 * (K + 1) + (2 * Dmax) ^ 2 * ∫ x, ‖x‖ ^ 4 ∂stdGaussian R3))) := by
  have hR : 0 < R := by linarith
  have hn0 : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδ.1
  obtain ⟨ht', heq⟩ := abs_rescaled_time_le hr hR hRT hn ht
  set t' := t * r ^ 2 / n ^ 2
  have hx₀n : Site.norm x₀ ≤ n := hx₀.trans ((mul_le_mul_of_nonneg_right hRC hr.le).trans hn)
  obtain ⟨hZ, h4, hB⟩ := hgood E hE δ hδ x₀ hx₀n t' ht' ψ hψ
  have hstate := filteredState_rescale Φ χ E δ heq ψ
  have hlaw := positionLaw_rescale Φ χ E δ hr hn0 heq ψ
  have hnr : 1 ≤ (n : ℝ) / r := by
    rw [le_div_iff₀ hr, one_mul]
    nlinarith
  have hd := dBL_gaussian_le hMeas hUni hΦ hχ hc hsupp hDm hδ0 hZ hB (ε := ε)
    (fun s hs => hmod s hs _ (by positivity) (by linarith [ht']))
  have hgauss : (gaussianLaw ((n : ℝ)⁻¹ • Site.toE x₀) ((2 * |t'|) • D E)).map (fun y => ((n : ℝ) / r) • y) =
      gaussianLaw (r⁻¹ • Site.toE x₀) ((2 * |t|) • D E) := by
    rw [gaussianLaw_rescale _ (hpsd E) (by positivity) (by positivity) (s := 2 * |t|), smul_smul]
    · congr 2
      field_simp
    · have e : t = ((n : ℝ) / r) ^ 2 * t' := by
        rw [div_pow]; field_simp; linarith
      rw [e, abs_mul, abs_of_nonneg (sq_nonneg ((n : ℝ) / r))]
      ring
  refine ⟨hZ, hstate ▸ hasFiniteSqDisplacement_of_lintegral hn0 h4 x₀, ?_, ?_⟩
  · have := isProbabilityMeasure_positionLaw (r := (n : ℝ)) (t := t') hUni hΦ hZ
    have : IsProbabilityMeasure (gaussianLaw ((n : ℝ)⁻¹ • Site.toE x₀) ((2 * |t'|) • D E)) := by
      rw [gaussianLaw]; infer_instance
    rw [hlaw, ← hgauss]
    exact (dBL_map_smul_le hnr).trans (mul_le_mul_of_nonneg_left hd (by positivity))
  · obtain ⟨-, hsm⟩ := secondMoment_close hUni hΦ hpsd hn0 ht' hx₀n hK hZ h4 hd hDmax hL
    rw [secondMoment_rescale _ _ hr hn0 heq, hstate]
    exact mul_le_mul_of_nonneg_left hsm (sq_nonneg _)

end QD.RandomLocal
