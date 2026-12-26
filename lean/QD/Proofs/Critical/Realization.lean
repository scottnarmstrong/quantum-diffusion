module

public import QD.Proofs.Critical.Measures
public import QD.Proofs.Critical.Tests
public import QD.Proofs.Critical.Final

/-!
# Proposition 22.2 for one realization: the conclusions at fixed `M`, `r`, `H`, `Φ`, `E`, `x₀`, `ψ`, `δ`, `t`

proof of Proposition 22.2, Steps 2–6, with the per-realization inputs collected in hypotheses: the blocks of Proposition 21.4
for `f = 1` and for the tests `ζ(R(· - u))²` (error `δ e`), Corollary 19.5 (`δ∑|w_k|² ≤ ρ Z_H`), `‖Y₀‖ ≤ K`, Lemma 22.5 at
scale
`R`, the moments of `ρ_t` (Lemma 22.4) and the tail of `π_t` (Lemma 22.6).
-/

@[expose] public section

open MeasureTheory Filter Real UnboundedSpectral
open scoped Matrix InnerProductSpace ComplexConjugate ContDiff ComplexOrder

namespace QD.Critical

open QD.Lib.BlockForm QD.Lib.SpreadPlancherel

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ} {χ : ℝ → ℝ}

/-- The error `ε` of Step 3 for a test with Lipschitz constant `L`. -/
noncomputable def stepError (M : ℕ) (x₀ : Site) (l : ℕ) (e A L K ρ r : ℝ) : ℝ :=
  (e + A * L * (l + 1) * K / (2 * π ^ 2 * r)) * Fintype.card (shellBall x₀ (l + 1) × Fin M) * (l + 2) * ρ

lemma stepError_mono (M : ℕ) (x₀ : Site) (l : ℕ) {e A L L' K ρ r : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hρ : 0 ≤ ρ) (hr : 0 < r) (hL : L ≤ L') : stepError M x₀ l e A L K ρ r ≤ stepError M x₀ l e A L' K ρ r := by
  unfold stepError
  have h1 : A * L * (l + 1) * K / (2 * π ^ 2 * r) ≤ A * L' * (l + 1) * K / (2 * π ^ 2 * r) := by
    gcongr
  have hc : (0 : ℝ) ≤ Fintype.card (shellBall x₀ (l + 1) × Fin M) := Nat.cast_nonneg _
  gcongr

/-- **One realization.** -/
theorem realization (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {j₁ j₂ : ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hδ : 0 < δ) (h₁ : j₁ ≤ E - δ) (h₂ : E + δ ≤ j₂) {ψ : Hil M}
    (hψ : IsLocalPreparation M l x₀ ψ)
    (hdec : 1 ≤ l → ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k))))
    {Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY₀ : IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀) (hYpsd : Y₀.PosSemidef) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ p q, ‖Y₀ p q‖ ≤ K) {ρ : ℝ} (hρ : 0 ≤ ρ) (hZ : 0 < filterMass Φ χ E δ ψ)
    (hW : δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (spreadCoeff H x₀ l E δ ψ k) ^ 2 ≤ ρ * filterMass Φ χ E δ ψ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ k ∈ Finset.range (l + 2), ∀ k' ∈ Finset.range (l + 2),
      ∫ s, ‖fourierR (fun θ => (monomialProfile k χ θ : ℂ)) s‖ * ‖fourierR (fun θ => (monomialProfile k' χ θ : ℂ)) s‖ ≤ A)
    {r t e : ℝ} (hr : 0 < r) (he : 0 ≤ e)
    -- the tests
    {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ1 : ∀ x, |ζ x| ≤ 1) {R Lt : ℝ} (hLt : 0 ≤ Lt)
    (hLip : ∀ u x : R3, ‖iteratedFDeriv ℝ 1 (testFn ζ R u) x‖ ≤ Lt) (U : Finset R3)
    (hN1 : NarrowBlocks Φ x₀ l E δ χ D (fun _ => 1) r t e)
    (hNU : ∀ u ∈ U, NarrowBlocks Φ x₀ l E δ χ D (testFn ζ R u) r t e)
    (hε : stepError M x₀ l e A Lt K ρ r ≤ 1 / 2)
    -- Lemma 22.4
    (hspread : 0 < spreadMass H x₀ l E δ ψ χ Y₀ →
      IsProbabilityMeasure (spreadLaw H x₀ l E δ ψ χ Y₀) ∧ IsProbabilityMeasure (spreadComparison H x₀ l E δ ψ χ Y₀ D r t))
    -- Lemma 22.5, the moments and the tails
    {A' C₀ C₂ C₈ τ : ℝ} (hR : 2 ≤ R) (hA' : 1 ≤ A')
    (hpart : 0 < spreadMass H x₀ l E δ ψ χ Y₀ → ∀ m : ℝ, 0 ≤ m →
      (∀ u ∈ U, |∫ x, testFn ζ R u x ∂positionLaw Φ χ E δ r t ψ -
        ∫ x, testFn ζ R u x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t| ≤ m) →
      dBL (positionLaw Φ χ E δ r t ψ) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ≤
        C₀ * R⁻¹ + 2 * ((spreadComparison H x₀ l E δ ψ χ Y₀ D r t) {x | 2 * R < ‖x‖}).toReal + C₀ * R ^ 6 * m)
    (hmom : 0 < spreadMass H x₀ l E δ ψ χ Y₀ →
      Integrable (fun x : R3 => ‖x‖ ^ (2 : ℝ)) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ∧
      ∫ x, ‖x‖ ^ (2 : ℝ) ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t ≤ C₂ ∧
      Integrable (fun x : R3 => ‖x‖ ^ (8 : ℝ)) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ∧
      ∫ x, ‖x‖ ^ (8 : ℝ) ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t ≤ C₈ ∧
      Integrable (fun x : R3 => ‖x‖ ^ 4) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t))
    (hπ4 : Integrable (fun x : R3 => ‖x‖ ^ 4) (positionLaw Φ χ E δ r t ψ))
    (htail : ∫ x in {y : R3 | A' < ‖y‖}, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ ≤ τ) :
    0 < spreadMass H x₀ l E δ ψ χ Y₀ ∧ IsProbabilityMeasure (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ∧
      |filterMass Φ χ E δ ψ / spreadMass H x₀ l E δ ψ χ Y₀ - 1| +
          dBL (positionLaw Φ χ E δ r t ψ) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) +
          |∫ x, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ - ∫ x, ‖x‖ ^ 4 ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t| ≤
        2 * stepError M x₀ l e A Lt K ρ r + (1 + 4 * A' ^ 4) *
          (C₀ * R⁻¹ + 2 * (C₂ / (2 * R) ^ (2 : ℝ)) + C₀ * R ^ 6 * (2 * stepError M x₀ l e A Lt K ρ r)) + τ +
          A' ^ (-4 : ℝ) * C₈ := by
  set Z := filterMass Φ χ E δ ψ
  set Z' := spreadMass H x₀ l E δ ψ χ Y₀
  set ε := stepError M x₀ l e A Lt K ρ r
  have hε0 : 0 ≤ ε := by
    unfold ε stepError
    have : (0 : ℝ) ≤ Fintype.card (shellBall x₀ (l + 1) × Fin M) := Nat.cast_nonneg _
    positivity
  -- f = 1
  have hone := inner_test_close hAlg hΦ hH hχ hc hsupp hδ h₁ h₂ hψ hdec hY₀ hYpsd hK hK0 hW D (f := fun _ => 1)
    measurable_const (fun _ => by simp) le_rfl (fun u v => by simp) hA hr he hN1
  rw [inner_testOp_eq hZ measurable_const (fun _ => zero_le_one) (fun _ => le_rfl), mainTerm_one hχ hc,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hone
  have hprob := isProbabilityMeasure_positionLaw (r := r) (t := t) hAlg hΦ hZ
  have hint1 : ∫ x, (fun _ => (1 : ℝ)) x ∂positionLaw Φ χ E δ r t ψ = 1 := by simp
  rw [hint1, mul_one] at hone
  have hone' : |Z - Z'| ≤ ε * Z := by
    refine hone.trans (Eq.trans_le ?_ (mul_le_mul_of_nonneg_right
      (stepError_mono M x₀ l hA0 hK0 hρ hr hLt (L := 0)) hZ.le))
    simp only [stepError]
    ring
  obtain ⟨hZ'pos, hratio⟩ := ratio_bound hZ hε hone'
  obtain ⟨hΓ, hρt⟩ := hspread hZ'pos
  obtain ⟨h2, h2b, h8, h8b, hρ4⟩ := hmom hZ'pos
  refine ⟨hZ'pos, hρt, ?_⟩
  -- the tests
  have htest : ∀ u ∈ U, |∫ x, testFn ζ R u x ∂positionLaw Φ χ E δ r t ψ -
      ∫ x, testFn ζ R u x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t| ≤ 2 * ε := by
    intro u hu
    have hf : Measurable (testFn ζ R u) := (contDiff_testFn hζ R u).continuous.measurable
    have hL := abs_testFn_sub_le hζ hLip u
    have hcl := inner_test_close hAlg hΦ hH hχ hc hsupp hδ h₁ h₂ hψ hdec hY₀ hYpsd hK hK0 hW D hf
      (abs_testFn_le hζ1 R u) hLt hL hA hr he (hNU u hu)
    rw [inner_testOp_eq hZ hf (testFn_nonneg R u) (testFn_le_one hζ1 R u),
      mainTerm_eq hχ hc D ψ hYpsd hδ.le hZ'pos hf (abs_testFn_le hζ1 R u), ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hcl
    have hb : |∫ x, testFn ζ R u x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x => ?_)).trans (by simp)
      rw [Real.norm_eq_abs]
      exact abs_testFn_le hζ1 R u x
    exact test_bound hZ hone' hcl hb
  have hfin := final_bound hR hA' (hpart hZ'pos (2 * ε) (by linarith) htest) h2 h2b h8 h8b hπ4 hρ4 htail
  linarith

end QD.Critical
