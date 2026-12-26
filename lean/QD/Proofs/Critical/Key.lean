module

public import QD.Proofs.Critical.Point
public import QD.Proofs.Critical.Levels
public import QD.Statements.M16.M16Spread
public import QD.Lib.TailMoments

/-!
# Proposition 22.2: the conclusions at one realization, one centre, one preparation and one width

proof of Proposition 22.2: `key` is `realization` at the scales of the level `J` of `r` (`R = J^{σ/2}`, `A = J^{σ/16}`)
followed by the final count; `point` derives its inputs from the events of Corollary 19.5, Proposition 21.4 and Lemma 22.6, from
Proposition 19.3 (a),
Lemma 22.4 and Lemma 22.5.
-/

@[expose] public section

open MeasureTheory Real UnboundedSpectral
open scoped ContDiff Matrix ComplexOrder

namespace QD.Critical

variable {M : ℕ} {H : Mat M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} {x₀ : Site} {l : ℕ} {E δ : ℝ} {χ : ℝ → ℝ}

/-- The constant `A = ∑_{k,k'} ∫ |\hat{F_k}| |\hat{F_{k'}}|`. -/
noncomputable def profileConst (χ : ℝ → ℝ) (l : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (l + 2), ∑ k' ∈ Finset.range (l + 2),
    ∫ s, ‖fourierR (fun θ => (monomialProfile k χ θ : ℂ)) s‖ * ‖fourierR (fun θ => (monomialProfile k' χ θ : ℂ)) s‖

lemma profileConst_nonneg (χ : ℝ → ℝ) (l : ℕ) : 0 ≤ profileConst χ l :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)

lemma le_profileConst (χ : ℝ → ℝ) (l : ℕ) : ∀ k ∈ Finset.range (l + 2), ∀ k' ∈ Finset.range (l + 2),
    ∫ s, ‖fourierR (fun θ => (monomialProfile k χ θ : ℂ)) s‖ * ‖fourierR (fun θ => (monomialProfile k' χ θ : ℂ)) s‖ ≤
      profileConst χ l := by
  intro k hk k' hk'
  have h0 : ∀ i ∈ Finset.range (l + 2), ∀ i' ∈ Finset.range (l + 2), 0 ≤
      ∫ s, ‖fourierR (fun θ => (monomialProfile i χ θ : ℂ)) s‖ * ‖fourierR (fun θ => (monomialProfile i' χ θ : ℂ)) s‖ :=
    fun _ _ _ _ => integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine le_trans ?_ (Finset.single_le_sum (fun i hi => Finset.sum_nonneg (h0 i hi)) hk)
  exact Finset.single_le_sum (h0 k hk) hk'

lemma tsupport_monomial_subset (χ : ℝ → ℝ) (k : ℕ) : tsupport (monomialProfile k χ) ⊆ tsupport χ := by
  have h : monomialProfile k χ = (fun θ : ℝ => θ ^ k) * χ := rfl
  rw [h]
  exact tsupport_mul_subset_right

lemma hasCompactSupport_of_tsupport {χ : ℝ → ℝ} (h : tsupport χ ⊆ Set.Ioo (-1) 1) : HasCompactSupport χ :=
  (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset (isClosed_tsupport χ)
    (h.trans Set.Ioo_subset_Icc_self)

/-- `(J^{σ/16})^8 = J^{σ/2}`. -/
lemma scaleY_pow_eight (M : ℕ) (B σ : ℝ) (j : ℕ) (hJ : 0 ≤ lengthJ M B j) :
    scaleY M B σ j ^ 8 = lengthJ M B j ^ (σ / 2) := by
  rw [scaleY, rpow_pow_nat hJ]
  congr 1
  push_cast
  ring

/-- The rpow `|x|^4` and the power `|x|^4` agree. -/
lemma rpow_four (x : ℝ) : x ^ (4 : ℝ) = x ^ 4 := by
  rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

/-- The constant of the error of Step 3, uniform in the centre. -/
noncomputable def epsConst (χ : ℝ → ℝ) (l : ℕ) (Cg : ℝ) (M : ℕ) : ℝ :=
  (1 + profileConst χ l * Cg * ((l : ℝ) + 1)) * ((2 * ((l + 1 : ℕ) : ℝ) + 1) ^ 3 * M) * ((l : ℝ) + 2)

lemma epsConst_nonneg (χ : ℝ → ℝ) (l : ℕ) {Cg : ℝ} (hCg : 0 ≤ Cg) (M : ℕ) : 0 ≤ epsConst χ l Cg M := by
  have := profileConst_nonneg χ l
  unfold epsConst
  positivity

/-- The moment constant `max(C, 0)(C_supp^p + T^{p/2} + 1)` of `ρ_t`. -/
noncomputable def momConst (C Csupp T p : ℝ) : ℝ :=
  max C 0 * (Csupp ^ p + T ^ (p / 2) + 1)

lemma momConst_nonneg (C : ℝ) {Csupp T : ℝ} (hC : 0 ≤ Csupp) (hT : 0 ≤ T) (p : ℝ) : 0 ≤ momConst C Csupp T p :=
  mul_nonneg (le_max_right _ _) (add_nonneg (add_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg hT _)) zero_le_one)

/-- **`realization` at the level of `r`**, with the final count. -/
theorem key (hAlg : BorelCalculusAlgebra.Stmt) (hΦ : IsBorelCalculus (hamOp H).closure Φ)
    (hH : IsShellSetting H) {j₁ j₂ : ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Set.Ioo (-1) 1) (hδ : 0 < δ) (h₁ : j₁ ≤ E - δ) (h₂ : E + δ ≤ j₂) {ψ : Hil M}
    (hψ : IsLocalPreparation M l x₀ ψ)
    (hdec : (1 ≤ l → ψ = extendCubeVec (∑ k ∈ Finset.range (l + 2),
        ((δ⁻¹ : ℂ) • (matCompress H (shellBall x₀ (2 * l + 2)) (shellBall x₀ (2 * l + 2)) - (E : ℂ) • 1)) ^ k *ᵥ
          restrictToCube (shellBall x₀ (2 * l + 2)) (extendCubeVec (shellCoeff H x₀ l E δ ψ k)))))
    {Y₀ : Matrix (shellBall x₀ (l + 1) × Fin M) (shellBall x₀ (l + 1) × Fin M) ℂ}
    (hY₀ : IsImBoundaryMatrix Φ E (shellBall x₀ (l + 1)) Y₀) (hYpsd : Y₀.PosSemidef) {K : ℝ} (hK1 : 1 ≤ K)
    (hK : ∀ p q, ‖Y₀ p q‖ ≤ K) {σ B β J r t : ℝ} (hKr : K ≤ r ^ (β / 10 ^ 7)) (hZ : 0 < filterMass Φ χ E δ ψ)
    (hW : δ * ∑ k ∈ Finset.range (l + 2), vecNorm2 (spreadCoeff H x₀ l E δ ψ k) ^ 2 ≤
      r ^ (β / 10 ^ 6) * filterMass Φ χ E δ ψ)
    (D : Matrix (Fin 3) (Fin 3) ℝ) {ζ : R3 → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζ1 : ∀ x, |ζ x| ≤ 1) {Cg : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ R : ℝ, 1 ≤ R → ∀ u x : R3, ∀ i ≤ 12, ‖iteratedFDeriv ℝ i (testFn ζ R u) x‖ ≤ Cg * R ^ 12)
    (hσ : 0 < σ) (hσ1 : σ < 1 / 8000) (hB1 : 1 < B) (hβ : 0 < β) (hβσ : 8000 * B * β ≤ σ) (hJ1 : 1 ≤ J)
    (hr1 : J ^ (200 : ℝ) ≤ r) (hr2 : r < J ^ (200 * B)) (hR2 : 2 ≤ (J ^ (σ / 16)) ^ 8) (U : Finset R3)
    (hN1 : NarrowBlocks Φ x₀ l E δ χ D (fun _ => 1) r t (J ^ (-(150 * σ))))
    (hNU : ∀ u ∈ U, NarrowBlocks Φ x₀ l E δ χ D (testFn ζ ((J ^ (σ / 16)) ^ 8) u) r t (J ^ (-(150 * σ))))
    (hspread : 0 < spreadMass H x₀ l E δ ψ χ Y₀ →
      IsProbabilityMeasure (spreadLaw H x₀ l E δ ψ χ Y₀) ∧ IsProbabilityMeasure (spreadComparison H x₀ l E δ ψ χ Y₀ D r t))
    {C₀ C₂ C₈ : ℝ} (hC₀ : 0 ≤ C₀) (hC₂ : 0 ≤ C₂)
    (hpart : 0 < spreadMass H x₀ l E δ ψ χ Y₀ → ∀ m : ℝ, 0 ≤ m →
      (∀ u ∈ U, |∫ x, testFn ζ ((J ^ (σ / 16)) ^ 8) u x ∂positionLaw Φ χ E δ r t ψ -
        ∫ x, testFn ζ ((J ^ (σ / 16)) ^ 8) u x ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t| ≤ m) →
      dBL (positionLaw Φ χ E δ r t ψ) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ≤
        C₀ * ((J ^ (σ / 16)) ^ 8)⁻¹ + 2 * ((spreadComparison H x₀ l E δ ψ χ Y₀ D r t)
          {x | 2 * (J ^ (σ / 16)) ^ 8 < ‖x‖}).toReal + C₀ * ((J ^ (σ / 16)) ^ 8) ^ 6 * m)
    (hmom : 0 < spreadMass H x₀ l E δ ψ χ Y₀ →
      Integrable (fun x : R3 => ‖x‖ ^ (2 : ℝ)) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ∧
      ∫ x, ‖x‖ ^ (2 : ℝ) ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t ≤ C₂ ∧
      Integrable (fun x : R3 => ‖x‖ ^ (8 : ℝ)) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ∧
      ∫ x, ‖x‖ ^ (8 : ℝ) ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t ≤ C₈ ∧
      Integrable (fun x : R3 => ‖x‖ ^ 4) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t))
    (hπ4 : Integrable (fun x : R3 => ‖x‖ ^ 4) (positionLaw Φ χ E δ r t ψ))
    (htail : ∫ x in {y : R3 | J ^ (σ / 16) < ‖y‖}, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ ≤ ((J ^ (σ / 16)) ^ 4)⁻¹)
    (hbig : 2 * epsConst χ l Cg M ≤ J ^ (149 * σ))
    (hC : 2 * epsConst χ l Cg M + 5 * C₀ + 5 * C₂ + 10 * C₀ * epsConst χ l Cg M + 1 + C₈ ≤ (J ^ (σ / 16)) ^ 2) :
    0 < spreadMass H x₀ l E δ ψ χ Y₀ ∧ IsProbabilityMeasure (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) ∧
      |filterMass Φ χ E δ ψ / spreadMass H x₀ l E δ ψ χ Y₀ - 1| +
          dBL (positionLaw Φ χ E δ r t ψ) (spreadComparison H x₀ l E δ ψ χ Y₀ D r t) +
          |∫ x, ‖x‖ ^ 4 ∂positionLaw Φ χ E δ r t ψ - ∫ x, ‖x‖ ^ 4 ∂spreadComparison H x₀ l E δ ψ χ Y₀ D r t| ≤
        r ^ (-(σ / (1600 * B))) := by
  have hJ0 : 0 < J := by linarith
  have hr : 0 < r := lt_of_lt_of_le (Real.rpow_pos_of_pos hJ0 _) hr1
  have hRJ : (J ^ (σ / 16)) ^ 8 = J ^ (σ / 2) := by
    rw [rpow_pow_nat hJ0.le]
    congr 1
    push_cast
    ring
  have hst : stepError M x₀ l (J ^ (-(150 * σ))) (profileConst χ l) (Cg * ((J ^ (σ / 16)) ^ 8) ^ 12) K
      (r ^ (β / 10 ^ 6)) r = levelError σ β (profileConst χ l) Cg (Fintype.card (shellBall x₀ (l + 1) × Fin M)) l J r K := by
    rw [hRJ]
    exact stepError_eq M x₀ l σ β (profileConst χ l) Cg J r K
  have hlev := levelError_le_half hσ hσ1 hB1 hβ hβσ (profileConst_nonneg χ l) hCg0 (Nat.cast_nonneg _) (card_le M x₀ l)
    (Nat.cast_nonneg l) hJ1 hr1 hr2 hK1 hKr hbig
  obtain ⟨hZ', hρt, hb⟩ := realization (e := J ^ (-(150 * σ))) (R := (J ^ (σ / 16)) ^ 8)
    (Lt := Cg * ((J ^ (σ / 16)) ^ 8) ^ 12) (A' := J ^ (σ / 16)) (C₀ := C₀) (C₂ := C₂) (C₈ := C₈)
    (τ := ((J ^ (σ / 16)) ^ 4)⁻¹) hAlg hΦ hH hχ hc hsupp hδ h₁ h₂ hψ hdec hY₀ hYpsd (by linarith) hK
    (Real.rpow_nonneg hr.le _) hZ hW D (profileConst_nonneg χ l) (le_profileConst χ l) hr (Real.rpow_nonneg hJ0.le _)
    hζ hζ1 (by positivity) (fun u x => hCg _ (by linarith) u x 1 (by norm_num)) U hN1 hNU
    ((le_of_eq hst).trans hlev.1) hspread hR2 (Real.one_le_rpow hJ1 (by positivity)) hpart hmom hπ4 htail
  exact ⟨hZ', hρt, hb.trans (total_level_le hσ (by linarith) hJ1 hr hr2 ((le_of_eq hst).trans hlev.2) le_rfl
    (epsConst_nonneg χ l hCg0 M) hC₀ hC₂ hC)⟩

end QD.Critical
