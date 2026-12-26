module

public import QD.Proofs.PHomog.Identify
public import QD.Proofs.PHomog.Mass
public import QD.Defs.Observables.Laws

/-!
# Proposition 16.1 at one length

Given the facts of `EllipticClaim` on the samples with (C3) with distance `ε ≤ c_*` of `B_J` to `diag(c, 1)`, the square
integrability
of `B_J F`, the invariance of the law under the translations and the uniqueness of the upper solutions: the six conclusions of
Proposition 16.1 at `(M, E, j)`, with any `C ≥ √(4/c_*)` such that `ε/(4c_*) + M^{-0.40} log(eM) ≤ CM^{-0.38}`.
-/

@[expose] public section

open MeasureTheory Filter QD.Lib.AhomEnergy
open scoped Matrix

namespace QD.PHomog

open QD.Lib.HomogStat QD.Lib.StatField

variable {M : ℕ} {μ : Measure Cond} {cstar : ℝ} {Rdep : ℕ}

/-- `|ρ_J - 1| ≤ M^{-0.40} log(eM)`. -/
lemma massJ_sub_le (hM : 1 ≤ M) {P : Measure (Input M)} [IsProbabilityMeasure P] {sol : UpperSolMap M} {E J : ℝ}
    (hint : Integrable (fun ω => auxMass sol E J ω 0) P) : |massJ P sol E J - 1| ≤ massClipRadius M := by
  have hb : ∀ ω, |auxMass sol E J ω 0 - 1| ≤ massClipRadius M := fun ω => auxMass_mem hM sol E J ω 0
  have h1 : ∫ ω, auxMass sol E J ω 0 ∂P ≤ ∫ _ω, (1 + massClipRadius M) ∂P :=
    integral_mono hint (integrable_const _) fun ω => by linarith [(abs_le.1 (hb ω)).2]
  have h2 : ∫ _ω, (1 - massClipRadius M) ∂P ≤ ∫ ω, auxMass sol E J ω 0 ∂P :=
    integral_mono (integrable_const _) hint fun ω => by linarith [(abs_le.1 (hb ω)).1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h1 h2
  rw [massJ, abs_le]
  constructor <;> linarith

/-- **Proposition 16.1 at one length.** -/
theorem atLength (hstab : QD.Stability.Stmt) (hμ : IsAdmissibleLaw μ cstar Rdep)
    (hinv : ∀ z, (inputLaw μ : Measure (Input M)).map (inputShift z) = inputLaw μ) (hM : 1 ≤ M) {E J ε : ℝ} (hJ : 1 ≤ J)
    (hε : 0 ≤ ε) (hεc : ε ≤ cstar) {sol : UpperSolMap M} (hsol : IsUpperSolutionChoice (timeOf J) (auxParam E J) sol)
    (hell : ∀ ω : Input M, (∀ x i, cstar ≤ ω.1 x i) → (∀ x, ω.1.degree x ≤ 1 / 2) → EllipticAt sol E J cstar ε ω)
    (hES : ∀ F, L2Field (inputLaw μ : Measure (Input M)) F → L2Field (inputLaw μ) (statApply sol E J F))
    (hr : massClipRadius M < 1) {C : ℝ} (hC1 : √(4 / cstar) ≤ C)
    (hC2 : ε / (4 * cstar) + massClipRadius M ≤ C * (M : ℝ) ^ (-(0.38 : ℝ))) :
    let P : Measure (Input M) := inputLaw μ
    Integrable (fun ω => auxMass sol E J ω 0) P ∧
      (∃ A, IsCoeffMatrixJ P sol E J A) ∧
      (∀ A, IsCoeffMatrixJ P sol E J A →
        A.PosDef ∧ 0 < massJ P sol E J ∧
        ∀ ahom, IsHomogenizedMatrix μ ahom →
          matOpNorm (A - ahom) + |massJ P sol E J - 1| ≤ C * (M : ℝ) ^ (-(0.38 : ℝ)) ∧
          IsLoewnerBetween cstar (1 / 4) ahom) ∧
      (∀ ξ : Fin 3 → ℝ, ∃ (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J ξ u w) ∧
      (∀ (ξ : Fin 3 → ℝ) (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J ξ u w →
        stNorm P (edgeScalarOf ξ ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
          (w : Input M → ℝ)) ≤ C * √(dotProduct ξ ξ)) ∧
      ∀ (i : Fin 3) (u : stGradClosure P) (w : Lp ℝ 2 P), IsCoeffMinimizer P sol E J (Pi.single i 1) u w →
        let p := edgeScalarOf (Pi.single i 1) ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
          (w : Input M → ℝ)
        let Bp := statApply sol E J p
        (∀ c', MemLp (fun ω => Bp ω c') 2 P) ∧
        (fun ω => Bp ω none) =ᵐ[P] 0 ∧
        (∀ f : Input M → ℝ, MemLp f 2 P →
          ∫ ω, ∑ i' : Fin 3, Bp ω (some i') * (f (inputShift (coordVec i') ω) - f ω) ∂P = 0) ∧
        ∀ A, IsCoeffMatrixJ P sol E J A → ∀ i' : Fin 3, (A *ᵥ Pi.single i 1) i' = ∫ ω, Bp ω (some i') ∂P := by
  intro P
  have : IsProbabilityMeasure μ := hμ.1
  have hcs : 0 < cstar := hμ.2.1
  have hc12 : cstar ≤ 1 / 12 := hμ.2.2.1
  have hstat : IsStationary μ := hμ.2.2.2.2.1
  have hellμ : IsElliptic cstar μ := hμ.2.2.2.2.2.2
  have hcb : CondBetween μ cstar := cond_bounds hcs hellμ
  have hsh := mp_shift (M := M) hinv
  have hA := avgSetting_of hμ hinv hJ hell hES
  have hF := formSetting_of_avg hA (half_pos hcs)
  have hdiag := fun F (hF' : L2Field (inputLaw μ : Measure (Input M)) F) => avg_diag hA hF'
  have hint : Integrable (fun ω => auxMass sol E J ω 0) P :=
    integrable_auxMass hstab hcs hc12 hM hJ hsol (c3_ae hμ) 0
  have hmass := massJ_sub_le hM hint
  choose hs hhs using fun i : Fin 3 => exists_isMin hF (Pi.single i 1)
  have hcoef : ∀ A, IsCoeffMatrixJ P sol E J A → A = coeffMat hF hs := fun A hA' =>
    eq_coeffMat hF hhs (fun _ _ h1 h2 h3 => eq_of_isSymm_of_quad h1 h2 h3) hA'
  refine ⟨hint, ⟨_, isCoeffMatrixJ_coeffMat hF hhs⟩, fun A hA' => ⟨posDef_of_isCoeffMatrixJ hF hhs hA', ?_, fun ahom hahom => ?_⟩,
    fun ξ => ?_, fun ξ u w hm => ?_, fun i u w hm => ?_⟩
  · have := (abs_le.1 hmass).1
    linarith
  · have hlo : ∀ ξ, cstar * (ξ ⬝ᵥ ξ) ≤ ahomQuad μ ξ := le_ahomQuad_of_stationary hcs hellμ hstat
    have hhi : ∀ ξ, ahomQuad μ ξ ≤ 1 / 4 * (ξ ⬝ᵥ ξ) := ahomQuad_le_quarter hcs hellμ hstat
    refine ⟨?_, fun ξ => by rw [hahom.2 ξ]; exact ⟨hlo ξ, hhi ξ⟩⟩
    have hK : 0 ≤ ε / (4 * cstar) := div_nonneg hε (by positivity)
    have hD : (A - ahom).IsSymm := by
      unfold Matrix.IsSymm
      rw [Matrix.transpose_sub, hA'.1.eq, hahom.1.eq]
    have hop := matOpNorm_le_of_quad hD hK fun ξ => by
      rw [Matrix.sub_mulVec, dotProduct_sub, hA'.2 ξ, hahom.2 ξ]
      have h1 := coeffQuadJ_le_ahom hF hdiag hcb hcs hε ξ
      have h2 := ahom_le_coeffQuadJ hF hdiag hcb hcs hstat hsh hε hεc (by linarith) ξ
      have h3 := hlo ξ
      have h4 := hhi ξ
      have hq : 0 ≤ ξ ⬝ᵥ ξ := Finset.sum_nonneg fun i _ => mul_self_nonneg (ξ i)
      have h5 : ε / cstar * ahomQuad μ ξ ≤ ε / (4 * cstar) * (ξ ⬝ᵥ ξ) := by
        have : ε / (4 * cstar) * (ξ ⬝ᵥ ξ) = ε / cstar * (1 / 4 * (ξ ⬝ᵥ ξ)) := by
          field_simp
        rw [this]
        exact mul_le_mul_of_nonneg_left h4 (div_nonneg hε hcs.le)
      rw [abs_le]
      constructor <;> nlinarith
    linarith
  · obtain ⟨h, hm⟩ := exists_isMin hF ξ
    exact ⟨h.1, h.2, (isCoeffMinimizer_iff hF ξ h.1 h.2).2 hm⟩
  · have hm' := isMin_norm_le hF ((isCoeffMinimizer_iff hF ξ u w).1 hm)
    have e : 2 / (cstar / 2) = 4 / cstar := by field_simp; norm_num
    rw [e] at hm'
    change √(stInner P (psi ((ξ, (u, w)) : Dom P)) (psi ((ξ, (u, w)) : Dom P))) ≤ C * √(ξ ⬝ᵥ ξ)
    calc √(stInner P (psi ((ξ, (u, w)) : Dom P)) (psi ((ξ, (u, w)) : Dom P))) ≤ √(4 / cstar * (ξ ⬝ᵥ ξ)) :=
          Real.sqrt_le_sqrt hm'
      _ = √(4 / cstar) * √(ξ ⬝ᵥ ξ) := Real.sqrt_mul (by positivity) _
      _ ≤ C * √(ξ ⬝ᵥ ξ) := mul_le_mul_of_nonneg_right hC1 (Real.sqrt_nonneg _)
  · have hm' := (isCoeffMinimizer_iff hF (Pi.single i 1) u w).1 hm
    have e : edgeScalarOf (Pi.single i 1) ((u : Lp (EuclideanSpace ℝ (Fin 3)) 2 P) : Input M → EuclideanSpace ℝ (Fin 3))
        (w : Input M → ℝ) = psi ((Pi.single i 1, (u, w)) : Dom P) := rfl
    simp only [e]
    refine ⟨hF.memLp (psi ((Pi.single i 1, (u, w)) : Dom P)) (l2_psi _), flux_scalar hF hm',
      fun f hf => flux_edge hF hm' hf, fun A hA' i' => ?_⟩
    rw [hcoef A hA', Matrix.mulVec_single_one]
    exact flux_mean hF hhs i i' hm'

end QD.PHomog
