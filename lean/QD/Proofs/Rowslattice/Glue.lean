module

public import QD.Proofs.Rowslattice.LevelAssert
public import QD.Proofs.Rowslattice.ContB
public import QD.Lib.RandomLocalCore

/-!
# Proposition 18.2: the hypotheses of `level_assertion` from the inputs

The data of `level_assertion` at one level `j`, in the shapes the inputs give them:
* the mesh matrices `dofOf μc M J E'`: a matrix with `IsDiffusionMatrixJ` for the canonical choice `solOf M J E'` of upper
  solutions (it exists by `IsCoeffLimit`, `exists_isDiffusionMatrixJ`);
* `e₀ = |C| J^{-c}` from (17.6), `eₑ = |C|(J^{-c} + J^{800} r^{-10})` from (17.7) (Proposition 17.2), `ρ_M ≥ 1/2`
  (`half_le_of_coeffLimit`, from `ρ_J ≥ 1/2`), `‖a_M‖ ≤ K_a`, `m = min(4 - a², 4 - b²)`;
* `Cont4 lo hi J^{-2ν₁} (|C| J^{12ν₁})` from x.rows-continuum (4) (`cont4_of_stmt`, `cont4_mono`), Loewner bounds from (2);
* the boundary blocks with `L_b = 3J^{ν₂/20}` (x.lag-event and (18.20));
* the heights `ηl = r^{-2}J^{-ν₁}/2`, `θ = J^{-2ν₁}`.
The total error is `numErr`; the numerics (`numErr ≤ J^{-ν₂/10}`) are a separate step.
-/

@[expose] public section

open scoped Matrix ContDiff

namespace QD.Rowslattice

open QD.Lib.ResolventLimit QD.Lib.RandomLocalCore

/-- The canonical choice of upper solutions at `(s_J, E + iJ^{-10})`. -/
noncomputable def solOf (M : ℕ) (J E : ℝ) : UpperSolMap M :=
  (QD.Lib.DMGood.exists_upperSolutionChoice M (timeOf J) (auxParam E J)).choose

lemma solOf_spec (M : ℕ) (J E : ℝ) : IsUpperSolutionChoice (timeOf J) (auxParam E J) (solOf M J E) :=
  (QD.Lib.DMGood.exists_upperSolutionChoice M (timeOf J) (auxParam E J)).choose_spec

/-- The mesh matrix at the energy `E`: a matrix `𝒟_{M,J}(E)` for the canonical choice `solOf M J E`. -/
noncomputable def dofOf (μc : MeasureTheory.Measure Cond) (M : ℕ) (J E : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Classical.epsilon fun D => IsDiffusionMatrixJ (inputLaw μc) (solOf M J E) E J D

lemma isDiffusionMatrixJ_dofOf {μc : MeasureTheory.Measure Cond} {M : ℕ} {B E : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ : ℝ} (hlim : IsCoeffLimit μc M B E a ρ) (j : ℕ) :
    IsDiffusionMatrixJ (inputLaw μc) (solOf M (lengthJ M B j) E) E (lengthJ M B j) (dofOf μc M (lengthJ M B j) E) :=
  Classical.epsilon_spec (exists_isDiffusionMatrixJ hlim j (solOf_spec M _ E))

/-- **`ρ_M ≥ 1/2`** from `ρ_J ≥ 1/2` at every level (the masses converge to `ρ_M`). -/
lemma half_le_of_coeffLimit {μc : MeasureTheory.Measure Cond} {M : ℕ} {B E : ℝ} {a : Matrix (Fin 3) (Fin 3) ℝ}
    {ρ : ℝ} (hlim : IsCoeffLimit μc M B E a ρ)
    (hm : ∀ (j : ℕ) (sol : UpperSolMap M), IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ A, IsCoeffMatrixJ (inputLaw μc) sol E (lengthJ M B j) A → 1 / 2 ≤ massJ (inputLaw μc) sol E (lengthJ M B j)) :
    1 / 2 ≤ ρ := by
  obtain ⟨hex, hconv⟩ := hlim (fun j => solOf M (lengthJ M B j) E) (fun j => solOf_spec M _ E)
  choose A hA using hex
  exact ge_of_tendsto' (hconv A hA).2 fun j => hm j _ (solOf_spec M _ E) (A j) (hA j)

/-- `Cont4` is monotone in the constant. -/
lemma cont4_mono {lo hi θ K K' : ℝ} {f : R3 → ℝ} (h : Cont4 lo hi θ K f) (hK : K ≤ K') : Cont4 lo hi θ K' f := by
  intro D hDs hDl κ hκ u
  obtain ⟨h1, h2, h3, h4⟩ := h D hDs hDl κ hκ u
  refine ⟨h1, h2, h3.trans hK, fun W hW => ⟨(h4 W hW).1, (h4 W hW).2.trans ?_⟩⟩
  have : 0 ≤ matOpNorm W := by unfold matOpNorm; exact norm_nonneg _
  exact mul_le_mul_of_nonneg_right hK this

/-- The total error of `level_assertion` at the parameters of the glue. -/
noncomputable def numErr (M : ℕ) (r J ν₁ ν₂ ε δ CK Cl c Ka m : ℝ) : ℝ :=
  ε + ((r : ℝ) ^ 2)⁻¹ * (M * (((siteBall (r * J ^ ν₁)).card * M : ℝ) *
      (J ^ ν₁ * ((4 * ((r : ℝ) ^ 20)⁻¹) * ((((r : ℝ) ^ 2)⁻¹ * J ^ (-ν₁) / 2)⁻¹ ^ 3))))) +
    (|CK| * J ^ (6 * (2 * ν₁)) * ((r : ℝ) ^ 2 * (2 * ((r : ℝ) ^ 20)⁻¹)) +
      |CK| * J ^ (6 * (2 * ν₁)) * (|Cl| * J ^ (-c) + |Cl| * J ^ (-c) +
        (2 / (1 / 2) * (|Cl| * (J ^ (-c) + J ^ (800 : ℝ) * ((r : ℝ) ^ 10)⁻¹)) +
          2 * Ka * (((r : ℝ) ^ 10)⁻¹ / √m / (1 / 2) +
            |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * ((r : ℝ) ^ 10)⁻¹) / (1 / 2) ^ 2)))) *
      (3 * J ^ (ν₂ / 20) + δ) +
    |CK| * J ^ (6 * (2 * ν₁)) * (M * (((r : ℝ) ^ 10)⁻¹ * ((etaOf J)⁻¹ * (etaOf J)⁻¹))) +
    |CK| * J ^ (6 * (2 * ν₁)) * δ

variable {M : ℕ}

/-- **The assertion at one level from the inputs' data**, on `goodSet` with the mesh matrices `dofOf`. -/
lemma level_assertion_of_data {h : Mat M} {μc : MeasureTheory.Measure Cond} {B : ℝ} {j r : ℕ}
    {ν₁ ν₂ a b ε δ lo hi CK Cl c Ka Csupp : ℝ} {Lf : List (R3 → ℝ)}
    {aM : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {ρM : ℝ → ℝ}
    (hh : h ∈ goodSet M (meshQ r (lengthJ M B j) ν₁ (energyMesh a b r) (siteBall (Csupp * r))
      (siteBall (r * lengthJ M B j ^ ν₁)) Lf (dofOf μc M (lengthJ M B j))) ((r ^ 2)⁻¹) (etaOf (lengthJ M B j)) ε a b δ
      (siteBall (Csupp * r)))
    (hr : 2 ≤ (r : ℝ)) (hJ : 1 ≤ lengthJ M B j) (hJν : 2 ≤ lengthJ M B j ^ ν₁)
    (hJr : 2 * lengthJ M B j ^ ν₁ ≤ (r : ℝ) ^ 18) (hν₁ : 0 < ν₁) (ha₀ : -2 < a) (hab : a ≤ b) (hb₀ : b < 2)
    {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M} (hΦ : UnboundedSpectral.IsBorelCalculus (hamOp h).closure Φ)
    (hLf : ∀ f ∈ Lf, ContDiff ℝ ∞ f ∧ tsupport f ⊆ Metric.closedBall 0 (lengthJ M B j ^ ν₁) ∧
      ∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M B j ^ ν₁)
    (hC4 : ∀ f : R3 → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Metric.closedBall 0 (lengthJ M B j ^ ν₁) →
      (∀ i ≤ 12, ∀ u, ‖iteratedFDeriv ℝ i f u‖ ≤ lengthJ M B j ^ ν₁) →
      Cont4 lo hi (lengthJ M B j ^ (-(2 * ν₁))) (CK * lengthJ M B j ^ (6 * (2 * ν₁))) f)
    (hlim : ∀ E ∈ Set.Icc a b, IsCoeffLimit μc M B E (aM E) (ρM E))
    (hlimit : ∀ E ∈ Set.Icc a b, ∀ (j : ℕ) (sol : UpperSolMap M) (A : Matrix (Fin 3) (Fin 3) ℝ),
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      IsCoeffMatrixJ (inputLaw μc) sol E (lengthJ M B j) A →
      matOpNorm (diffusionMatrixOf (vStarReal E) (massJ (inputLaw μc) sol E (lengthJ M B j)) A -
          diffusionMatrixOf (vStarReal E) (ρM E) (aM E)) + matOpNorm (A - aM E) +
          |massJ (inputLaw μc) sol E (lengthJ M B j) - ρM E| ≤ Cl * lengthJ M B j ^ (-c) ∧
        |massJ (inputLaw μc) sol E (lengthJ M B j) - ρM E| ≤ Cl * lengthJ M B j ^ (-(1 / 4 : ℝ)))
    (hen : ∀ E ∈ Set.Icc a b, ∀ E' ∈ Set.Icc a b, ∀ j : ℕ,
      matOpNorm (aM E - aM E') + |ρM E - ρM E'| ≤ Cl * (lengthJ M B j ^ (-c) + lengthJ M B j ^ (800 : ℝ) * |E - E'|))
    (hLw : ∀ E ∈ Set.Icc a b, ∀ sol : UpperSolMap M,
      IsUpperSolutionChoice (timeOf (lengthJ M B j)) (auxParam E (lengthJ M B j)) sol →
      ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E (lengthJ M B j) D →
        IsLoewnerBetween lo hi D)
    (hρ : ∀ E ∈ Set.Icc a b, 1 / 2 ≤ ρM E) (ha : ∀ E ∈ Set.Icc a b, matOpNorm (aM E) ≤ Ka)
    (hlag : ∀ E' ∈ Set.Icc a b, ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
      ∃ B₁ B₂ : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E' x y B₁ ∧
        IsBoundaryBlock Φ E' y x B₂ ∧ matOpNorm ((2 * Complex.I)⁻¹ • (B₁ - B₂ᴴ)) ≤ 3 * lengthJ M B j ^ (ν₂ / 20))
    (hnum : numErr M r (lengthJ M B j) ν₁ ν₂ ε δ CK Cl c Ka (min (4 - a ^ 2) (4 - b ^ 2)) ≤
      lengthJ M B j ^ (-(ν₂ / 10))) :
    let J := lengthJ M B j
    ∀ E ∈ Set.Icc a b,
      ∀ sol : UpperSolMap M, IsUpperSolutionChoice (timeOf J) (auxParam E J) sol →
        (∃ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D) ∧
        ∀ D : Matrix (Fin 3) (Fin 3) ℝ, IsDiffusionMatrixJ (inputLaw μc) sol E J D →
        ∀ z₁ z₂ : ℂ, IsRowPair r J ν₁ E z₁ z₂ →
        ∀ f ∈ Lf,
        ∀ x y : Site, Site.norm x ≤ Csupp * r → Site.norm y ≤ Csupp * r →
          ∃ Bxy Byx : Matrix (Fin M) (Fin M) ℂ, IsBoundaryBlock Φ E x y Bxy ∧ IsBoundaryBlock Φ E y x Byx ∧
            let T : Hil M →L[ℂ] Hil M := Φ (fun s => ((s : ℂ) - z₂)⁻¹) ∘L
              siteMultiplier M (fun z => ((sampleScaled (r : ℝ) f z : ℝ) : ℂ)) ∘L Φ (fun s => ((s : ℂ) - z₁)⁻¹)
            matOpNorm (((r : ℂ) ^ 2)⁻¹ • siteBlock M T x y -
                rowSolutionPair D r z₁ z₂ f ((r : ℝ)⁻¹ • Site.toE x) • ((2 * Complex.I)⁻¹ • (Bxy - Byxᴴ))) ≤
              J ^ (-(ν₂ / 10)) := by
  set J := lengthJ M B j with hJdef
  have hr0 : (0 : ℝ) < r := by linarith
  have hJ0 : 0 < J := by linarith
  have hJν0 : 0 < J ^ ν₁ := Real.rpow_pos_of_pos hJ0 _
  have hJneg : J ^ (-ν₁) = (J ^ ν₁)⁻¹ := Real.rpow_neg hJ0.le _
  have hηl : 0 < ((r : ℝ) ^ 2)⁻¹ * J ^ (-ν₁) / 2 := by positivity
  have hηl' : ((r : ℝ) ^ 2)⁻¹ * J ^ (-ν₁) / 2 + ((r : ℝ) ^ 20)⁻¹ ≤ ((r : ℝ) ^ 2)⁻¹ * J ^ (-ν₁) := by
    have k : ((r : ℝ) ^ 20)⁻¹ ≤ ((r : ℝ) ^ 2)⁻¹ * J ^ (-ν₁) / 2 := by
      rw [hJneg, show ((r : ℝ) ^ 20)⁻¹ = ((r : ℝ) ^ 2)⁻¹ * ((r : ℝ) ^ 18)⁻¹ by
        rw [← mul_inv, ← pow_add]]
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [div_eq_mul_inv, ← mul_inv]
      exact inv_anti₀ (by positivity) (by linarith)
    linarith
  have hθ : J ^ (-(2 * ν₁)) ≤ (r : ℝ) ^ 2 * (((r : ℝ) ^ 2)⁻¹ * J ^ (-ν₁) / 2) := by
    rw [← mul_div_assoc, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, hJneg,
      show -(2 * ν₁) = -ν₁ + -ν₁ by ring, Real.rpow_add hJ0, hJneg, le_div_iff₀ (by norm_num)]
    rw [mul_assoc]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [inv_mul_le_iff₀ hJν0]
    linarith
  have hCK : 0 ≤ |CK| * J ^ (6 * (2 * ν₁)) := by positivity
  have hm := min_four_sub_sq_pos ha₀ hab hb₀
  refine level_assertion (θ := J ^ (-(2 * ν₁))) (K := |CK| * J ^ (6 * (2 * ν₁)))
    (e₀ := |Cl| * J ^ (-c)) (eₑ := |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * ((r : ℝ) ^ 10)⁻¹)) (ρlo := 1 / 2)
    (lo := lo) (hi := hi) (Lb := 3 * J ^ (ν₂ / 20)) (Ka := Ka) (m := min (4 - a ^ 2) (4 - b ^ 2)) (aM := aM) (ρM := ρM)
    hh hr hJ hν₁ hab (Real.rpow_pos_of_pos hJ0 _) hΦ hηl hηl' hθ
    (fun f hf => ?_) hCK hlim ?_ hLw ?_ ?_ (by norm_num) hρ ha hm (fun E' hE' => min_le_four_sub_sq hE') hlag hnum
  · obtain ⟨hs, hsupp, hb⟩ := hLf f hf
    exact ⟨hsupp, fun u => norm_le_of_iteratedFDeriv hb u,
      cont4_mono (hC4 f hs hsupp hb) (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))⟩
  · intro E hE sol A hsol hA
    refine le_trans ?_ ((hlimit E hE j sol A hsol hA).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    have h1 : 0 ≤ matOpNorm (A - aM E) := by unfold matOpNorm; exact norm_nonneg _
    linarith [abs_nonneg (massJ (inputLaw μc) sol E J - ρM E)]
  · intro E' hE'
    have hD := isDiffusionMatrixJ_dofOf (hlim E' hE') j
    refine ⟨isSymm_of_isDiffusionMatrixJ hD, hLw E' hE' _ (solOf_spec M J E') _ hD, ?_⟩
    obtain ⟨A, hA, hDA⟩ := hD
    rw [hDA]
    refine le_trans ?_ ((hlimit E' hE' j _ A (solOf_spec M J E') hA).1.trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))
    have h1 : 0 ≤ matOpNorm (A - aM E') := by unfold matOpNorm; exact norm_nonneg _
    linarith [abs_nonneg (massJ (inputLaw μc) (solOf M J E') E' J - ρM E')]
  · intro E hE E' hE' hEE'
    refine (hen E' hE' E hE j).trans ?_
    rw [abs_sub_comm] at hEE'
    have hJ8 : 0 ≤ J ^ (800 : ℝ) := by positivity
    calc Cl * (J ^ (-c) + J ^ (800 : ℝ) * |E' - E|) ≤ |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * |E' - E|) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cl| * (J ^ (-c) + J ^ (800 : ℝ) * ((r : ℝ) ^ 10)⁻¹) := by gcongr

end QD.Rowslattice
