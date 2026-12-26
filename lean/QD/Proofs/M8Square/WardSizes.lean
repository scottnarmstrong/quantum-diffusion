module

public import QD.Proofs.M8Square.Ward
public import QD.Lib.SqNormMul
public import QD.Lib.MatImPart
public import QD.Lib.SiteRows
public import QD.Lib.M8Shared
public import QD.Defs.M3.Data
public import QD.Lib.OrbDisplaceZero
public import QD.Lib.BranchRegularity.Limit

/-!
# Lemma 13.10, Step 1: the sizes at order zero from the Ward identity

"The hypotheses at order zero follow from (8.9) ... with displacement factor one, by the Ward identity": from
`Im G = G D G^* = G^* D G` with `D ≥ δ`, `‖G‖ ≤ δ⁻¹` and `‖PₓG‖², ‖GPₓ‖² ≤ δ⁻¹‖Gₓₓ‖`
(`QD.Lib.SqNormMul.sq_norm_mul_le`, `QD.Lib.SiteRows.norm_siteProj_compress_le`). `displacedHyp_zero`: the hypothesis
`M3.DisplacedHyp` of `QD.M4DriftClaim.Stmt` at `q_max = 0`, `f = 1`, `γ = 1`.

**Names.** `norm_le_of_ward`, `sq_norm_siteProj_mul_le`, `sq_norm_mul_siteProj_le`, `displacedHyp_zero`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.M8Square

open QD.Lib.BranchRegularity

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma imPart_bound_of_ward {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x)
    {G A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hw : matImPart G = A * orbDiag (fun x => (D x : ℂ)) * Aᴴ) :
    (((δ⁻¹ : ℝ) : ℂ) • matImPart G - A * Aᴴ).PosSemidef := by
  have h := (posSemidef_imPart_sub hD hw).smul (a := ((δ⁻¹ : ℝ) : ℂ)) (Complex.zero_le_real.2 (inv_nonneg.2 hδ.le))
  have e : ((δ⁻¹ : ℝ) : ℂ) • (matImPart G - (δ : ℂ) • (A * Aᴴ)) = ((δ⁻¹ : ℝ) : ℂ) • matImPart G - A * Aᴴ := by
    rw [smul_sub, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hδ.ne', Complex.ofReal_one, one_smul]
  rwa [e] at h

lemma block_matImPart (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    block (matImPart G) x x = matImPart (block G x x) := by
  ext a b
  simp [block, matImPart, Matrix.conjTranspose_apply]

/-- `‖Pₓ A‖² ≤ δ⁻¹‖Gₓₓ‖` when `Im G = A D A^*`, `D ≥ δ`. -/
lemma sq_norm_siteProj_mul_le_of {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x)
    {G A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hw : matImPart G = A * orbDiag (fun x => (D x : ℂ)) * Aᴴ) (x : Λ) :
    ‖siteProj M x * A‖ ^ 2 ≤ δ⁻¹ * ‖block G x x‖ := by
  refine (QD.Lib.SqNormMul.sq_norm_mul_le (siteProj M x) (inv_nonneg.2 hδ.le) (imPart_bound_of_ward hδ hD hw)).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hδ.le)
  rw [QD.Lib.M8Shared.conjTranspose_siteProj]
  refine (QD.Lib.SiteRows.norm_siteProj_compress_le x _).trans ?_
  rw [block_matImPart]
  exact QD.Lib.MatImPart.norm_matImPart_le _

/-- `‖G‖ ≤ δ⁻¹` from the Ward identity. -/
lemma norm_le_of_ward {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}
    (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) : ‖G‖ ≤ δ⁻¹ := by
  have h := QD.Lib.SqNormMul.sq_norm_mul_le 1 (inv_nonneg.2 hδ.le) (imPart_bound_of_ward hδ hD hw₂)
  rw [Matrix.one_mul, Matrix.one_mul, Matrix.conjTranspose_one, Matrix.mul_one] at h
  have h2 := QD.Lib.MatImPart.norm_matImPart_le G
  have h0 := norm_nonneg G
  have hi := inv_nonneg.2 hδ.le
  nlinarith

/-- `‖PₓG‖² ≤ δ⁻¹‖Gₓₓ‖`. -/
lemma sq_norm_siteProj_mul_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hw₂ : matImPart G = G * orbDiag (fun x => (D x : ℂ)) * Gᴴ) (x : Λ) :
    ‖siteProj M x * G‖ ^ 2 ≤ δ⁻¹ * ‖block G x x‖ :=
  sq_norm_siteProj_mul_le_of hδ hD hw₂ x

/-- `‖GPₓ‖² ≤ δ⁻¹‖Gₓₓ‖`. -/
lemma sq_norm_mul_siteProj_le {D : Λ → ℝ} {δ : ℝ} (hδ : 0 < δ) (hD : ∀ x, δ ≤ D x)
    {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hw₁ : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * G) (x : Λ) :
    ‖G * siteProj M x‖ ^ 2 ≤ δ⁻¹ * ‖block G x x‖ := by
  have hw : matImPart G = Gᴴ * orbDiag (fun x => (D x : ℂ)) * Gᴴᴴ := by rw [Matrix.conjTranspose_conjTranspose]; exact hw₁
  have h := sq_norm_siteProj_mul_le_of hδ hD hw x
  rwa [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    QD.Lib.M8Shared.conjTranspose_siteProj] at h

lemma eq_zero_of_multiIndexAbs_le {k : Fin 3 → ℕ} (hk : multiIndexAbs k ≤ 0) : k = 0 := by
  funext i
  have h1 : k i ≤ multiIndexAbs k := Finset.single_le_sum (fun j _ => Nat.zero_le (k j)) (Finset.mem_univ i)
  simp only [Pi.zero_apply]
  omega

lemma splitSumBound_zero {Cq : ℝ} (hCq : 1 ≤ Cq) : M3.SplitSumBound (fun _ => 1) Cq 0 := by
  intro k hk
  have hk0 : k = 0 := eq_zero_of_multiIndexAbs_le hk
  subst hk0
  have e : Finset.Iic (0 : Fin 3 → ℕ) = {0} := Finset.Iic_bot
  rw [e, Finset.sum_singleton, show (0 : Fin 3 → ℕ) - 0 = 0 from funext fun _ => rfl, e, Finset.sum_singleton]
  simpa [splitCoeff, multiIndexFact] using hCq

/-- **`M3.DisplacedHyp` at order zero** (`q_max = 0`, `f = 1`, `γ = 1`) from bounds on `G`, `PₓG`, `GPₓ`. -/
lemma displacedHyp_zero {Cq R υ h : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hCq : 1 ≤ Cq) (hυ : υ ≤ 1)
    (hG : ‖G‖ ≤ Cq * R ^ 4 * h ^ 2)
    (hPG : ∀ x : Λ, ‖siteProj M x * G‖ + ‖G * siteProj M x‖ ≤ Cq * R ^ 4 * h) :
    M3.DisplacedHyp Cq R 1 υ h (fun _ => 1) 0 G := by
  refine ⟨⟨fun _ => one_pos, rfl⟩, fun h => absurd h (by norm_num), splitSumBound_zero hCq, le_rfl,
    by rwa [mul_one], fun G' hG' k hk => ?_⟩
  have hk0 : k = 0 := eq_zero_of_multiIndexAbs_le hk
  subst hk0
  rw [QD.Lib.OrbDisplaceZero.orbDisplaceNorm_zero rfl, mul_one, matOpNorm_eq_norm]
  rcases hG' with rfl | hG'
  · refine ⟨hG, fun x => ?_⟩
    rw [matOpNorm_eq_norm, matOpNorm_eq_norm, add_comm]
    exact (hPG x).trans_eq' (add_comm _ _)
  · rw [Set.mem_singleton_iff] at hG'
    subst hG'
    refine ⟨by rwa [Matrix.l2_opNorm_conjTranspose], fun x => ?_⟩
    rw [matOpNorm_eq_norm, matOpNorm_eq_norm]
    have e1 : ‖siteProj M x * Gᴴ‖ = ‖G * siteProj M x‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        QD.Lib.M8Shared.conjTranspose_siteProj]
    have e2 : ‖Gᴴ * siteProj M x‖ = ‖siteProj M x * G‖ := by
      rw [← Matrix.l2_opNorm_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        QD.Lib.M8Shared.conjTranspose_siteProj]
    rw [e1, e2, add_comm]
    exact hPG x

end QD.M8Square
