module

public import QD.Lib.Approx
public import QD.Lib.BlockDecay
public import QD.Lib.SchurComplement
public import QD.Lib.ResidualBox.Decomp
public import Mathlib.Analysis.Matrix.Hermitian

/-!
# Proposition 17.1, Step 5: the time-one matrix `X_1` is Lipschitz in the parameters

proof of Proposition 17.1: "Since `∂_zG_1 = G_1²`, … `max_i ‖∂_{z_i}X_1‖ ≤ η^{-3}`" (17.18). We use the
integrated form: for a Hermitian `H` and parameters with `|Im z| ≥ η > 0`, `G(z) = (H - z)⁻¹` has `‖G(z)‖ ≤ η⁻¹`
(`matOpNorm_resolvent_le`), `G(z) - G(z') = (z - z') G(z) G(z')`, and `‖𝒳(Z, Z')‖ ≤ ‖Z‖‖Z'‖`, so
`‖X(z₁, z₂) - X(z₁', z₂')‖ ≤ η^{-3}(|z₁ - z₁'| + |z₂ - z₂'|)` (`matOpNorm_twoRes_resolvent_sub_le`).
-/

@[expose] public section

open scoped Matrix ComplexConjugate Matrix.Norms.L2Operator

namespace QD.PResponse

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

/-- The resolvent `(H - z)⁻¹`. -/
noncomputable abbrev res (H : Matrix ι ι ℂ) (z : ℂ) : Matrix ι ι ℂ :=
  (H - z • (1 : Matrix ι ι ℂ))⁻¹

lemma isUnit_sub_smul_of_im_ne (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) :
    IsUnit (H - z • (1 : Matrix ι ι ℂ)) := by
  rcases lt_or_gt_of_ne hz with h | h
  · have h' : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
    have hu := QD.Lib.SchurComplement.isUnit_sub_smul hH h'
    have e : (H - conj z • (1 : Matrix ι ι ℂ))ᴴ = H - z • (1 : Matrix ι ι ℂ) := by
      rw [Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      simp
    rw [← e]
    exact (Matrix.isUnit_conjTranspose _).2 hu
  · exact QD.Lib.SchurComplement.isUnit_sub_smul hH h

/-- `‖(H - z)⁻¹‖ ≤ (Im z)⁻¹` in the upper half-plane. -/
lemma norm_res_le_of_pos (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) : ‖res H z‖ ≤ (z.im)⁻¹ := by
  refine QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ (QD.Lib.SchurComplement.isUnit_sub_smul hH hz) hz fun v => ?_
  have hre := hH.im_star_dotProduct_mulVec_self v
  have hv : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.conj_mul']
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hv,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
  have hre' : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hre
  rw [hre']
  ring_nf
  exact le_rfl

/-- `‖(H - z)⁻¹‖ ≤ |Im z|⁻¹` off the real axis. -/
lemma norm_res_le (hH : H.IsHermitian) {z : ℂ} (hz : z.im ≠ 0) : ‖res H z‖ ≤ |z.im|⁻¹ := by
  rcases lt_or_gt_of_ne hz with h | h
  · have h' : 0 < (conj z).im := by rw [Complex.conj_im]; linarith
    have e : res H z = (res H (conj z))ᴴ := by
      rw [res, res, Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_one]
      simp
    rw [e, Matrix.l2_opNorm_conjTranspose, abs_of_neg h]
    have := norm_res_le_of_pos hH h'
    rwa [Complex.conj_im] at this
  · rw [abs_of_pos h]
    exact norm_res_le_of_pos hH h

/-- The resolvent identity `G(z) - G(z') = (z - z') G(z) G(z')`. -/
lemma res_sub_res (hH : H.IsHermitian) {z z' : ℂ} (hz : z.im ≠ 0) (hz' : z'.im ≠ 0) :
    res H z - res H z' = (z - z') • (res H z * res H z') := by
  have hu := isUnit_sub_smul_of_im_ne hH hz
  have hu' := isUnit_sub_smul_of_im_ne hH hz'
  have hd := (Matrix.isUnit_iff_isUnit_det _).1 hu
  have hd' := (Matrix.isUnit_iff_isUnit_det _).1 hu'
  have e : (H - z' • (1 : Matrix ι ι ℂ)) - (H - z • (1 : Matrix ι ι ℂ)) = (z - z') • (1 : Matrix ι ι ℂ) := by
    rw [sub_sub_sub_cancel_left, ← sub_smul]
  calc res H z - res H z'
      = res H z * ((H - z' • (1 : Matrix ι ι ℂ)) - (H - z • (1 : Matrix ι ι ℂ))) * res H z' := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hd', Matrix.mul_one,
          Matrix.nonsing_inv_mul _ hd, Matrix.one_mul]
    _ = (z - z') • (res H z * res H z') := by
        rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- `‖G(z) - G(z')‖ ≤ |z - z'| η⁻²` when both `|Im| ≥ η`. -/
lemma norm_res_sub_le (hH : H.IsHermitian) {η : ℝ} (hη : 0 < η) {z z' : ℂ} (hz : η ≤ |z.im|) (hz' : η ≤ |z'.im|) :
    ‖res H z - res H z'‖ ≤ ‖z - z'‖ * (η⁻¹ * η⁻¹) := by
  have h0 : z.im ≠ 0 := fun h => by rw [h, abs_zero] at hz; linarith
  have h0' : z'.im ≠ 0 := fun h => by rw [h, abs_zero] at hz'; linarith
  rw [res_sub_res hH h0 h0', norm_smul]
  refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (norm_nonneg _)
  have h1 := (norm_res_le hH h0).trans (inv_anti₀ hη hz)
  have h2 := (norm_res_le hH h0').trans (inv_anti₀ hη hz')
  exact mul_le_mul h1 h2 (norm_nonneg _) (inv_nonneg.2 hη.le)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **(17.18), integrated**: `‖X(z₁, z₂) - X(z₁', z₂')‖ ≤ η^{-3}(|z₁ - z₁'| + |z₂ - z₂'|)` when all four
parameters have `|Im| ≥ η`. -/
theorem norm_twoRes_res_sub_le (hM : 1 ≤ M) {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {η : ℝ}
    (hη : 0 < η) {z₁ z₂ z₁' z₂' : ℂ} (h₁ : η ≤ |z₁.im|) (h₂ : η ≤ |z₂.im|) (h₁' : η ≤ |z₁'.im|) (h₂' : η ≤ |z₂'.im|) :
    ‖twoRes (res H z₁) (res H z₂) - twoRes (res H z₁') (res H z₂')‖ ≤
      (‖z₁ - z₁'‖ + ‖z₂ - z₂'‖) * (η⁻¹ * η⁻¹ * η⁻¹) := by
  have hn : ∀ {z : ℂ}, η ≤ |z.im| → ‖res H z‖ ≤ η⁻¹ := fun {z} hz =>
    (norm_res_le hH fun h => by rw [h, abs_zero] at hz; linarith).trans (inv_anti₀ hη hz)
  have e : twoRes (res H z₁) (res H z₂) - twoRes (res H z₁') (res H z₂') =
      twoRes (res H z₁ - res H z₁') (res H z₂) + twoRes (res H z₁') (res H z₂ - res H z₂') := by
    rw [QD.Lib.ResidualBox.twoRes_sub_left, QD.Lib.ResidualBox.twoRes_sub_right]
    abel
  rw [e]
  have hi : 0 ≤ η⁻¹ := inv_nonneg.2 hη.le
  refine (norm_add_le _ _).trans ?_
  have t1 := (QD.Lib.Approx.norm_twoRes_le_mul hM (res H z₁ - res H z₁') (res H z₂)).trans
    (mul_le_mul (norm_res_sub_le hH hη h₁ h₁') (hn h₂) (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) (mul_nonneg hi hi)))
  have t2 := (QD.Lib.Approx.norm_twoRes_le_mul hM (res H z₁') (res H z₂ - res H z₂')).trans
    (mul_le_mul (hn h₁') (norm_res_sub_le hH hη h₂ h₂') (norm_nonneg _) hi)
  calc _ ≤ ‖z₁ - z₁'‖ * (η⁻¹ * η⁻¹) * η⁻¹ + η⁻¹ * (‖z₂ - z₂'‖ * (η⁻¹ * η⁻¹)) := add_le_add t1 t2
    _ = _ := by ring

end QD.PResponse
