module

public import QD.Defs.M8.Setup
public import QD.Defs.M4.Tests
public import QD.Defs.M4.Setting
public import QD.Defs.M2.ItoIntegral
public import QD.Lib.Walk

/-!
# Helper lemmas shared by Lemma 13.9 and proofs
* `twoRes_smul_one` (M6Repeated/Count), `norm_specGap_conj` (M6Relative/CentredSums), `matOpNorm_add_le'`
  (Propagation/Blocks), `sum_testU_single` (M8O11Claim/Column), `supDist_le_iff` (M1Oscillation), `le_sideLength`
  (M8DampingClaim/MainStretchBridgeNum), `hermitianBM_sub` (Persist/Increment), `walk_symm` (M6Rows/World).
-/

@[expose] public section

open scoped Matrix ComplexConjugate NNReal Matrix.Norms.L2Operator

namespace QD.Lib.M8TailShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma twoRes_smul_one (hM : 0 < M) (μ : ℂ) :
    twoRes (μ • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) (μ • 1) = μ ^ 2 • (1 : Matrix Λ Λ ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  ext x y
  simp only [twoRes, Matrix.smul_apply, Matrix.one_apply, Prod.mk.injEq, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy
    simp only [true_and, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    have e : ∀ a : Fin M, ∑ b : Fin M, (if b = a then (if a = b then μ * μ else 0) else 0) = μ * μ := fun a => by
      rw [Finset.sum_eq_single a (fun b _ hb => by rw [ite_eq_right_iff.2 fun h => absurd h hb]) (by simp)]
      simp
    simp only [e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ite_true]
    field_simp
  · simp [hxy, Ne.symm hxy]

lemma norm_specGap_conj {z : ℂ} (hη0 : 0 ≤ z.im) : ‖specGap z (conj z)‖ = z.im := by
  have e : specGap z (conj z) = (z.im : ℂ) := by
    unfold specGap
    rw [Complex.sub_conj, div_eq_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
    push_cast
    ring
  rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hη0]

lemma matOpNorm_add_le' {n : Type*} [Fintype n] [DecidableEq n] (X Y : Matrix n n ℂ) :
    matOpNorm (X + Y) ≤ matOpNorm X + matOpNorm Y := by
  unfold matOpNorm
  rw [map_add]
  exact norm_add_le _ _

lemma sum_testU_single (hM : 0 < M) (G₀ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (y : Λ) :
    ∑ b : Fin M, M4.testU G₀ y (Pi.single b 1) = M * (siteTrace G₀ y).im := by
  have hMr : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  have h : ∀ b : Fin M, M4.testU G₀ y (Pi.single b 1) = (G₀ (y, b) (y, b)).im := by
    intro b
    unfold M4.testU matImPart
    rw [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_one_dotProduct]
    simp only [Matrix.col_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, block, smul_eq_mul]
    have e : G₀ (y, b) (y, b) - star (G₀ (y, b) (y, b)) = 2 * Complex.I * ((G₀ (y, b) (y, b)).im : ℂ) := by
      rw [Complex.star_def, Complex.sub_conj]
      push_cast
      ring
    rw [e, ← mul_assoc, inv_mul_cancel₀ (by simp), one_mul, Complex.ofReal_re]
  unfold siteTrace
  simp only [h]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum, ← mul_assoc,
    mul_inv_cancel₀ hMr, one_mul]

lemma supDist_le_iff (x y : Fin 3 → ℤ) (R : ℕ) : supDist x y ≤ R ↔ ∀ i, (x i - y i).natAbs ≤ R := by
  unfold supDist
  rw [Finset.sup_le_iff]
  simp

/-- `ℓ ≤ n = ⌈ℓ^{100}⌉`. -/
lemma le_sideLength {ℓ : ℝ} (hℓ : 1 ≤ ℓ) : ℓ ≤ (M8.sideLength ℓ : ℝ) :=
  (Real.self_le_rpow_of_one_le hℓ (by norm_num)).trans (Nat.le_ceil _)

lemma hermitianBM_sub {Ω : Type*} (S : Matrix Λ Λ ℝ) (W : LatticeDirection M → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (ω : Ω) :
    hermitianBM S W t ω - hermitianBM S W s ω =
      ∑ ι : CubeDirection Λ M, ((W ι.toLattice t ω - W ι.toLattice s ω : ℝ) : ℂ) • direction S ι := by
  unfold hermitianBM
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ι _ => ?_
  rw [Complex.ofReal_sub, sub_smul]

lemma walk_symm (cd : Cond) : (cplx (walkMatrix cd Λ))ᵀ = cplx (walkMatrix cd Λ) := by
  ext x y
  simp [cplx, QD.Lib.Walk.walkMatrix_symm x y]

end QD.Lib.M8TailShared
