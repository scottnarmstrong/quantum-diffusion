module

public import QD.Lib.BlockNorm
public import QD.Lib.BlockSchur
public import QD.Lib.M8Shared
public import QD.Lib.MatImPart
public import QD.Lib.OrbitalNorms
public import QD.Lib.ShiftedArg
public import QD.Lib.Walk
public import QD.Lib.WardIdentity

/-!
# Proposition 12.1: the bounds from the Ward identity

With `Im G = G^* diag(d) G = G diag(d) G^*` and a weight `d ≥ δ > 0`: `‖G‖ ≤ δ⁻¹`, `‖P_x G‖², ‖G P_x‖² ≤ ‖G_xx‖ / δ`.
The bound on `(Im G_xx)⁻¹` gives `Im g_x ≥ K⁻¹`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.Paramchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- A positive definite matrix whose inverse has norm at most `K` has diagonal entries at least `K⁻¹`. -/
lemma inv_le_re_diag {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (hB : B.PosDef) {K : ℝ} (hK : 0 < K)
    (hinv : ‖B⁻¹‖ ≤ K) (a : n) : K⁻¹ ≤ (B a a).re := by
  set t : ℝ := K⁻¹ with ht
  have hdet : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB.isUnit
  have h1 : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hdet
  have h2 : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hdet
  have hH : (B⁻¹)ᴴ = B⁻¹ := hB.isHermitian.inv
  have hN := hB.posSemidef.conjTranspose_mul_mul_same (1 - (t : ℂ) • B⁻¹)
  have e : (1 - (t : ℂ) • B⁻¹)ᴴ * B * (1 - (t : ℂ) • B⁻¹) =
      B - (2 * (t : ℂ)) • 1 + ((t : ℂ) * (t : ℂ)) • B⁻¹ := by
    have hstar : (1 - (t : ℂ) • B⁻¹)ᴴ = 1 - (t : ℂ) • B⁻¹ := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hH, Complex.star_def,
        Complex.conj_ofReal]
    rw [hstar]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, h1, h2]
    module
  rw [e] at hN
  have h0 := (Complex.le_def.1 (hN.diag_nonneg (i := a))).1
  have h3 : (B⁻¹ a a).re ≤ K :=
    (Complex.re_le_norm _).trans ((QD.Lib.Walk.norm_entry_le_norm B⁻¹ a a).trans hinv)
  have h4 : (2 * (t : ℂ)) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, h4,
    ← Complex.ofReal_mul, Complex.zero_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.re_ofReal_mul] at h0
  have h5 : t * t * (B⁻¹ a a).re ≤ t * t * K := mul_le_mul_of_nonneg_left h3 (mul_self_nonneg t)
  have h6 : t * t * K = t := by rw [ht, mul_assoc, inv_mul_cancel₀ hK.ne', mul_one]
  linarith

/-- A lower bound on `Im g_x` from the bound on `(Im G_xx)⁻¹`. -/
lemma inv_le_im_siteTrace (hM : 0 < M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hG : IsUnit G) (d : Λ → ℝ)
    (hd : ∀ x, 0 < d x) (hW : matImPart G = Gᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * G) {K : ℝ} (hK : 0 < K) (x : Λ)
    (hinv : ‖(matImPart (block G x x))⁻¹‖ ≤ K) : K⁻¹ ≤ (siteTrace G x).im := by
  have hD : (orbDiag (fun x => ((d x : ℝ) : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).PosDef :=
    Matrix.PosDef.diagonal fun p => Complex.zero_lt_real.2 (hd p.1)
  have hP := hD.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hG)
  rw [← hW] at hP
  have hB : (matImPart (block G x x)).PosDef := by
    have e : matImPart (block G x x) = (matImPart G).submatrix (fun a => (x, a)) (fun a => (x, a)) := by
      ext a b
      simp [matImPart, block]
    rw [e]
    exact hP.submatrix fun a b h => (Prod.ext_iff.1 h).2
  have hdiag : ∀ a, K⁻¹ ≤ (G (x, a) (x, a)).im := by
    intro a
    have := inv_le_re_diag _ hB hK hinv a
    rwa [QD.Lib.matImPart_diag, Complex.ofReal_re] at this
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ a, (G (x, a) (x, a)).im := by
    rw [siteTrace, show (M : ℂ)⁻¹ = (((M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.im_ofReal_mul, Complex.im_sum]
  rw [e, le_inv_mul_iff₀ hM']
  calc (M : ℝ) * K⁻¹ = ∑ _a : Fin M, K⁻¹ := by simp
    _ ≤ _ := Finset.sum_le_sum fun a _ => hdiag a

/-- A matrix sandwiched between the projections at one site has at most the norm of the block. -/
lemma norm_siteProj_sandwich_le (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) :
    ‖siteProj M x * Y * siteProj M x‖ ≤ ‖block Y x x‖ := by
  refine QD.Lib.BlockSchur.norm_le_of_block_le _ (fun a b => if a = x ∧ b = x then ‖block Y x x‖ else 0) _ (norm_nonneg _)
    (fun a b => by split_ifs <;> simp) (fun a b => by simp only [and_comm]) (fun a => ?_) fun a b => ?_
  · by_cases ha : a = x
    · simp [ha]
    · simp [ha]
  · have e : block (siteProj M x * Y * siteProj M x) a b = if a = x ∧ b = x then block Y x x else 0 := by
      ext i j
      by_cases ha : a = x <;> by_cases hb : b = x <;> simp [block, siteProj, ha, hb]
    rw [e]
    split_ifs <;> simp

/-- `‖G‖ ≤ δ⁻¹` when `Im G = G^* diag(d) G` and `d ≥ δ`. -/
lemma norm_le_of_ward (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : Λ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hd : ∀ x, δ ≤ d x)
    (hW : matImPart G = Gᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * G) : ‖G‖ ≤ δ⁻¹ := by
  have h0 : (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ (δ : ℂ) • (Gᴴ * G) :=
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.posSemidef_conjTranspose_mul_self G).smul (Complex.zero_le_real.2 hδ.le))
  have hD : (orbDiag (fun x => ((d x : ℝ) : ℂ)) - (δ : ℂ) • 1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).PosSemidef := by
    rw [orbDiag, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun p => ?_
    rw [Pi.zero_apply, sub_nonneg]
    exact Complex.real_le_real.2 (hd p.1)
  have h1 : (δ : ℂ) • (Gᴴ * G) ≤ matImPart G := by
    rw [Matrix.le_iff]
    have := hD.conjTranspose_mul_mul_same G
    rwa [Matrix.mul_sub, Matrix.sub_mul, ← hW, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at this
  have h2 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0).trans (QD.Lib.MatImPart.norm_matImPart_le G)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_star_mul_self] at h2
  rcases (norm_nonneg G).eq_or_lt with h | h
  · rw [← h]
    exact (inv_pos.2 hδ).le
  · have h3 : δ * ‖G‖ ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul, mul_assoc]; exact h2) h
    rw [← one_div, le_div_iff₀ hδ, mul_comm]
    exact h3

/-- `δ ‖Y P_x‖² ≤ ‖G_xx‖` when `Im G = Y^* diag(d) Y` and `d ≥ δ`. -/
lemma sq_norm_mul_siteProj_le (G Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : Λ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, δ ≤ d x) (hW : matImPart G = Yᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * Y) (x : Λ) :
    δ * ‖Y * siteProj M x‖ ^ 2 ≤ ‖block G x x‖ := by
  set P : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := siteProj M x with hP
  have hPH : Pᴴ = P := QD.Lib.M8Shared.conjTranspose_siteProj x
  have h0 : (0 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ (δ : ℂ) • ((Y * P)ᴴ * (Y * P)) :=
    Matrix.nonneg_iff_posSemidef.2 ((Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.2 hδ.le))
  have hD : (orbDiag (fun x => ((d x : ℝ) : ℂ)) - (δ : ℂ) • 1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ).PosSemidef := by
    rw [orbDiag, Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
    refine Matrix.PosSemidef.diagonal fun p => ?_
    rw [Pi.zero_apply, sub_nonneg]
    exact Complex.real_le_real.2 (hd p.1)
  have h1 : (δ : ℂ) • ((Y * P)ᴴ * (Y * P)) ≤ matImPart (P * G * P) := by
    rw [Matrix.le_iff]
    have := hD.conjTranspose_mul_mul_same (Y * P)
    have e : matImPart (P * G * P) = (Y * P)ᴴ * orbDiag (fun x => ((d x : ℝ) : ℂ)) * (Y * P) := by
      have e1 : matImPart (P * G * P) = P * matImPart G * P := by
        simp only [matImPart, Matrix.conjTranspose_mul, hPH, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_assoc]
      rw [e1, hW, Matrix.conjTranspose_mul, hPH]
      simp only [Matrix.mul_assoc]
    rw [e]
    rwa [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at this
  have h2 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0).trans
    ((QD.Lib.MatImPart.norm_matImPart_le _).trans (norm_siteProj_sandwich_le G x))
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ.le, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_star_mul_self, ← sq] at h2

end QD.Paramchange
