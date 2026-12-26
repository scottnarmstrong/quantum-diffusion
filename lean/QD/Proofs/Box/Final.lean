module

public import QD.Proofs.Box.Matrix
public import QD.Statements.M5.M5Clipping
public import QD.Defs.M8.Setup
public import QD.Defs.M8.Law
public import QD.Defs.M1.Shifted
public import QD.Lib.CornerShared
public import QD.Lib.M8Shared
public import QD.Lib.MatImPart
public import QD.Lib.OrbProfileTools
public import QD.Lib.Resolvent
public import QD.Lib.WardIdentity

/-!
# Proposition 13.2: the deterministic final step

At the time `s = s_fin` the input `H'` of the comparison differs from the input `H` of the conditioned path by a matrix of
small rank. The shifted resolvent of `H'` at `z₀` is compared with the resolvent `G₁(E + iℓ^{-2})` of `H/√s`, and the positive
clipping lemma gives the matrix `Y` of (13.3).
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QD.Box

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- The Ward identity for a Hermitian matrix minus a diagonal site matrix. -/
lemma ward_orbDiag {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (d : Λ → ℂ)
    (hA : IsUnit (H - orbDiag d)) :
    matImPart (H - orbDiag d)⁻¹ =
      (H - orbDiag d)⁻¹ᴴ * orbDiag (fun x => (((d x).im : ℝ) : ℂ)) * (H - orbDiag d)⁻¹ := by
  refine (QD.Lib.ward_matrix _ (fun x => (d x).im) hA ?_).1
  have hD : (orbDiag d : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) - (orbDiag d)ᴴ =
      (2 * Complex.I) • orbDiag (fun x => (((d x).im : ℝ) : ℂ)) := by
    unfold orbDiag
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_sub, ← Matrix.diagonal_smul]
    congr 1
    funext p
    rw [Pi.star_apply, Complex.star_def, Complex.sub_conj, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [Matrix.conjTranspose_sub, hH.eq, sub_sub_sub_cancel_left, neg_smul, ← hD, neg_sub]

/-- A real diagonal site matrix lies below a constant. -/
lemma orbDiag_le {w : Λ → ℝ} {c : ℝ} (h : ∀ x, w x ≤ c) :
    (orbDiag (fun x => ((w x : ℝ) : ℂ)) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ (c : ℂ) • 1 := by
  rw [Matrix.le_iff, ← QD.Lib.OrbProfileTools.orbDiag_const]
  unfold orbDiag
  rw [Matrix.diagonal_sub]
  refine Matrix.posSemidef_diagonal_iff.2 fun p => ?_
  rw [← Complex.ofReal_sub]
  exact Complex.zero_le_real.2 (sub_nonneg.2 (h p.1))

/-- The same from below. -/
lemma le_orbDiag {w : Λ → ℝ} {c : ℝ} (h : ∀ x, c ≤ w x) :
    (c : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ orbDiag (fun x => ((w x : ℝ) : ℂ)) := by
  rw [Matrix.le_iff, ← QD.Lib.OrbProfileTools.orbDiag_const]
  unfold orbDiag
  rw [Matrix.diagonal_sub]
  refine Matrix.posSemidef_diagonal_iff.2 fun p => ?_
  rw [← Complex.ofReal_sub]
  exact Complex.zero_le_real.2 (sub_nonneg.2 (h p.1))

lemma isUnit_sub_smul {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    IsUnit (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
  have h := QD.Lib.Resolvent.isUnit_arg (S := (0 : Matrix Λ Λ ℝ)) hH 1 z 0 (fun x => by simpa using hz)
  simpa [shiftedArg] using h

/-- `Im (H - z)⁻¹ = Im z · G^* G`. -/
lemma im_resolvent {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    matImPart (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ =
      (z.im : ℂ) • ((H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹ᴴ * (H - z • 1)⁻¹) := by
  have h := ward_orbDiag hH (fun _ => z) (by rw [QD.Lib.OrbProfileTools.orbDiag_const]; exact isUnit_sub_smul hH hz)
  rw [QD.Lib.OrbProfileTools.orbDiag_const, QD.Lib.OrbProfileTools.orbDiag_const] at h
  rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

lemma posSemidef_im_resolvent {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {z : ℂ} (hz : 0 < z.im) :
    (matImPart (H - z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ))⁻¹).PosSemidef := by
  rw [im_resolvent hH hz]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.2 hz.le)

/-- `‖S g‖_∞ ≤ ‖g‖_∞` for a stochastic matrix. -/
lemma norm_stochastic_le {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1) {g : Λ → ℂ} {K : ℝ}
    (hg : ∀ x, ‖g x‖ ≤ K) (x : Λ) : ‖(cplx S *ᵥ g) x‖ ≤ K := by
  have h1 : ‖(cplx S *ᵥ g) x‖ ≤ ∑ y, S x y * K := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    change ‖((S x y : ℝ) : ℂ) * g y‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hS x y)]
    exact mul_le_mul_of_nonneg_left (hg y) (hS x y)
  rwa [← Finset.sum_mul, hrow, one_mul] at h1

/-- The bound `‖G‖ ≤ 1/η` when the weight of the Ward identity is at least `η`. -/
lemma norm_le_inv_of_ward {G W : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {η : ℝ} (hη : 0 < η)
    (hW : (η : ℂ) • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) ≤ W) (h : matImPart G = Gᴴ * W * G) : ‖G‖ ≤ η⁻¹ := by
  have h1 : (η : ℂ) • (Gᴴ * G) ≤ matImPart G := by
    have := star_left_conjugate_le_conjugate hW G
    rwa [Matrix.star_eq_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← h] at this
  have h0 : 0 ≤ (η : ℂ) • (Gᴴ * G) :=
    ((Matrix.posSemidef_conjTranspose_mul_self G).smul (Complex.zero_le_real.2 hη.le)).nonneg
  have h2 := (CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0).trans (QD.Lib.MatImPart.norm_matImPart_le G)
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hη.le, Matrix.l2_opNorm_conjTranspose_mul_self] at h2
  rw [inv_eq_one_div, le_div_iff₀ hη]
  rcases (norm_nonneg G).eq_or_lt with h3 | h3
  · rw [← h3, zero_mul]
    exact zero_le_one
  · exact le_of_mul_le_mul_right (by linarith [h2]) h3

/-- **The comparison of the two resolvents** (proof of Proposition 13.2): `Im G ⪯ c Im G₁ + Υ` with
`rank Υ ≤ 2 rank (H - H')`. -/
lemma im_le_of_shift {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) (hrow : ∀ x, ∑ y, S x y = 1)
    {H H' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) (hH' : H'.IsHermitian) {s E K c : ℝ}
    (hs : 1 / 2 ≤ s) (hs1 : s < 1) {z : ℂ} (hz : z = ((√s * E : ℝ) : ℂ) + Complex.I * ((1 - s : ℝ) : ℂ))
    {g : Λ → ℂ} (hg : IsUpperSolution H' S s z g) (hK : 0 ≤ K) (hgK : ∀ x, ‖g x‖ ≤ K) (hc : 2 * (K + 3) ^ 3 ≤ c) :
    ∃ Υ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ, Υ.IsHermitian ∧ Υ.rank ≤ 2 * (H - H').rank ∧
      (matImPart (matResolvent (((√s)⁻¹ : ℝ) • H) ((E : ℂ) + Complex.I * ((1 - s : ℝ) : ℂ)))).PosSemidef ∧
      ((c : ℂ) • matImPart (matResolvent (((√s)⁻¹ : ℝ) • H) ((E : ℂ) + Complex.I * ((1 - s : ℝ) : ℂ))) + Υ -
        matImPart (shiftedResolvent H' S s z g)).PosSemidef := by
  have hs0 : 0 < s := by linarith
  have hr0 : 0 < √s := Real.sqrt_pos.2 hs0
  have hr1 : √s ≤ 1 := Real.sqrt_le_one.2 hs1.le
  set η : ℝ := 1 - s with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  set zt : ℂ := ((√s * E : ℝ) : ℂ) + Complex.I * ((√s * η : ℝ) : ℂ) with hzt
  have hzim : z.im = η := by rw [hz]; simp
  have hztim : zt.im = √s * η := by rw [hzt]; simp
  have hzt0 : 0 < zt.im := by rw [hztim]; positivity
  set K' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := H' - zt • 1 with hK'
  set Kf : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := H - zt • 1 with hKf
  have hK'u : IsUnit K' := isUnit_sub_smul hH' hzt0
  have hKu : IsUnit Kf := isUnit_sub_smul hH hzt0
  have hK'd : IsUnit K'.det := (Matrix.isUnit_iff_isUnit_det _).1 hK'u
  have hKd : IsUnit Kf.det := (Matrix.isUnit_iff_isUnit_det _).1 hKu
  -- the shifted resolvent
  set d : Λ → ℂ := fun x => z + (η : ℂ) * (cplx S *ᵥ g) x with hd
  have hA : shiftedArg H' S s z g = H' - orbDiag d := by
    have e : (orbDiag d : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
        z • 1 + (η : ℂ) • orbDiag (cplx S *ᵥ g) := by
      ext p q
      rcases eq_or_ne p q with rfl | h
      · simp [hd, orbDiag]
      · simp [orbDiag, h]
    rw [e, shiftedArg, sub_sub, ← hη]
  set G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := shiftedResolvent H' S s z g with hG
  have hGA : G = (H' - orbDiag d)⁻¹ := by rw [hG, shiftedResolvent, hA]
  have hAu : IsUnit (H' - orbDiag d) := hA ▸ hg.2.1.1
  have hdim : ∀ x, (d x).im = η + η * ((cplx S *ᵥ g) x).im := by
    intro x
    simp only [hd, Complex.add_im, hzim, Complex.im_ofReal_mul]
  have hSim : ∀ x, 0 ≤ ((cplx S *ᵥ g) x).im := by
    intro x
    have : ((cplx S *ᵥ g) x).im = ∑ y, S x y * (g y).im := by
      simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]
    rw [this]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hS x y) (hg.2.2 y)
  have hSn : ∀ x, ‖(cplx S *ᵥ g) x‖ ≤ K := norm_stochastic_le hS hrow hgK
  have hlow : ∀ x, η ≤ (d x).im := by
    intro x
    rw [hdim x]
    exact le_add_of_nonneg_right (mul_nonneg hη0.le (hSim x))
  have hupp : ∀ x, (d x).im ≤ η * (1 + K) := by
    intro x
    rw [hdim x, mul_add, mul_one]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((Complex.im_le_norm _).trans (hSn x)) hη0.le)
  have hward : matImPart G = Gᴴ * orbDiag (fun x => (((d x).im : ℝ) : ℂ)) * G := by
    rw [hGA]
    exact ward_orbDiag hH' d hAu
  have hGn : ‖G‖ ≤ η⁻¹ := norm_le_inv_of_ward hη0 (le_orbDiag hlow) hward
  -- the factorization `G = (1 + G T) K'⁻¹`
  set T : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := orbDiag (fun x => d x - zt) with hT
  have hTn : ‖T‖ ≤ η * (1 + K) := by
    refine QD.Lib.M8Shared.norm_diagonal_le_of (by positivity) fun p => ?_
    have e : d p.1 - zt = Complex.I * ((η * (1 - √s) : ℝ) : ℂ) + (η : ℂ) * (cplx S *ᵥ g) p.1 := by
      simp only [hd, hz, hzt]
      push_cast
      ring
    change ‖d p.1 - zt‖ ≤ _
    rw [e, mul_add, mul_one]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · have h1 : (0 : ℝ) ≤ 1 - √s := by linarith
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hη0.le h1)]
      exact mul_le_of_le_one_right hη0.le (by linarith)
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hη0.le]
      exact mul_le_mul_of_nonneg_left (hSn p.1) hη0.le
  have hK'T : H' - orbDiag d = K' - T := by
    have e : T = orbDiag d - zt • 1 := by
      rw [hT, ← QD.Lib.OrbProfileTools.orbDiag_const (σ := Λ) (M := M) zt]
      unfold orbDiag
      rw [Matrix.diagonal_sub]
    rw [hK', e, sub_sub_sub_cancel_right]
  have hfac : G = (1 + G * T) * K'⁻¹ := by
    have h1 : G * (H' - orbDiag d) = 1 := by
      rw [hGA]
      exact Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hAu)
    have h2 : G * K' = 1 + G * T := by
      rw [hK'T, Matrix.mul_sub, sub_eq_iff_eq_add] at h1
      exact h1
    rw [← h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hK'd, Matrix.mul_one]
  have h1n : ‖(1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one]
    exact QD.Lib.M8Shared.norm_diagonal_le_of zero_le_one fun _ => by rw [norm_one]
  have hAn : ‖1 + G * T‖ ≤ K + 2 := by
    have h2 : ‖G * T‖ ≤ 1 + K := by
      refine (norm_mul_le _ _).trans ?_
      refine (mul_le_mul hGn hTn (norm_nonneg _) (inv_nonneg.2 hη0.le)).trans_eq ?_
      rw [inv_mul_cancel_left₀ hη0.ne']
    exact (norm_add_le _ _).trans (by linarith)
  -- `Im G ⪯ a Im K'⁻¹`
  set a : ℝ := (K + 3) ^ 3 / √s with ha
  have ha0 : 0 ≤ a := by positivity
  have hIm' : (matImPart K'⁻¹).PosSemidef := posSemidef_im_resolvent hH' hzt0
  have hle : matImPart G ≤ (a : ℂ) • matImPart K'⁻¹ := by
    have h1 : matImPart G ≤ ((η * (1 + K) : ℝ) : ℂ) • (Gᴴ * G) := by
      have := star_left_conjugate_le_conjugate (orbDiag_le (M := M) hupp) G
      rwa [Matrix.star_eq_conjTranspose, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, ← hward] at this
    have h2 : Gᴴ * G ≤ (((K + 2) ^ 2 : ℝ) : ℂ) • (K'⁻¹ᴴ * K'⁻¹) := by
      have := conj_mul_le (1 + G * T) K'⁻¹ hAn
      rwa [← hfac] at this
    have h3 : (η * (1 + K)) * (K + 2) ^ 2 ≤ a * (√s * η) := by
      have e : a * (√s * η) = η * (K + 3) ^ 3 := by
        rw [ha]
        field_simp
      have h4 : (1 + K) * (K + 2) ^ 2 ≤ (K + 3) ^ 3 := by
        rw [pow_succ' (K + 3) 2]
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2) (by positivity) (by linarith)
      rw [e, mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 hη0.le
    have hPSD : 0 ≤ K'⁻¹ᴴ * K'⁻¹ := (Matrix.posSemidef_conjTranspose_mul_self _).nonneg
    refine h1.trans ?_
    rw [im_resolvent hH' hzt0, hztim, ← hK', smul_smul, ← Complex.ofReal_mul]
    rw [Matrix.le_iff]
    have h5 : (((K + 2) ^ 2 : ℝ) : ℂ) • (K'⁻¹ᴴ * K'⁻¹) - Gᴴ * G ≥ 0 := sub_nonneg.2 h2
    have e : ((a * (√s * η) : ℝ) : ℂ) • (K'⁻¹ᴴ * K'⁻¹) - ((η * (1 + K) : ℝ) : ℂ) • (Gᴴ * G) =
        ((η * (1 + K) : ℝ) : ℂ) • ((((K + 2) ^ 2 : ℝ) : ℂ) • (K'⁻¹ᴴ * K'⁻¹) - Gᴴ * G) +
          ((a * (√s * η) - (η * (1 + K)) * (K + 2) ^ 2 : ℝ) : ℂ) • (K'⁻¹ᴴ * K'⁻¹) := by
      rw [smul_sub, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_sub (a * (√s * η)), sub_smul]
      abel
    rw [e]
    refine Matrix.PosSemidef.add ?_ ?_
    · exact (Matrix.nonneg_iff_posSemidef.1 h5).smul (Complex.zero_le_real.2 (mul_nonneg hη0.le (by linarith)))
    · exact (Matrix.nonneg_iff_posSemidef.1 hPSD).smul (Complex.zero_le_real.2 (sub_nonneg.2 h3))
  -- `G₁ = √s (H - z̃)⁻¹`
  set G1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ :=
    matResolvent (((√s)⁻¹ : ℝ) • H) ((E : ℂ) + Complex.I * ((η : ℝ) : ℂ)) with hG1
  have hG1e : G1 = ((√s : ℝ) : ℂ) • Kf⁻¹ := by
    have e : ((√s)⁻¹ : ℝ) • H - ((E : ℂ) + Complex.I * ((η : ℝ) : ℂ)) • 1 = (((√s)⁻¹ : ℝ) : ℂ) • Kf := by
      have hr : ((√s : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      have e1 : (((√s)⁻¹ : ℝ) : ℂ) * zt = (E : ℂ) + Complex.I * ((η : ℝ) : ℂ) := by
        rw [hzt]
        push_cast
        field_simp
      rw [hKf, smul_sub, smul_smul, e1, Complex.coe_smul]
    rw [hG1, matResolvent, e]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne',
      Complex.ofReal_one, one_smul, Matrix.mul_nonsing_inv _ hKd]
  have hImK : matImPart Kf⁻¹ = (((√s)⁻¹ : ℝ) : ℂ) • matImPart G1 := by
    rw [hG1e, matImPart_smul_real, smul_smul, ← Complex.ofReal_mul, inv_mul_cancel₀ hr0.ne', Complex.ofReal_one, one_smul]
  have hG1P : (matImPart G1).PosSemidef := by
    rw [hG1e, matImPart_smul_real]
    exact (posSemidef_im_resolvent hH hzt0).smul (Complex.zero_le_real.2 hr0.le)
  refine ⟨(a : ℂ) • matImPart (K'⁻¹ - Kf⁻¹), ?_, ?_, hG1P, ?_⟩
  · exact Matrix.IsHermitian.smul (QD.Lib.ImaginaryTools.isHermitian_matImPart _) (Complex.conj_ofReal a)
  · have h1 : ((a : ℂ) • matImPart (K'⁻¹ - Kf⁻¹)).rank ≤ (matImPart (K'⁻¹ - Kf⁻¹)).rank := by
      rw [Matrix.smul_eq_diagonal_mul]
      exact Matrix.rank_mul_le_right _ _
    have h2 : K'⁻¹ - Kf⁻¹ = K'⁻¹ * (H - H') * Kf⁻¹ := by
      have e : H - H' = Kf - K' := by rw [hKf, hK', sub_sub_sub_cancel_right]
      rw [e, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hKd, Matrix.mul_one,
        Matrix.nonsing_inv_mul _ hK'd, Matrix.one_mul]
    have h3 : (K'⁻¹ - Kf⁻¹).rank ≤ (H - H').rank := by
      rw [h2]
      exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
    exact h1.trans ((rank_matImPart_le _).trans (Nat.mul_le_mul_left 2 h3))
  · have hb : a * (√s)⁻¹ ≤ c := by
      have e : a * (√s)⁻¹ = (K + 3) ^ 3 / s := by
        rw [ha, ← div_eq_mul_inv, div_div, Real.mul_self_sqrt hs0.le]
      rw [e, div_le_iff₀ hs0]
      have h1 : 0 ≤ (K + 3) ^ 3 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hs (show 0 ≤ c by linarith)
      linarith
    have e : (c : ℂ) • matImPart G1 + (a : ℂ) • matImPart (K'⁻¹ - Kf⁻¹) - matImPart G =
        ((c - a * (√s)⁻¹ : ℝ) : ℂ) • matImPart G1 + ((a : ℂ) • matImPart K'⁻¹ - matImPart G) := by
      rw [matImPart_sub, hImK, smul_sub, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_sub, sub_smul]
      abel
    rw [e]
    exact (hG1P.smul (Complex.zero_le_real.2 (sub_nonneg.2 hb))).add (Matrix.le_iff.1 hle)

end QD.Box
