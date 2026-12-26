module

public import QD.Defs.M9.Scalar
public import QD.Lib.SchurComplement
public import QD.Lib.PropagationShared
public import QD.Lib.Semicircle
public import QD.Lib.BranchRegularity.RightClosed
public import Mathlib.Analysis.Matrix.PosDef

/-!
# `M9CountstepClaim`: the factor `s_J^{-1/2}` (§14.3, proof of Proposition 14.1)

`G⁰ = (H^Λ_{s_J} - z_*)⁻¹` is `s_J^{-1/2}` times the inverse of `s_J^{-1/2} H^Λ_{s_J}` at the normalized shift `z_*/√s_J`
("`G⁰` is `s_J^{-1/2}` times the corresponding inverse"), and the factor `s_J^{-1/2} ≥ 1` only increases the eigenvalues
. Frames supported on a set of coordinates are moved to the compression to this set.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace QD.M9CountstepClaim

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
lemma matImPart_real_smul (c : ℝ) (X : Matrix ι ι ℂ) : matImPart ((c : ℂ) • X) = (c : ℂ) • matImPart X := by
  unfold matImPart
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, ← smul_sub, smul_comm]

omit [Fintype ι] [DecidableEq ι] in
lemma compress_smul (c : ℂ) (X : Matrix ι ι ℂ) (I : Finset ι) : compress (c • X) I = c • compress X I := rfl

/-- `X ⪰ θ` and `cθ ≥ t`, `c ≥ 0`, give `cX ⪰ t`. -/
lemma posSemidef_smul_sub {n : Type*} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ} {θ t c : ℝ} (hc : 0 ≤ c)
    (hX : (X - (θ : ℂ) • 1).PosSemidef) (ht : t ≤ c * θ) : ((c : ℂ) • X - (t : ℂ) • 1).PosSemidef := by
  have h1 := hX.smul (a := (c : ℂ)) (Complex.zero_le_real.2 hc)
  have h2 : (((c * θ - t : ℝ) : ℂ) • (1 : Matrix n n ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (Complex.zero_le_real.2 (by linarith))
  convert h1.add h2 using 1
  rw [smul_sub, smul_smul]
  push_cast
  module

/-- The imaginary part of the scalar shift is positive. -/
lemma im_scalarShift_pos {J : ℝ} (hJ : 0 < J) (E : ℝ) : 0 < (scalarShift J E).im := by
  have hz : 0 < ((E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ)).im := by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    exact Real.rpow_pos_of_pos hJ _
  have hm := QD.Lib.PropagationShared.im_scStieltjes_pos' hz
  unfold scalarShift
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    zero_mul, one_mul, zero_add, add_zero]
  have h1 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ _
  have h2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ _
  nlinarith

/-- `G⁰ = s_J^{-1/2} (s_J^{-1/2} H - z_*/√s_J)⁻¹` (§14.3). -/
lemma scalarResolvent_eq {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {J : ℝ} (hJ : 0 < J) (hs : 0 < timeOf J) (E : ℝ)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) :
    scalarResolvent J E H = ((((√(timeOf J))⁻¹ : ℝ) : ℂ)) •
      matResolvent ((((√(timeOf J))⁻¹ : ℝ) : ℂ) • H) (normalizedShift J E) := by
  set r : ℝ := √(timeOf J) with hr
  have hr0 : 0 < r := Real.sqrt_pos.2 hs
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
  set Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ := ((r⁻¹ : ℝ) : ℂ) • H with hY
  have hYh : Y.IsHermitian := by
    rw [hY, Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hH.eq]
  have hw : 0 < (normalizedShift J E).im := by
    unfold normalizedShift
    rw [Complex.div_ofReal_im]
    exact div_pos (im_scalarShift_pos hJ E) hr0
  have hdet : IsUnit (Y - normalizedShift J E • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).1 (QD.Lib.SchurComplement.isUnit_sub_smul hYh hw)
  have hHY : H - scalarShift J E • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      (r : ℂ) • (Y - normalizedShift J E • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)) := by
    rw [smul_sub, hY, smul_smul, smul_smul, normalizedShift, ← Complex.ofReal_mul,
      mul_inv_cancel₀ hr0.ne', Complex.ofReal_one, one_smul, mul_div_cancel₀ _ hrc]
  unfold scalarResolvent matResolvent
  rw [hHY]
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.nonsing_inv_mul _ hdet, Complex.ofReal_inv, inv_mul_cancel₀ hrc,
    one_smul]

omit [DecidableEq ι] in
/-- A frame vanishing off a set of coordinates is a frame of the compression to this set. -/
lemma frame_restrict {q : ℕ} (I : Finset ι) (V : Matrix ι (Fin q) ℂ) (hV : ∀ p ∉ I, ∀ j, V p j = 0)
    (X : Matrix ι ι ℂ) :
    (V.submatrix Subtype.val id : Matrix I (Fin q) ℂ)ᴴ * compress X I * V.submatrix Subtype.val id = Vᴴ * X * V := by
  have hsum : ∀ f : ι → ℂ, (∀ p ∉ I, f p = 0) → ∑ p : I, f p.1 = ∑ p, f p := fun f hf => by
    rw [Finset.sum_coe_sort I f]
    exact Finset.sum_subset (Finset.subset_univ I) fun p _ hp => hf p hp
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply, id, compress, rectBlock]
  rw [hsum (fun p => (∑ r : I, star (V r.1 i) * X r.1 p) * V p j) fun p hp => by rw [hV p hp, mul_zero]]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact hsum (fun r => star (V r i) * X r p) fun r hr => by rw [hV r hr, star_zero, zero_mul]

lemma frame_restrict_one {q : ℕ} (I : Finset ι) (V : Matrix ι (Fin q) ℂ) (hV : ∀ p ∉ I, ∀ j, V p j = 0) :
    (V.submatrix Subtype.val id : Matrix I (Fin q) ℂ)ᴴ * V.submatrix Subtype.val id = Vᴴ * V := by
  have h := frame_restrict I V hV 1
  rw [Matrix.mul_one] at h
  rw [← h]
  congr 1
  rw [compress, rectBlock, Matrix.submatrix_one _ Subtype.val_injective, Matrix.mul_one]

/-- The normalized shift: `J^{-10} ≤ Im z ≤ (J^{-10} + J^{-2})/√s_J` and `|Re z| ≤ (|E| + J^{-2})/√s_J`. -/
lemma normalizedShift_bounds {J : ℝ} (hJ : 0 < J) (hs : 0 < timeOf J) (hs1 : timeOf J ≤ 1) (E : ℝ) :
    J ^ (-10 : ℝ) ≤ (normalizedShift J E).im ∧
      (normalizedShift J E).im ≤ (J ^ (-10 : ℝ) + J ^ (-2 : ℝ)) / √(timeOf J) ∧
      |(normalizedShift J E).re| ≤ (|E| + J ^ (-2 : ℝ)) / √(timeOf J) := by
  set w : ℂ := (E : ℂ) + Complex.I * ((J ^ (-10 : ℝ) : ℝ) : ℂ) with hw
  have hwi : 0 < w.im := by
    rw [hw]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      zero_mul, one_mul, zero_add]
    exact Real.rpow_pos_of_pos hJ _
  have hm := QD.Lib.PropagationShared.im_scStieltjes_pos' hwi
  have hn := (QD.Lib.BranchRegularity.scStieltjes_mem hwi).2
  set m := scStieltjes w with hmdef
  have hmi : m.im < 1 := lt_of_le_of_lt (Complex.im_le_norm m) hn
  have hmr : |m.re| < 1 := lt_of_le_of_lt (Complex.abs_re_le_norm m) hn
  have hr0 : 0 < √(timeOf J) := Real.sqrt_pos.2 hs
  have hr1 : √(timeOf J) ≤ 1 := Real.sqrt_le_one.mpr hs1
  have h10 : 0 < J ^ (-10 : ℝ) := Real.rpow_pos_of_pos hJ _
  have h2 : 0 < J ^ (-2 : ℝ) := Real.rpow_pos_of_pos hJ _
  have hre : (normalizedShift J E).re = (E + J ^ (-2 : ℝ) * m.re) / √(timeOf J) := by
    unfold normalizedShift scalarShift
    rw [Complex.div_ofReal_re, ← hw, ← hmdef]
    congr 1
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      zero_mul, sub_zero]
    rw [hw]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, add_zero, sub_self]
  have him : (normalizedShift J E).im = (J ^ (-10 : ℝ) + J ^ (-2 : ℝ) * m.im) / √(timeOf J) := by
    unfold normalizedShift scalarShift
    rw [Complex.div_ofReal_im, ← hw, ← hmdef]
    congr 1
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.ofReal_im,
      zero_mul, add_zero]
    rw [hw]
    simp only [Complex.add_im, Complex.ofReal_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      mul_zero, one_mul, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [him, le_div_iff₀ hr0]
    nlinarith
  · rw [him]
    exact div_le_div_of_nonneg_right (by nlinarith) hr0.le
  · rw [hre, abs_div, abs_of_pos hr0]
    refine div_le_div_of_nonneg_right ?_ hr0.le
    calc |E + J ^ (-2 : ℝ) * m.re| ≤ |E| + |J ^ (-2 : ℝ) * m.re| := abs_add_le _ _
      _ ≤ |E| + J ^ (-2 : ℝ) := by
        rw [abs_mul, abs_of_pos h2]
        nlinarith [abs_nonneg m.re]

end QD.M9CountstepClaim
