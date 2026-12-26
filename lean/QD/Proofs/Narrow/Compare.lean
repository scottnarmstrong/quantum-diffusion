module

public import QD.Proofs.Narrow.Block
public import QD.Proofs.Narrow.Lorentz
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Proposition 21.4: the resolvent blocks near the real axis against the boundary blocks

proof of Proposition 21.4. From (15.2) at the level `J` (the blocks move by at most `e_b` below
`η_J = J^{-12}`, and the boundary blocks are within `e_b` of the blocks at `η_J`) and the resolvent identity at the height `η_J`
(energy shifts `|E' - E|` cost `|E' - E| η_J^{-2}`):
* the forms `⟪v_x, Im G(E + δp + iη) w_y⟫` are within `2e_b + δ|p|η_J^{-2}` of `v^* [Im G]_{xy}(E + i0) w` (Step 3);
* `Im⟪w_y, G(E + iδ) w_y⟫ ≤ 3L^{ν₀} + 2e_b` for a unit `w`, from `Im G_{yy}(E + i0) ⪯ 3L^{ν₀}` (18.21), `δ ≤ η_J` (Step 1).
-/

@[expose] public section

open UnboundedSpectral QD.Lib.DiagonalResolvent
open scoped InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator ComplexOrder

namespace QD.Narrow

open QD.Lib.SiteBlockForms (form_siteBlock_two norm_vecAt)

open QD.Lib.CalcAdjoint (adjoint_calc)

variable {M : ℕ}

/-- `|v^* Z w| ≤ ‖Z‖ |v| |w|`. -/
lemma norm_form_le (Z : Matrix (Fin M) (Fin M) ℂ) (a b : EuclideanSpace ℂ (Fin M)) :
    ‖star a.ofLp ⬝ᵥ (Z *ᵥ b.ofLp)‖ ≤ ‖Z‖ * (‖a‖ * ‖b‖) := by
  have e : star a.ofLp ⬝ᵥ (Z *ᵥ b.ofLp) = ⟪a, (EuclideanSpace.equiv (Fin M) ℂ).symm (Z *ᵥ b.ofLp)⟫_ℂ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [e]
  refine (norm_inner_le_norm _ _).trans ?_
  have h := Matrix.l2_opNorm_mulVec Z b
  calc ‖a‖ * ‖(EuclideanSpace.equiv (Fin M) ℂ).symm (Z *ᵥ b.ofLp)‖ ≤ ‖a‖ * (‖Z‖ * ‖b‖) :=
        mul_le_mul_of_nonneg_left h (norm_nonneg _)
    _ = ‖Z‖ * (‖a‖ * ‖b‖) := by ring

lemma siteBlock_smul (c : ℂ) (T : Hil M →L[ℂ] Hil M) (x y : Site) :
    siteBlock M (c • T) x y = c • siteBlock M T x y := by
  ext o o'
  change ⟪basisVec x o, (c • T) (basisVec y o')⟫_ℂ = c * ⟪basisVec x o, T (basisVec y o')⟫_ℂ
  rw [smul_apply, inner_smul_right]

/-- The block of an operator is no larger than the operator. -/
lemma norm_siteBlock_two_le (T : Hil M →L[ℂ] Hil M) (x y : Site) : ‖siteBlock M T x y‖ ≤ ‖T‖ := by
  have h := QD.Lib.OpNormBilin.matOpNorm_le_of_bilin (siteBlock M T x y) (norm_nonneg T) fun u u' hu hu' => by
    rw [form_siteBlock_two]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_vecAt, hu, one_mul]
    refine (T.le_opNorm _).trans ?_
    rw [norm_vecAt, hu', mul_one]
  unfold matOpNorm at h
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at h

variable {A : Hil M →ₗ.[ℂ] Hil M} {Φ : (ℝ → ℂ) → Hil M →L[ℂ] Hil M}

lemma adjoint_res (hΦ : IsBorelCalculus A Φ) {z : ℂ} (hz : z.im ≠ 0) :
    ContinuousLinearMap.adjoint (res Φ z) = res Φ (conj z) := by
  have hm : Measurable fun s : ℝ => ((s : ℂ) - z)⁻¹ := (Complex.measurable_ofReal.sub_const z).inv
  rw [res, adjoint_calc hΦ hm (UnboundedSpectral.BorelCalculusMeasures.bounded_inv_sub hz), res]
  congr 1
  funext s
  rw [map_inv₀, map_sub, Complex.conj_ofReal]

/-- `‖G(z) - G(w)‖ ≤ |z - w| |Im z|⁻¹ |Im w|⁻¹`. -/
lemma norm_res_sub_le (hSA : SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) {z w : ℂ} (hz : z.im ≠ 0)
    (hw : w.im ≠ 0) : ‖res Φ z - res Φ w‖ ≤ ‖z - w‖ * (|z.im|⁻¹ * |w.im|⁻¹) := by
  obtain ⟨-, hzb, hid, -⟩ := calculus_resolvent hSA hΦ hz
  have hwb := (calculus_resolvent hSA hΦ hw).2.1
  have hid' : res Φ z - res Φ w = (z - w) • (res Φ z * res Φ w) := hid w hw
  change ‖res Φ z‖ ≤ |z.im|⁻¹ at hzb
  change ‖res Φ w‖ ≤ |w.im|⁻¹ at hwb
  rw [hid', norm_smul]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans (mul_le_mul hzb hwb (norm_nonneg _)
    ((norm_nonneg _).trans hzb))) (norm_nonneg _)

/-- The block of `Im G(a + iη)`: `(2i)⁻¹(G_{xy}(z) - G_{yx}(z)^*)`, `z = a + iη`. -/
lemma siteBlock_imRes (hΦ : IsBorelCalculus A Φ) (a : ℝ) {η : ℝ} (hη : η ≠ 0) (x y : Site) :
    siteBlock M (imRes Φ a η) x y = (2 * Complex.I)⁻¹ • (latticeResolventBlock Φ ((a : ℂ) + (η : ℂ) * Complex.I) x y -
      (latticeResolventBlock Φ ((a : ℂ) + (η : ℂ) * Complex.I) y x)ᴴ) := by
  have hz : ((a : ℂ) + (η : ℂ) * Complex.I).im ≠ 0 := by simpa using hη
  have hc : conj ((a : ℂ) + (η : ℂ) * Complex.I) = (a : ℂ) - (η : ℂ) * Complex.I := by
    simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg]
  have h := adjoint_res hΦ hz
  rw [hc] at h
  rw [imRes, siteBlock_smul, siteBlock_sub, ← h, QD.Lib.CutBlock.siteBlock_adjoint]
  rfl

/-- **The constant of Step 3**: `‖[Im G(E + δp + iη)]_{xy} - [Im G]_{xy}(E + i0)‖ ≤ 2e_b + δ|p|η_J^{-2}`. -/
lemma norm_imRes_block_sub_le (hSA : SelfAdjointResolvent.Stmt) (hΦ : IsBorelCalculus A Φ) {E δ p η ηJ eb : ℝ}
    (hη : 0 < η) (hηJ : 0 < ηJ) (x y : Site) {Bxy Byx : Matrix (Fin M) (Fin M) ℂ}
    (h1 : ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (η : ℂ) * Complex.I) x y -
      latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (ηJ : ℂ) * Complex.I) x y‖ ≤ eb)
    (h2 : ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (η : ℂ) * Complex.I) y x -
      latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (ηJ : ℂ) * Complex.I) y x‖ ≤ eb)
    (h3 : ‖Bxy - latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) x y‖ ≤ eb)
    (h4 : ‖Byx - latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y x‖ ≤ eb) :
    ‖siteBlock M (imRes Φ (E + δ * p) η) x y - (2 * Complex.I)⁻¹ • (Bxy - Byxᴴ)‖ ≤ 2 * eb + |δ * p| * (ηJ⁻¹ * ηJ⁻¹) := by
  set z : ℂ := ((E + δ * p : ℝ) : ℂ) + (ηJ : ℂ) * Complex.I
  set w : ℂ := (E : ℂ) + (ηJ : ℂ) * Complex.I
  have hzi : z.im = ηJ := by simp [z]
  have hwi : w.im = ηJ := by simp [w]
  have hshift : ∀ u v : Site, ‖latticeResolventBlock Φ z u v - latticeResolventBlock Φ w u v‖ ≤
      |δ * p| * (ηJ⁻¹ * ηJ⁻¹) := by
    intro u v
    have hb := norm_siteBlock_two_le (res Φ z - res Φ w) u v
    rw [siteBlock_sub] at hb
    refine hb.trans ((norm_res_sub_le hSA hΦ (by rw [hzi]; exact hηJ.ne') (by rw [hwi]; exact hηJ.ne')).trans ?_)
    have hzw : z - w = ((δ * p : ℝ) : ℂ) := by simp only [z, w]; push_cast; ring
    rw [hzw, Complex.norm_real, Real.norm_eq_abs, hzi, hwi, abs_of_pos hηJ]
  have hX : ∀ u v : Site, ∀ B : Matrix (Fin M) (Fin M) ℂ,
      ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (η : ℂ) * Complex.I) u v - latticeResolventBlock Φ z u v‖ ≤ eb →
      ‖B - latticeResolventBlock Φ w u v‖ ≤ eb →
      ‖latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (η : ℂ) * Complex.I) u v - B‖ ≤
        2 * eb + |δ * p| * (ηJ⁻¹ * ηJ⁻¹) := by
    intro u v B ha hb
    have e : latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (η : ℂ) * Complex.I) u v - B =
        (latticeResolventBlock Φ (((E + δ * p : ℝ) : ℂ) + (η : ℂ) * Complex.I) u v - latticeResolventBlock Φ z u v) +
        (latticeResolventBlock Φ z u v - latticeResolventBlock Φ w u v) - (B - latticeResolventBlock Φ w u v) := by
      abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have := (norm_add_le _ _).trans (add_le_add ha (hshift u v))
    linarith only [this, hb]
  have hxy := hX x y Bxy h1 h3
  have hyx := hX y x Byx h2 h4
  rw [siteBlock_imRes hΦ (E + δ * p) hη.ne' x y]
  push_cast
  rw [← smul_sub, norm_smul]
  have e2 : latticeResolventBlock Φ (((E : ℂ) + (δ : ℂ) * (p : ℂ)) + (η : ℂ) * Complex.I) x y -
      (latticeResolventBlock Φ (((E : ℂ) + (δ : ℂ) * (p : ℂ)) + (η : ℂ) * Complex.I) y x)ᴴ - (Bxy - Byxᴴ) =
      (latticeResolventBlock Φ (((E : ℂ) + (δ : ℂ) * (p : ℂ)) + (η : ℂ) * Complex.I) x y - Bxy) -
      (latticeResolventBlock Φ (((E : ℂ) + (δ : ℂ) * (p : ℂ)) + (η : ℂ) * Complex.I) y x - Byx)ᴴ := by
    rw [Matrix.conjTranspose_sub]
    abel
  have hn : ‖(2 * Complex.I)⁻¹‖ = 1 / 2 := by simp
  push_cast at hxy hyx
  rw [e2, hn]
  have h5 := (norm_sub_le _ _).trans (add_le_add hxy (le_of_eq_of_le (Matrix.l2_opNorm_conjTranspose _) hyx))
  have h0 : 0 ≤ 2 * eb + |δ * p| * (ηJ⁻¹ * ηJ⁻¹) := (norm_nonneg _).trans hxy
  nlinarith only [h5, h0]

lemma form_conjTranspose (B : Matrix (Fin M) (Fin M) ℂ) (b : Fin M → ℂ) :
    star b ⬝ᵥ (Bᴴ *ᵥ b) = star (star b ⬝ᵥ (B *ᵥ b)) := by
  rw [Matrix.mulVec_conjTranspose, Matrix.star_dotProduct_star, ← Matrix.dotProduct_mulVec]

lemma star_dotProduct_self_eq (b : EuclideanSpace ℂ (Fin M)) : star b.ofLp ⬝ᵥ b.ofLp = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  have h := inner_self_eq_norm_sq_to_K (𝕜 := ℂ) b
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
  rw [h]
  push_cast
  rfl

/-- **The `Im` bound of Step 1**: `Im⟪w_y, G(E + iδ) w_y⟫ ≤ 3L^{ν₀} + 2e_b` for a unit `w`. -/
lemma lor_vecAt_le {E δ ηJ eb L : ℝ} (y : Site) {Byy : Matrix (Fin M) (Fin M) ℂ}
    (hP : ((((3 * L : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) - (2 * Complex.I)⁻¹ • (Byy - Byyᴴ)).PosSemidef)
    (h1 : ‖latticeResolventBlock Φ ((E : ℂ) + (δ : ℂ) * Complex.I) y y -
      latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y y‖ ≤ eb)
    (h3 : ‖Byy - latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y y‖ ≤ eb)
    (b : EuclideanSpace ℂ (Fin M)) (hb : ‖b‖ = 1) :
    lor Φ E δ (vecAt y b.ofLp) ≤ 3 * L + 2 * eb := by
  set G := latticeResolventBlock Φ ((E : ℂ) + (δ : ℂ) * Complex.I) y y
  have hlor : lor Φ E δ (vecAt y b.ofLp) = (star b.ofLp ⬝ᵥ (G *ᵥ b.ofLp)).im := by
    rw [lor, ← form_siteBlock_two]
    rfl
  set q := star b.ofLp ⬝ᵥ (Byy *ᵥ b.ofLp)
  have hsplit : star b.ofLp ⬝ᵥ (G *ᵥ b.ofLp) = q + star b.ofLp ⬝ᵥ ((G - Byy) *ᵥ b.ofLp) := by
    rw [Matrix.sub_mulVec, dotProduct_sub]
    ring
  have hGB : ‖G - Byy‖ ≤ 2 * eb := by
    have e : G - Byy = (G - latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y y) -
        (Byy - latticeResolventBlock Φ ((E : ℂ) + (ηJ : ℂ) * Complex.I) y y) := by abel
    rw [e]
    have := (norm_sub_le _ _).trans (add_le_add h1 h3)
    linarith only [this]
  have hr : ‖star b.ofLp ⬝ᵥ ((G - Byy) *ᵥ b.ofLp)‖ ≤ 2 * eb := by
    have := norm_form_le (G - Byy) b b
    rw [hb, mul_one, mul_one] at this
    exact this.trans hGB
  have hq : q.im ≤ 3 * L := by
    have h0 := hP.dotProduct_mulVec_nonneg b.ofLp
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      star_dotProduct_self_eq, hb, Matrix.smul_mulVec, dotProduct_smul, Matrix.sub_mulVec, dotProduct_sub,
      form_conjTranspose] at h0
    have h0' := (Complex.nonneg_iff.1 h0).1
    have e : ((2 * Complex.I)⁻¹ • (q - star q)).re = q.im := by
      rw [smul_eq_mul, Complex.star_def, Complex.sub_conj]
      simp [Complex.mul_re]
    simp only [Complex.sub_re, smul_eq_mul, Complex.ofReal_mul] at h0'
    rw [smul_eq_mul] at e
    simp only [one_pow, Complex.ofReal_one, mul_one, Complex.re_ofReal_mul] at h0'
    norm_num at h0'
    linarith only [h0', e]
  rw [hlor, hsplit, Complex.add_im]
  have := Complex.im_le_norm (star b.ofLp ⬝ᵥ ((G - Byy) *ᵥ b.ofLp))
  linarith only [hq, this, hr]

end QD.Narrow
