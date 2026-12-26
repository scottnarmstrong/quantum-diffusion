module

public import QD.Defs.M1.Shifted
public import QD.Defs.M1.Walk
public import QD.Lib.BlockDecay
public import QD.Lib.BlockSum
public import QD.Lib.NoiseCore
public import QD.Lib.OrbitalNorms
public import QD.Lib.Resolvent
public import QD.Lib.Walk

/-!
# Lemma 14.19: the diagonal change of the inverted matrix and the blocks

"The diagonal change `Υ` in the matrix being inverted is of norm at most `CJ^{-9}`". With
`Υ = diag f`, `G = G₀ + GΥG₀ = G₀ + G₀ΥG`. Also the lower bound of the imaginary diagonal blocks (`Im g`, the inverse of
`Im G_{xx}`, its persistence under a small change) and `|𝒳(G, G^*)_{xy}| ≤ ‖G_{xy}‖²`.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Change

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### The resolvent identity -/

/-- The diagonal of the change `Υ` between the matrices inverted at `(z₀, g₀)` and `(z, g)`. -/
noncomputable def diagChange (S : Matrix Λ Λ ℝ) (s : ℝ) (z z₀ : ℂ) (g g₀ : Λ → ℂ) : Λ → ℂ :=
  fun x => (z - z₀) + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ (g - g₀)) x

lemma shiftedArg_sub (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z z₀ : ℂ) (g g₀ : Λ → ℂ) :
    shiftedArg H S s z₀ g₀ - shiftedArg H S s z g = orbDiag (diagChange S s z z₀ g g₀) := by
  ext p q
  rcases eq_or_ne p q with rfl | h
  · simp [shiftedArg, orbDiag, diagChange, Matrix.mulVec_sub]
    ring
  · simp [shiftedArg, orbDiag, h]

lemma resolvent_identity {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {S : Matrix Λ Λ ℝ} {s : ℝ} {z z₀ : ℂ} {g g₀ : Λ → ℂ}
    (h : IsUnit (shiftedArg H S s z g)) (h₀ : IsUnit (shiftedArg H S s z₀ g₀)) :
    shiftedResolvent H S s z g = shiftedResolvent H S s z₀ g₀ +
        shiftedResolvent H S s z g * orbDiag (diagChange S s z z₀ g g₀) * shiftedResolvent H S s z₀ g₀ ∧
      shiftedResolvent H S s z g = shiftedResolvent H S s z₀ g₀ +
        shiftedResolvent H S s z₀ g₀ * orbDiag (diagChange S s z z₀ g g₀) * shiftedResolvent H S s z g := by
  unfold shiftedResolvent
  rw [← shiftedArg_sub H S s z z₀ g g₀]
  constructor
  · rw [← Matrix.inv_sub_inv (iff_of_true h h₀), add_sub_cancel]
  · have e := Matrix.inv_sub_inv (iff_of_true h₀ h)
    have e' : (shiftedArg H S s z₀ g₀)⁻¹ * (shiftedArg H S s z₀ g₀ - shiftedArg H S s z g) * (shiftedArg H S s z g)⁻¹ =
        (shiftedArg H S s z g)⁻¹ - (shiftedArg H S s z₀ g₀)⁻¹ := by
      rw [← neg_sub (shiftedArg H S s z g), mul_neg, neg_mul, ← e, neg_sub]
    rw [e', add_sub_cancel]

lemma norm_diagChange_le {c : Cond} (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {s μ : ℝ} (hs : s ≤ 1)
    {z z₀ : ℂ} {g g₀ : Λ → ℂ} (hg : ∀ x, ‖g x - g₀ x‖ ≤ μ) (x : Λ) :
    ‖diagChange (walkMatrix c Λ) s z z₀ g g₀ x‖ ≤ ‖z - z₀‖ + (1 - s) * μ := by
  have hτ : 0 ≤ 1 - s := by linarith
  have hS : ‖(cplx (walkMatrix c Λ) *ᵥ (g - g₀)) x‖ ≤ μ := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ y, ‖cplx (walkMatrix c Λ) x y * (g - g₀) y‖ ≤ ∑ y, walkMatrix c Λ x y * μ := by
          refine Finset.sum_le_sum fun y _ => ?_
          have h0 := QD.Lib.Walk.walkMatrix_nonneg hc hdeg x y
          rw [norm_mul, show cplx (walkMatrix c Λ) x y = ((walkMatrix c Λ x y : ℝ) : ℂ) from rfl,
            Complex.norm_real, Real.norm_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (hg y) h0
      _ = μ := by rw [← Finset.sum_mul, QD.Lib.Walk.walkMatrix_row_sum, one_mul]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hτ]
  exact mul_le_mul_of_nonneg_left hS hτ

lemma norm_block_sandwich_le {f : Λ → ℂ} {υ : ℝ} (hf : ∀ u, ‖f u‖ ≤ υ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ)
    (x y : Λ) : ‖block (A * orbDiag f * B) x y‖ ≤ ∑ u, ‖block A x u‖ * υ * ‖block B u y‖ := by
  rw [QD.Lib.BlockSum.block_mul_orbDiag_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [norm_smul]
  refine (mul_le_mul (hf u) (Matrix.l2_opNorm_mul _ _) (norm_nonneg _) ((norm_nonneg _).trans (hf u))).trans_eq ?_
  ring

/-- `‖G_{xy}‖ ≤ ‖G₀_{xy}‖ + ∑_u ‖A_{xu}‖ υ ‖B_{uy}‖` for `G = G₀ + AΥB`. -/
lemma norm_block_le_of_eq {G G₀ A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {f : Λ → ℂ} {υ : ℝ} (hf : ∀ u, ‖f u‖ ≤ υ)
    (h : G = G₀ + A * orbDiag f * B) (x y : Λ) :
    ‖block G x y‖ ≤ ‖block G₀ x y‖ + ∑ u, ‖block A x u‖ * υ * ‖block B u y‖ := by
  have e : block G x y = block G₀ x y + block (A * orbDiag f * B) x y := by
    rw [h]
    rfl
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_block_sandwich_le hf A B x y))

/-! ### The imaginary diagonal blocks -/

lemma le_im_siteTrace (hM : 1 ≤ M) {a : ℝ} (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ)
    (h : (matImPart (block G x x) - ((a : ℝ) : ℂ) • 1).PosSemidef) : a ≤ (siteTrace G x).im := by
  have hd : ∀ i : Fin M, a ≤ (G (x, i) (x, i)).im := by
    intro i
    have h1 := h.diag_nonneg (i := i)
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, QD.Lib.matImPart_diag, smul_eq_mul, mul_one,
      ← Complex.ofReal_sub, Complex.zero_le_real, sub_nonneg] at h1
    exact h1
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have e : (siteTrace G x).im = (M : ℝ)⁻¹ * ∑ i : Fin M, (G (x, i) (x, i)).im := by
    rw [siteTrace, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul, Complex.im_sum]
  rw [e, le_inv_mul_iff₀ hM0]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i _ => hd i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma norm_inv_matImPart_le {a : ℝ} (ha : 0 < a) (B : Matrix (Fin M) (Fin M) ℂ)
    (h : (matImPart B - ((a : ℝ) : ℂ) • 1).PosSemidef) : ‖(matImPart B)⁻¹‖ ≤ a⁻¹ := by
  set P := matImPart B with hP
  have ha1 : (((a : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)).PosDef := Matrix.PosDef.one.smul (by exact_mod_cast ha)
  have hPd : P.PosDef := by
    have := Matrix.PosDef.posSemidef_add h ha1
    rwa [sub_add_cancel] at this
  have hPu : IsUnit P := hPd.isUnit
  have hPdet : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).1 hPu
  have hIu : IsUnit (-Complex.I) := isUnit_iff_ne_zero.2 (neg_ne_zero.2 Complex.I_ne_zero)
  have hAu : IsUnit ((-Complex.I) • P) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (hIu.pow _).mul hPdet
  have hkey : ∀ v : Fin M → ℂ, a * ∑ i, ‖v i‖ ^ 2 ≤ -(star v ⬝ᵥ (((-Complex.I) • P) *ᵥ v)).im := by
    intro v
    have h1 := h.re_dotProduct_nonneg v
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul] at h1
    have h2 : star v ⬝ᵥ v = ((∑ i, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    rw [h2, smul_eq_mul, ← Complex.ofReal_mul] at h1
    simp only [map_sub, RCLike.re_to_complex, Complex.ofReal_re, sub_nonneg] at h1
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, neg_mul, Complex.neg_im, neg_neg, Complex.I_mul_im]
    exact h1
  have hinv := QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ hAu ha hkey
  have e : ((-Complex.I) • P)⁻¹ = Complex.I • P⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_nonsing_inv P hPdet, neg_mul, Complex.I_mul_I,
      neg_neg, one_smul]
  rwa [e, norm_smul, Complex.norm_I, one_mul] at hinv

/-- The lower bound of `Im G_{xx}` persists under a change of norm at most `a/2`. -/
lemma posSemidef_matImPart_add {a : ℝ} (ha : 0 < a) (B E : Matrix (Fin M) (Fin M) ℂ)
    (h : (matImPart B - ((a : ℝ) : ℂ) • 1).PosSemidef) (hE : ‖matImPart E‖ ≤ a / 2) :
    (matImPart (B + E) - (((a / 2 : ℝ)) : ℂ) • 1).PosSemidef := by
  have hherm : (matImPart E).IsHermitian := by
    unfold matImPart Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
    have : star ((2 * Complex.I)⁻¹) = -(2 * Complex.I)⁻¹ := by
      simp
    rw [this, neg_smul, ← smul_neg, neg_sub]
  have ha2 : 0 < a / 2 := half_pos ha
  set Q : Matrix (Fin M) (Fin M) ℂ := (((a / 2)⁻¹ : ℝ) : ℂ) • matImPart E with hQ
  have hQh : Q.IsHermitian := by
    unfold Matrix.IsHermitian
    rw [hQ, Matrix.conjTranspose_smul, hherm.eq, Complex.star_def, Complex.conj_ofReal]
  have hQn : ‖Q‖ ≤ 1 := by
    rw [hQ, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 ha2.le), inv_mul_le_one₀ ha2]
    exact hE
  have h1 := (QD.Lib.Walk.posSemidef_one_add_sub hQh hQn).1.smul (show (0 : ℂ) ≤ ((a / 2 : ℝ) : ℂ) by
    exact_mod_cast ha2.le)
  have e : matImPart (B + E) - (((a / 2 : ℝ)) : ℂ) • 1 =
      (matImPart B - ((a : ℝ) : ℂ) • 1) + (((a / 2 : ℝ)) : ℂ) • (1 + Q) := by
    have hadd : matImPart (B + E) = matImPart B + matImPart E := by
      unfold matImPart
      rw [Matrix.conjTranspose_add, ← smul_add, add_sub_add_comm]
    have hone : (((a / 2 : ℝ)) : ℂ) • Q = matImPart E := by
      rw [hQ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ha2.ne', Complex.ofReal_one, one_smul]
    have hsplit : ((a : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ) =
        (((a / 2 : ℝ)) : ℂ) • 1 + (((a / 2 : ℝ)) : ℂ) • 1 := by
      rw [← add_smul, ← Complex.ofReal_add, add_halves]
    rw [hadd, smul_add, hone, hsplit]
    abel
  rw [e]
  exact h.add h1

/-! ### Entries of the two-resolvent matrix -/

lemma norm_twoRes_conjTranspose_le (hM : 1 ≤ M) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    ‖twoRes G Gᴴ x y‖ ≤ ‖block G x y‖ ^ 2 := by
  refine (QD.Lib.Resolvent.norm_twoRes_le G Gᴴ x y).trans ?_
  rw [QD.Lib.NoiseCore.blockSq_conjTranspose, Real.mul_self_sqrt (QD.Lib.Resolvent.blockSq_nonneg _ _ _)]
  refine QD.Lib.NoiseCore.blockSq_le_sq G x y hM (le_of_eq ?_)
  rw [Matrix.cstar_norm_def]
  rfl

end QD.M9Change
