module

public import QD.Statements.M1.M1Ward
public import QD.Statements.M2.M2Inverses
public import QD.Lib.Approx
public import QD.Lib.BlockDecay
public import QD.Lib.NormSq
public import QD.Lib.Resolvent
public import QD.Lib.OrbSiteFacts
public import QD.Lib.SiteBounds
public import Mathlib.Analysis.Complex.Exponential

/-!
# Lemma 6.17, Step 1: the shifted resolvent on one cube

The norm, the decay of the blocks, the lower bound of the imaginary part of the trace field and the two orders of the Ward
identity (proof of Lemma 6.17).
-/

@[expose] public section

open scoped Matrix ComplexOrder Matrix.Norms.L2Operator
open QD.Lib.Resolvent (blockSq blockSq_nonneg)

namespace QD.M2Agreement

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-! ### Rows and columns of a matrix -/

/-- A row of a left inverse of `A` has Euclidean norm at least `‖A‖⁻¹`. -/
lemma one_le_row_mul_norm {n : Type*} [Fintype n] [DecidableEq n] (G A : Matrix n n ℂ) (h : G * A = 1) (p : n) :
    1 ≤ (∑ q, ‖G p q‖ ^ 2) * ‖A‖ ^ 2 := by
  have h1 : ∑ q, G p q * A q p = 1 := by
    have := congrFun (congrFun h p) p
    rwa [Matrix.mul_apply, Matrix.one_apply_eq] at this
  have h2 : (1 : ℝ) ≤ ∑ q, ‖G p q‖ * ‖A q p‖ := by
    have := norm_sum_le Finset.univ fun q => G p q * A q p
    rw [h1, norm_one] at this
    simpa only [norm_mul] using this
  have h3 := (pow_le_pow_left₀ zero_le_one h2 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  rw [one_pow] at h3
  exact h3.trans (mul_le_mul_of_nonneg_left (QD.Lib.NormSq.sum_norm_sq_col_le A p) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-! ### A Hermitian matrix minus a diagonal with positive imaginary part -/

lemma im_quad (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian) (d : Λ → ℂ) (v : Λ × Fin M → ℂ) :
    (star v ⬝ᵥ ((H - orbDiag d) *ᵥ v)).im = -∑ p, (d p.1).im * ‖v p‖ ^ 2 := by
  have hH0 : (star v ⬝ᵥ (H *ᵥ v)).im = 0 := hH.im_star_dotProduct_mulVec_self v
  have hD : (star v ⬝ᵥ (orbDiag d *ᵥ v)).im = ∑ p, (d p.1).im * ‖v p‖ ^ 2 := by
    simp only [orbDiag, dotProduct, Matrix.mulVec_diagonal, Complex.im_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, Pi.star_apply, Complex.star_def]
    simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_im, hH0, hD, zero_sub]

lemma shift_inv (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian) (d : Λ → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x, δ ≤ (d x).im) : IsUnit (H - orbDiag d) ∧ ‖(H - orbDiag d)⁻¹‖ ≤ δ⁻¹ := by
  have hq : ∀ v : Λ × Fin M → ℂ, δ * ∑ p, ‖v p‖ ^ 2 ≤ -(star v ⬝ᵥ ((H - orbDiag d) *ᵥ v)).im := by
    intro v
    rw [im_quad H hH d v, neg_neg, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hd p.1) (sq_nonneg _)
  have hu : IsUnit (H - orbDiag d) := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun v w hvw => ?_
    have h0 : (H - orbDiag d) *ᵥ (v - w) = 0 := by rw [Matrix.mulVec_sub, hvw, sub_self]
    have h1 := hq (v - w)
    rw [h0, dotProduct_zero, Complex.zero_im, neg_zero] at h1
    have h2 : ∑ p, ‖(v - w) p‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h1 hδ) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    funext p
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h2 p (Finset.mem_univ p)
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h3))
  exact ⟨hu, QD.Lib.BlockDecay.norm_inv_le_of_neg_im _ hu hδ hq⟩

/-! ### Range one and the decay of the blocks of the inverse -/

lemma supDist_le_one_of_nnBond {x y : Fin 3 → ℤ} (h : IsNNBond x y) : supDist x y ≤ 1 := by
  refine Finset.sup_le fun i hi => ?_
  exact (Finset.single_le_sum (f := fun i => (x i - y i).natAbs) (fun _ _ => Nat.zero_le _) hi).trans h.le

lemma block_eq_zero_of_far {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : IsRangeOne H) (x y : Λ)
    (h : 1 < supDist x.1 y.1) : block H x y = 0 := by
  refine hH x y (fun e => ?_) fun hb => ?_
  · rw [e, QD.Lib.Walk.supDist_self] at h
    exact absurd h (by omega)
  · exact absurd (supDist_le_one_of_nnBond hb) (by omega)

lemma block_sub_orbDiag (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (d : Λ → ℂ) {x y : Λ} (h : x ≠ y) :
    block (H - orbDiag d) x y = block H x y := by
  ext a b
  have : (x, a) ≠ (y, b) := fun e => h (congrArg Prod.fst e)
  simp [block, orbDiag, this]

/-- (6.32) for the resolvents of the lemma: the blocks far from the diagonal are exponentially small. -/
lemma far_block {c₀ J : ℝ} (hc₀ : 0 < c₀)
    (hexp : ∀ (Λ : Finset (Fin 3 → ℤ)) (M : ℕ) (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (b₁ b₂ : ℝ),
      IsUnit Z → OrbHasRange 1 Z → 0 ≤ b₁ → (∀ x y : Λ, x ≠ y → matOpNorm (block Z x y) ≤ b₁) →
      matOpNorm Z⁻¹ ≤ b₂ →
      ∀ x y : Λ, matOpNorm (block Z⁻¹ x y) ≤ 2 * b₂ * Real.exp (-(c₀ * supDist x.1 y.1) / (1 + b₁ * b₂)))
    (hJ : 1 ≤ J) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian)
    (hr : ∀ x y : Λ, 1 < supDist x.1 y.1 → block H x y = 0) (hb : ∀ x y : Λ, ‖block H x y‖ ≤ J)
    (d : Λ → ℂ) (hd : ∀ x, (J ^ 10)⁻¹ ≤ (d x).im) (x y : Λ) (hxy : J ^ 30 / 2 < supDist x.1 y.1) :
    ‖block (H - orbDiag d)⁻¹ x y‖ ≤ 2 * J ^ 10 * Real.exp (-(c₀ / 4 * J ^ 19)) := by
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  obtain ⟨hu, hn⟩ := shift_inv H hH d (δ := (J ^ 10)⁻¹) (by positivity) hd
  rw [inv_inv] at hn
  have hZr : OrbHasRange 1 (H - orbDiag d) := by
    intro u v h
    have h' : 1 < supDist u.1 v.1 := by exact_mod_cast h
    have huv : u ≠ v := by
      intro e
      rw [e, QD.Lib.Walk.supDist_self] at h'
      exact absurd h' (by omega)
    rw [block_sub_orbDiag H d huv]
    exact hr u v h'
  have hoff : ∀ u v : Λ, u ≠ v → matOpNorm (block (H - orbDiag d) u v) ≤ J := by
    intro u v huv
    rw [block_sub_orbDiag H d huv]
    exact hb u v
  have h := hexp Λ M (H - orbDiag d) J (J ^ 10) hu hZr hJ0.le hoff hn x y
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity))
  rw [neg_div, neg_le_neg_iff, le_div_iff₀ (by positivity)]
  have h11 : (1 : ℝ) ≤ J ^ 11 := one_le_pow₀ hJ
  have h1 : J ^ 19 * (1 + J * J ^ 10) ≤ 4 * (supDist x.1 y.1 : ℝ) := by
    have h2 : J ^ 19 * (1 + J * J ^ 10) ≤ J ^ 19 * (2 * J ^ 11) :=
      mul_le_mul_of_nonneg_left (by rw [show J * J ^ 10 = J ^ 11 by ring]; linarith) (by positivity)
    have h3 : J ^ 19 * (2 * J ^ 11) = 2 * J ^ 30 := by ring
    linarith
  have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c₀ / 4 by positivity)
  linear_combination h4

/-! ### The facts on one cube -/

/-- The diagonal shift `z + τ diag(S g)` of (5.1). -/
noncomputable def shiftD (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) : Λ → ℂ :=
  fun x => z + ((1 - s : ℝ) : ℂ) * (cplx S *ᵥ g) x

lemma shiftedArg_eq_sub (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) :
    shiftedArg H S s z g = H - orbDiag (shiftD S s z g) := by
  have : (orbDiag (shiftD S s z g) : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) =
      z • (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) + ((1 - s : ℝ) : ℂ) • orbDiag (cplx S *ᵥ g) := by
    ext p q
    rcases eq_or_ne p q with rfl | h
    · simp [shiftD, orbDiag]
    · simp [orbDiag, h]
  rw [this, shiftedArg, sub_sub]

lemma cplx_mulVec_im (S : Matrix Λ Λ ℝ) (g : Λ → ℂ) (x : Λ) :
    ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
  simp [cplx, Matrix.mulVec, dotProduct, Complex.im_sum]

lemma shiftD_im (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ) (g : Λ → ℂ) (x : Λ) :
    (shiftD S s z g x).im = z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
  simp only [shiftD, Complex.add_im, Complex.im_ofReal_mul, cplx_mulVec_im]

lemma twoRes_conjTranspose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    twoRes G Gᴴ x y = (blockSq G x y : ℂ) := by
  simp only [twoRes, blockSq, Matrix.conjTranspose_apply, Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

/-- The lower bound `Im g ≥ η / ‖G⁻¹‖²` from one order of the Ward identity. -/
lemma im_lower (hM : 1 ≤ M) (G A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hGA : G * A = 1) {η K : ℝ} (hη : 0 ≤ η)
    (hK : 0 < K) (hA : ‖A‖ ≤ K) (w : Λ → ℝ) (hw : ∀ y, η ≤ w y) (x : Λ) :
    η / K ^ 2 ≤ ∑ y, blockSq G x y * w y := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have h1 : (K ^ 2)⁻¹ ≤ ∑ y, blockSq G x y := by
    have h2 : ∀ a : Fin M, (K ^ 2)⁻¹ ≤ ∑ y : Λ, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2 := by
      intro a
      have h3 := one_le_row_mul_norm G A hGA (x, a)
      rw [Fintype.sum_prod_type] at h3
      rw [inv_le_iff_one_le_mul₀ (by positivity)]
      exact h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have h4 : ∑ y, blockSq G x y = (M : ℝ)⁻¹ * ∑ a : Fin M, ∑ y : Λ, ∑ b : Fin M, ‖G (x, a) (y, b)‖ ^ 2 := by
      simp only [blockSq]
      rw [← Finset.mul_sum, Finset.sum_comm]
    rw [h4, le_inv_mul_iff₀ hM0]
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun a _ => h2 a)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc η / K ^ 2 = (K ^ 2)⁻¹ * η := by ring
    _ ≤ (∑ y, blockSq G x y) * η := mul_le_mul_of_nonneg_right h1 hη
    _ = ∑ y, blockSq G x y * η := Finset.sum_mul _ _ _
    _ ≤ ∑ y, blockSq G x y * w y :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hw y) (blockSq_nonneg _ _ _)

/-- What Step 1 gives on one cube, with `τ = J⁻²`, `η = J⁻¹⁰` and `w = η + τ S Im g`. -/
structure CubeFacts (J η τ : ℝ) (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (S : Matrix Λ Λ ℝ) (s : ℝ) (z : ℂ)
    (g : Λ → ℂ) : Prop where
  unit : IsUnit (shiftedArg H S s z g)
  normG : ‖shiftedResolvent H S s z g‖ ≤ J ^ 10
  normA : ‖shiftedArg H S s z g‖ ≤ 5 * J ^ 8
  normg : ∀ x, ‖g x‖ ≤ J ^ 10
  normD : ∀ x, ‖shiftD S s z g x‖ ≤ 3 + J ^ 8
  imShift : ∀ x, (J ^ 10)⁻¹ ≤ (shiftD S s z g x).im
  imLower : ∀ x, (25 * J ^ 26)⁻¹ ≤ (g x).im
  dLe : ∀ x, τ * (S *ᵥ fun y => (g y).im) x ≤ J ^ 8
  dNonneg : ∀ x, 0 ≤ τ * (S *ᵥ fun y => (g y).im) x
  ward₁ : ∀ x, ∑ y, blockSq (shiftedResolvent H S s z g) x y * (η + τ * (S *ᵥ fun y' => (g y').im) y) = (g x).im
  ward₂ : ∀ x, ∑ y, blockSq (shiftedResolvent H S s z g) y x * (η + τ * (S *ᵥ fun y' => (g y').im) y) = (g x).im

lemma cubeFacts (hW : QD.M1Ward.Stmt) {J : ℝ} (hJ : 1 ≤ J) {cstar : ℝ} (hc0 : 0 < cstar) (hc1 : cstar ≤ 1 / 12)
    (hbox : Nonempty Λ → IsBox Λ) (c : Cond) (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (hM : 1 ≤ M)
    (H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (hH : H.IsHermitian) (hHn : ‖H‖ ≤ J) {s : ℝ} (hs : 1 - s = (J ^ 2)⁻¹)
    {z : ℂ} (hzim : z.im = (J ^ 10)⁻¹) (hz : ‖z‖ ≤ 3) (g : Λ → ℂ)
    (hg : IsUpperSolution H (walkMatrix c Λ) s z g) :
    CubeFacts J ((J ^ 10)⁻¹) ((J ^ 2)⁻¹) H (walkMatrix c Λ) s z g := by
  obtain ⟨_, hsolv, hpos⟩ := hg
  have hJ0 : 0 < J := lt_of_lt_of_le one_pos hJ
  have hc' : ∀ x j, 0 ≤ c x j := fun x j => hc0.le.trans (hc x j)
  have hS0 : ∀ x y, 0 ≤ walkMatrix c Λ x y := QD.Lib.Walk.walkMatrix_nonneg hc' hdeg
  have hS1 : ∀ x, ∑ y, walkMatrix c Λ x y = 1 := QD.Lib.Walk.walkMatrix_row_sum
  set S := walkMatrix c Λ with hSdef
  have hτ : (0 : ℝ) < (J ^ 2)⁻¹ := by positivity
  have hSim0 : ∀ x, 0 ≤ (S *ᵥ fun y => (g y).im) x := fun x =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hS0 x y) (hpos y)
  have hd0 : ∀ x, 0 ≤ (J ^ 2)⁻¹ * (S *ᵥ fun y => (g y).im) x := fun x => mul_nonneg hτ.le (hSim0 x)
  have himS : ∀ x, (J ^ 10)⁻¹ ≤ (shiftD S s z g x).im := by
    intro x
    rw [shiftD_im, hzim, hs]
    have := hd0 x
    linarith
  have hGn : ‖shiftedResolvent H S s z g‖ ≤ J ^ 10 := by
    have := (shift_inv H hH (shiftD S s z g) (δ := (J ^ 10)⁻¹) (by positivity) himS).2
    rwa [inv_inv, ← shiftedArg_eq_sub] at this
  have hgn : ∀ x, ‖g x‖ ≤ J ^ 10 := fun x => by
    rw [hsolv.2 x]
    exact (QD.Lib.SiteBounds.norm_siteTrace_le _ x).trans hGn
  have hSg : ∀ x, ‖(cplx S *ᵥ g) x‖ ≤ J ^ 10 := by
    intro x
    refine (norm_sum_le _ _).trans ?_
    have h1 : ∀ y ∈ Finset.univ, ‖cplx S x y * g y‖ ≤ S x y * J ^ 10 := by
      intro y _
      have : ‖cplx S x y‖ = S x y := by
        simp [cplx, abs_of_nonneg (hS0 x y)]
      rw [norm_mul, this]
      exact mul_le_mul_of_nonneg_left (hgn y) (hS0 x y)
    refine (Finset.sum_le_sum h1).trans_eq ?_
    rw [← Finset.sum_mul, hS1, one_mul]
  have h8 : (J ^ 2)⁻¹ * J ^ 10 = J ^ 8 := by
    rw [show J ^ 10 = J ^ 2 * J ^ 8 by ring, inv_mul_cancel_left₀ (by positivity)]
  have hdle : ∀ x, (J ^ 2)⁻¹ * (S *ᵥ fun y => (g y).im) x ≤ J ^ 8 := by
    intro x
    rw [← cplx_mulVec_im, ← h8]
    exact mul_le_mul_of_nonneg_left (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hSg x)) hτ.le
  have h1 : ∀ x, ‖shiftD S s z g x‖ ≤ 3 + J ^ 8 := by
    intro x
    refine (norm_add_le _ _).trans (add_le_add hz ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by rw [hs]; exact hτ.le), hs, ← h8]
    exact mul_le_mul_of_nonneg_left (hSg x) hτ.le
  have hAn : ‖shiftedArg H S s z g‖ ≤ 5 * J ^ 8 := by
    rw [shiftedArg_eq_sub]
    refine (norm_sub_le _ _).trans ((add_le_add hHn
      (QD.Lib.OrbSiteFacts.norm_orbDiag_le (by positivity) h1)).trans ?_)
    have h2 : J ≤ J ^ 8 := le_self_pow₀ hJ (by norm_num)
    have h3 : (1 : ℝ) ≤ J ^ 8 := one_le_pow₀ hJ
    linarith
  have hwpos : ∀ x, 0 < z.im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
    intro x
    rw [← shiftD_im]
    exact lt_of_lt_of_le (by positivity) (himS x)
  have hward := fun x : Λ => hW cstar hc0 hc1 Λ (hbox ⟨x⟩) c hc hdeg M hM H hH s
    (by
      have h1 : (J ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hJ)
      linarith)
    (by linarith) z (by rw [hzim]; positivity) g hsolv hwpos
  have hward₁ : ∀ x, ∑ y, blockSq (shiftedResolvent H S s z g) x y *
      ((J ^ 10)⁻¹ + (J ^ 2)⁻¹ * (S *ᵥ fun y' => (g y').im) y) = (g x).im := by
    intro x
    have h := (hward x).2.2.2.1 x
    simp only [← hSdef, twoRes_conjTranspose, hzim, hs] at h
    exact_mod_cast h.symm
  have hward₂ : ∀ x, ∑ y, blockSq (shiftedResolvent H S s z g) y x *
      ((J ^ 10)⁻¹ + (J ^ 2)⁻¹ * (S *ᵥ fun y' => (g y').im) y) = (g x).im := by
    intro x
    have h := (hward x).2.2.2.2 x
    simp only [← hSdef, twoRes_conjTranspose, hzim, hs] at h
    exact_mod_cast h.symm
  have hlow : ∀ x, (25 * J ^ 26)⁻¹ ≤ (g x).im := by
    intro x
    have hGA : shiftedResolvent H S s z g * shiftedArg H S s z g = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hsolv.1)
    have h := im_lower hM _ _ hGA (η := (J ^ 10)⁻¹) (K := 5 * J ^ 8) (by positivity) (by positivity) hAn _
      (fun y => le_add_of_nonneg_right (hd0 y)) x
    rw [hward₁ x] at h
    refine le_trans (le_of_eq ?_) h
    rw [show 25 * J ^ 26 = J ^ 10 * (5 * J ^ 8) ^ 2 by ring, mul_inv, div_eq_mul_inv]
  exact ⟨hsolv.1, hGn, hAn, hgn, h1, himS, hlow, hdle, hd0, hward₁, hward₂⟩

end QD.M2Agreement
