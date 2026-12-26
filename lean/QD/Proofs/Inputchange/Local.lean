module

public import QD.Proofs.Inputchange.Conj
public import QD.Lib.BlockNorm
public import QD.Lib.MatrixBasics

/-!
# Proposition 12.3: localization at a root ("both indices of each centered derivative lie
within `CJ⁸` of the site or bond up to an entrywise error")

A matrix `Y` is *localized at the root `o`* with constant `K` when `‖D_o Y D_o‖ ≤ K` for the weight `D_o = diag(e^{κ|x-o|_∞})`
(`OLoc` on the orbital space, `SLoc` on the sites). Then `‖Y_{xy}‖ ≤ K e^{-κ(|x-o| + |y-o|)}` (`OLoc.block_le`,
`SLoc.entry_le`): every entry with an index at distance `≥ D` from the root is at most `K e^{-κD}`. This replaces the paper's
band approximations: no factor of the volume enters the constants.

Products with *decaying* matrices (`‖D_o Z D_o⁻¹‖ ≤ L` or `‖D_o⁻¹ Z D_o‖ ≤ L`, as for the resolvents by `Conj.lean`) keep the
localization (`OLoc.mul_left`, `OLoc.mul_right`, likewise for `SLoc`), and so does the two-resolvent matrix with one localized
factor (`SLoc.twoRes_left`, `SLoc.twoRes_right`). `ConjData.norm_owt'_conj_inv_le` is the conjugation of the resolvent in the
other direction (from the adjoint).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.Inputchange

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An orbital matrix localized at the root `o`: `‖D̃_o Y D̃_o‖ ≤ K`. -/
def OLoc (κ : ℝ) (o : Λ) (K : ℝ) (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : Prop :=
  ‖owt M κ o * Y * owt M κ o‖ ≤ K

/-- A site matrix localized at the root `o`: `‖D_o Y D_o‖ ≤ K`. -/
def SLoc (κ : ℝ) (o : Λ) (K : ℝ) (Y : Matrix Λ Λ ℂ) : Prop :=
  ‖wt κ o * Y * wt κ o‖ ≤ K

lemma oLoc_iff {κ : ℝ} {o : Λ} {K : ℝ} {Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} :
    OLoc κ o K Y ↔ ‖owt M κ o * Y * owt M κ o‖ ≤ K := by
  rw [OLoc]

lemma sLoc_iff {κ : ℝ} {o : Λ} {K : ℝ} {Y : Matrix Λ Λ ℂ} : SLoc κ o K Y ↔ ‖wt κ o * Y * wt κ o‖ ≤ K := by
  rw [SLoc]

section Orbital

variable {κ : ℝ} {o : Λ} {K L : ℝ} {Y Y' Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ}

lemma OLoc.mono (h : OLoc κ o K Y) (hKL : K ≤ L) : OLoc κ o L Y :=
  le_trans h hKL

lemma OLoc.sub (h : OLoc κ o K Y) (h' : OLoc κ o L Y') : OLoc κ o (K + L) (Y - Y') := by
  unfold OLoc at *
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact (norm_sub_le _ _).trans (add_le_add h h')

lemma OLoc.smul (h : OLoc κ o K Y) (c : ℂ) : OLoc κ o (‖c‖ * K) (c • Y) := by
  unfold OLoc at *
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

/-- A localized matrix times a decaying one on the right. -/
lemma OLoc.mul_right (h : OLoc κ o K Y) (hZ : ‖owt' M κ o * Z * owt M κ o‖ ≤ L) : OLoc κ o (K * L) (Y * Z) := by
  unfold OLoc at *
  have e : owt M κ o * (Y * Z) * owt M κ o = (owt M κ o * Y * owt M κ o) * (owt' M κ o * Z * owt M κ o) := by
    rw [show owt M κ o * Y * owt M κ o * (owt' M κ o * Z * owt M κ o) =
        owt M κ o * Y * (owt M κ o * owt' M κ o) * Z * owt M κ o by simp only [Matrix.mul_assoc],
      owt_mul_owt', Matrix.mul_one, Matrix.mul_assoc (owt M κ o) Y Z]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul h hZ (norm_nonneg _) ((norm_nonneg _).trans h))

/-- A decaying matrix times a localized one on the left. -/
lemma OLoc.mul_left (h : OLoc κ o K Y) (hZ : ‖owt M κ o * Z * owt' M κ o‖ ≤ L) : OLoc κ o (L * K) (Z * Y) := by
  unfold OLoc at *
  have e : owt M κ o * (Z * Y) * owt M κ o = (owt M κ o * Z * owt' M κ o) * (owt M κ o * Y * owt M κ o) := by
    rw [show owt M κ o * Z * owt' M κ o * (owt M κ o * Y * owt M κ o) =
        owt M κ o * Z * (owt' M κ o * owt M κ o) * Y * owt M κ o by simp only [Matrix.mul_assoc],
      owt'_mul_owt, Matrix.mul_one, Matrix.mul_assoc (owt M κ o) Z Y]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul hZ h (norm_nonneg _) ((norm_nonneg _).trans hZ))

lemma owt_block (κ : ℝ) (o : Λ) (Y : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) :
    block (owt M κ o * Y * owt M κ o) x y =
      ((Real.exp (κ * supDist x.1 o.1) * Real.exp (κ * supDist y.1 o.1) : ℝ) : ℂ) • block Y x y := by
  ext a b
  simp only [block, owt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

/-- **The blocks of a localized matrix**: `‖Y_{xy}‖ ≤ K e^{-κ(|x-o| + |y-o|)}`. -/
lemma OLoc.block_le (h : OLoc κ o K Y) (x y : Λ) :
    ‖block Y x y‖ ≤ K * Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) := by
  have hb := (QD.Lib.norm_block_le _ x y).trans h
  rw [owt_block, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), ← Real.exp_add] at hb
  have e : Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) * Real.exp (κ * supDist x.1 o.1 + κ * supDist y.1 o.1)
      = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ‖block Y x y‖ = Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) *
        (Real.exp (κ * supDist x.1 o.1 + κ * supDist y.1 o.1) * ‖block Y x y‖) := by rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) * K :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := mul_comm _ _

end Orbital

section Site

variable {κ : ℝ} {o : Λ} {K L : ℝ} {Y Y' Z : Matrix Λ Λ ℂ}

lemma SLoc.mono (h : SLoc κ o K Y) (hKL : K ≤ L) : SLoc κ o L Y :=
  le_trans h hKL

lemma SLoc.add (h : SLoc κ o K Y) (h' : SLoc κ o L Y') : SLoc κ o (K + L) (Y + Y') := by
  unfold SLoc at *
  rw [Matrix.mul_add, Matrix.add_mul]
  exact (norm_add_le _ _).trans (add_le_add h h')

lemma SLoc.sub (h : SLoc κ o K Y) (h' : SLoc κ o L Y') : SLoc κ o (K + L) (Y - Y') := by
  unfold SLoc at *
  rw [Matrix.mul_sub, Matrix.sub_mul]
  exact (norm_sub_le _ _).trans (add_le_add h h')

lemma SLoc.smul (h : SLoc κ o K Y) (c : ℂ) : SLoc κ o (‖c‖ * K) (c • Y) := by
  unfold SLoc at *
  rw [Matrix.mul_smul, Matrix.smul_mul, norm_smul]
  exact mul_le_mul_of_nonneg_left h (norm_nonneg _)

lemma SLoc.transpose (h : SLoc κ o K Y) : SLoc κ o K Yᵀ := by
  unfold SLoc at *
  have e : (wt κ o * Y * wt κ o)ᵀ = wt κ o * Yᵀ * wt κ o := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, wt_eq, Matrix.diagonal_transpose, Matrix.mul_assoc]
  rw [← e]
  exact (QD.Lib.MatrixBasics.norm_transpose_le_self _).trans h

/-- A localized matrix times a decaying one on the right. -/
lemma SLoc.mul_right (h : SLoc κ o K Y) (hZ : ‖wt' κ o * Z * wt κ o‖ ≤ L) : SLoc κ o (K * L) (Y * Z) := by
  unfold SLoc at *
  have e : wt κ o * (Y * Z) * wt κ o = (wt κ o * Y * wt κ o) * (wt' κ o * Z * wt κ o) := by
    rw [show wt κ o * Y * wt κ o * (wt' κ o * Z * wt κ o) =
        wt κ o * Y * (wt κ o * wt' κ o) * Z * wt κ o by simp only [Matrix.mul_assoc],
      wt_mul_wt', Matrix.mul_one, Matrix.mul_assoc (wt κ o) Y Z]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul h hZ (norm_nonneg _) ((norm_nonneg _).trans h))

/-- A decaying matrix times a localized one on the left. -/
lemma SLoc.mul_left (h : SLoc κ o K Y) (hZ : ‖wt κ o * Z * wt' κ o‖ ≤ L) : SLoc κ o (L * K) (Z * Y) := by
  unfold SLoc at *
  have e : wt κ o * (Z * Y) * wt κ o = (wt κ o * Z * wt' κ o) * (wt κ o * Y * wt κ o) := by
    rw [show wt κ o * Z * wt' κ o * (wt κ o * Y * wt κ o) =
        wt κ o * Z * (wt' κ o * wt κ o) * Y * wt κ o by simp only [Matrix.mul_assoc],
      wt'_mul_wt, Matrix.mul_one, Matrix.mul_assoc (wt κ o) Z Y]
  rw [e]
  exact (norm_mul_le _ _).trans (mul_le_mul hZ h (norm_nonneg _) ((norm_nonneg _).trans hZ))

/-- **The entries of a localized matrix**: `|Y_{xy}| ≤ K e^{-κ(|x-o| + |y-o|)}`. -/
lemma SLoc.entry_le (h : SLoc κ o K Y) (x y : Λ) :
    ‖Y x y‖ ≤ K * Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) := by
  have hb := (QD.Lib.Walk.norm_entry_le_norm _ x y).trans h
  have e1 : (wt κ o * Y * wt κ o) x y =
      ((Real.exp (κ * supDist x.1 o.1 + κ * supDist y.1 o.1) : ℝ) : ℂ) * Y x y := by
    rw [wt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Real.exp_add, Complex.ofReal_mul]
    ring
  rw [e1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  have e : Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) * Real.exp (κ * supDist x.1 o.1 + κ * supDist y.1 o.1)
      = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  calc ‖Y x y‖ = Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) *
        (Real.exp (κ * supDist x.1 o.1 + κ * supDist y.1 o.1) * ‖Y x y‖) := by rw [← mul_assoc, e, one_mul]
    _ ≤ Real.exp (-(κ * supDist x.1 o.1 + κ * supDist y.1 o.1)) * K :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := mul_comm _ _

end Site

/-- Weighting both indices of `𝒳(A, B)` weights both indices of `A`. -/
lemma wt_twoRes_wt (κ : ℝ) (o : Λ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    wt κ o * twoRes A B * wt κ o = twoRes (owt M κ o * A * owt M κ o) B := by
  ext x y
  rw [wt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change _ * ((M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, A (x, a) (y, b) * B (y, b) (x, a)) * _ =
    (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, (owt M κ o * A * owt M κ o) (x, a) (y, b) * B (y, b) (x, a)
  simp only [owt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- Weighting both indices of `𝒳(A, B)` weights both indices of `B`. -/
lemma wt_twoRes_wt_right (κ : ℝ) (o : Λ) (A B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    wt κ o * twoRes A B * wt κ o = twoRes A (owt M κ o * B * owt M κ o) := by
  ext x y
  rw [wt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul]
  change _ * ((M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, A (x, a) (y, b) * B (y, b) (x, a)) * _ =
    (M : ℂ)⁻¹ * ∑ a : Fin M, ∑ b : Fin M, A (x, a) (y, b) * (owt M κ o * B * owt M κ o) (y, b) (x, a)
  simp only [owt_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

/-- `𝒳(A, B)` is localized when `A` is. -/
lemma SLoc.twoRes_left (hM : 0 < M) {κ : ℝ} {o : Λ} {K : ℝ} {A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : OLoc κ o K A)
    (B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : SLoc κ o (K * ‖B‖) (twoRes A B) := by
  unfold SLoc
  rw [wt_twoRes_wt]
  exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))

/-- `𝒳(A, B)` is localized when `B` is. -/
lemma SLoc.twoRes_right (hM : 0 < M) {κ : ℝ} {o : Λ} {K : ℝ} {B : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : OLoc κ o K B)
    (A : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : SLoc κ o (‖A‖ * K) (twoRes A B) := by
  unfold SLoc
  rw [wt_twoRes_wt_right]
  exact (QD.Lib.Approx.norm_twoRes_le_mul hM _ _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))

lemma offPart_conjTranspose (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : offPart Zᴴ = (offPart Z)ᴴ := by
  ext p q
  rw [Matrix.conjTranspose_apply, offPart_apply, offPart_apply, Matrix.conjTranspose_apply]
  by_cases h : p.1 = q.1
  · simp [h]
  · simp [h, Ne.symm h]

lemma isRangeOne_conjTranspose {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (h : IsRangeOne Z) : IsRangeOne Zᴴ := by
  intro x y hxy hb
  have hb' : ¬ IsNNBond y.1 x.1 := by
    intro h'
    apply hb
    unfold IsNNBond at *
    rw [← h']
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Int.natAbs_neg, neg_sub]
  have h0 := h y x (Ne.symm hxy) hb'
  ext a b
  have := congrFun (congrFun h0 b) a
  simp only [block, Matrix.zero_apply] at this
  simp [block, Matrix.conjTranspose_apply, this]

/-- **The conjugation of the resolvent in the other direction**: `‖D̃_o⁻¹ Z⁻¹ D̃_o‖ ≤ 2b₂`. -/
lemma ConjData.norm_owt'_conj_inv_le {Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {κ b₁ b₂ : ℝ} (h : ConjData Z κ b₁ b₂)
    (o : Λ) : ‖owt' M κ o * Z⁻¹ * owt M κ o‖ ≤ 2 * b₂ := by
  have hu : IsUnit Zᴴ := (Matrix.isUnit_iff_isUnit_det _).2 (by
    rw [Matrix.det_conjTranspose]
    exact ((Matrix.isUnit_iff_isUnit_det _).1 h.unit).star)
  have hoff : ‖offPart Zᴴ‖ ≤ b₁ := by rw [offPart_conjTranspose, Matrix.l2_opNorm_conjTranspose]; exact h.off
  have hinv : ‖(Zᴴ)⁻¹‖ ≤ b₂ := by rw [← Matrix.conjTranspose_nonsing_inv, Matrix.l2_opNorm_conjTranspose]; exact h.inv
  have h2 := norm_owt_conj_inv_le (isRangeOne_conjTranspose h.range) hu h.κ0 h.κ1 h.b₂0 hoff hinv h.small o
  have hh : ∀ w : ℝ → ℝ, (Matrix.diagonal fun p : Λ × Fin M => ((w (supDist p.1.1 o.1) : ℝ) : ℂ))ᴴ =
      Matrix.diagonal fun p : Λ × Fin M => ((w (supDist p.1.1 o.1) : ℝ) : ℂ) := by
    intro w
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext p
    simp
  have e : (owt' M κ o * Z⁻¹ * owt M κ o)ᴴ = owt M κ o * (Zᴴ)⁻¹ * owt' M κ o := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, owt_eq, owt'_eq,
      hh (fun d => Real.exp (κ * d)), hh (fun d => Real.exp (-(κ * d))), Matrix.mul_assoc]
  rw [← Matrix.l2_opNorm_conjTranspose, e]
  exact h2

end QD.Inputchange
