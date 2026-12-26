module

public import QD.Lib.M9RemovalBlocks
public import QD.Lib.WardIdentity
public import QD.Lib.MatImPart
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Library: Step 1 of removing a correction, by the Ward identities (proof of Lemma 14.17)

For an invertible `A` with `A - A^* = -2i diag(d)`, `d ≥ δ > 0`, the Ward identity gives `δ G^*G ≤ Im G` and `δ GG^* ≤ Im G`
(`G = A⁻¹`), hence the column and row bounds `‖G J_y‖², ‖J_y^* G‖² ≤ ‖G_{yy}‖/δ`.

**Step 1.** `G⁰ = A₀⁻¹` with `A₀ - A₀^* = -2ic`, `‖G⁰_{xy}‖ ≤ κ`; `G' = A'⁻¹` with Ward weight at least `δ`; `Υ = A₀ - A'`,
`‖Υ‖ ≤ υ`. Then `G' - G⁰ = G⁰ΥG' = G'ΥG⁰`, the rows and columns of `G⁰` are at most `R₀ = √(κ/c)`, those of `G'` at most
`r = √(2κ/δ) + R₀υ/δ` (the quadratic inequality), and `‖G'_{xy}‖ ≤ κ + R₀υr`.

**Reverse comparison.** `Im G⁰ = c G⁰^*G⁰` and `G⁰ = (1 - G⁰Υ)G'` give `Im G' ⪰ δ/(c(1 + ‖G⁰‖υ)²) Im G⁰`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.Lib.M9RemovalWard

open QD.Lib.M9RemovalBlocks

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {M : ℕ}

omit [DecidableEq σ] in
/-- Conjugation is monotone in the Loewner order. -/
lemma conj_le_conj {m : Type*} [Fintype m] {X Y : Matrix (σ × Fin M) (σ × Fin M) ℂ} (h : X ≤ Y)
    (B : Matrix (σ × Fin M) m ℂ) : Bᴴ * X * B ≤ Bᴴ * Y * B := by
  rw [Matrix.le_iff] at h ⊢
  have := h.conjTranspose_mul_mul_same B
  rwa [Matrix.mul_sub, Matrix.sub_mul] at this

/-- The Ward identity in the Loewner order: `δ G^*G ≤ Im G` and `δ GG^* ≤ Im G` when `A - A^* = -2i diag(d)` with `d ≥ δ`. -/
lemma ward_le {A : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hA : IsUnit A) {d : σ → ℝ} {δ : ℝ} (hd : ∀ x, δ ≤ d x)
    (hAd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ))) :
    (δ : ℂ) • (A⁻¹ᴴ * A⁻¹) ≤ matImPart A⁻¹ ∧ (δ : ℂ) • (A⁻¹ * A⁻¹ᴴ) ≤ matImPart A⁻¹ := by
  obtain ⟨w1, w2⟩ := QD.Lib.ward_matrix A d hA hAd
  set D : Matrix (σ × Fin M) (σ × Fin M) ℂ := Matrix.diagonal fun p => (((d p.1 - δ : ℝ)) : ℂ) with hD
  have hDpsd : D.PosSemidef := by
    rw [hD, Matrix.posSemidef_diagonal_iff]
    intro p
    exact Complex.zero_le_real.2 (sub_nonneg.2 (hd p.1))
  have e : orbDiag (fun x => ((d x : ℝ) : ℂ)) = D + (δ : ℂ) • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) := by
    ext p q
    rcases eq_or_ne p q with rfl | h
    · simp [orbDiag, hD]
    · simp [orbDiag, hD, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  constructor
  · rw [Matrix.le_iff, w1, e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      add_sub_cancel_right]
    exact hDpsd.conjTranspose_mul_mul_same _
  · rw [Matrix.le_iff, w2, e, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      add_sub_cancel_right]
    have := hDpsd.mul_mul_conjTranspose_same A⁻¹
    exact this

/-- `‖Z J_y‖² = ‖J_y^* Z^*Z J_y‖`. -/
lemma norm_mul_fib_sq (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (y : σ) :
    ‖Z * fib M y‖ ^ 2 = ‖(fib M y)ᴴ * (Zᴴ * Z) * fib M y‖ := by
  rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- `‖J_y^* Z‖² = ‖J_y^* ZZ^* J_y‖`. -/
lemma norm_fib_mul_sq (Z : Matrix (σ × Fin M) (σ × Fin M) ℂ) (y : σ) :
    ‖(fib M y)ᴴ * Z‖ ^ 2 = ‖(fib M y)ᴴ * (Z * Zᴴ) * fib M y‖ := by
  rw [← Matrix.l2_opNorm_conjTranspose, sq, ← Matrix.l2_opNorm_conjTranspose_mul_self, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]

/-- From `δ X ≤ Im G` with `X = B^*B ≥ 0`: `δ ‖J_y^* X J_y‖ ≤ ‖G_{yy}‖`. -/
lemma norm_compress_le {G X : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hX : X.PosSemidef) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : (δ : ℂ) • X ≤ matImPart G) (y : σ) : δ * ‖(fib M y)ᴴ * X * fib M y‖ ≤ ‖block G y y‖ := by
  have h1 := conj_le_conj h (fib M y)
  rw [Matrix.mul_smul, Matrix.smul_mul, ← block_eq (matImPart G) y y, QD.Lib.DiagonalForms.block_matImPart] at h1
  have h0 : (0 : Matrix (Fin M) (Fin M) ℂ) ≤ (δ : ℂ) • ((fib M y)ᴴ * X * fib M y) := by
    rw [Matrix.le_iff, sub_zero]
    exact (hX.conjTranspose_mul_mul_same _).smul (Complex.zero_le_real.2 hδ)
  have h2 := CStarAlgebra.norm_le_norm_of_le_of_nonneg h1 h0
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hδ] at h2
  exact h2.trans (QD.Lib.MatImPart.norm_matImPart_le _)

/-- **The column and row bounds from the Ward identity**: `δ‖G J_y‖² ≤ ‖G_{yy}‖` and `δ‖J_y^* G‖² ≤ ‖G_{yy}‖`. -/
lemma ward_rows {A : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hA : IsUnit A) {d : σ → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hd : ∀ x, δ ≤ d x) (hAd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ))) (y : σ) :
    δ * ‖A⁻¹ * fib M y‖ ^ 2 ≤ ‖block A⁻¹ y y‖ ∧ δ * ‖(fib M y)ᴴ * A⁻¹‖ ^ 2 ≤ ‖block A⁻¹ y y‖ := by
  obtain ⟨h1, h2⟩ := ward_le hA hd hAd
  refine ⟨?_, ?_⟩
  · rw [norm_mul_fib_sq]
    exact norm_compress_le (Matrix.posSemidef_conjTranspose_mul_self _) hδ h1 y
  · rw [norm_fib_mul_sq]
    have hX : (A⁻¹ * A⁻¹ᴴ).PosSemidef := by
      have := Matrix.posSemidef_conjTranspose_mul_self A⁻¹ᴴ
      rwa [Matrix.conjTranspose_conjTranspose] at this
    exact norm_compress_le hX hδ h2 y

/-- The quadratic inequality: `t ≥ 0`, `t² ≤ a + bt` with `a, b ≥ 0` give `t ≤ √(2a) + b`. -/
lemma le_of_sq_le_add {t a b : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : t ^ 2 ≤ a + b * t) :
    t ≤ √(2 * a) + b := by
  have h1 : t ^ 2 ≤ 2 * a + b ^ 2 := by nlinarith [sq_nonneg (t - b)]
  have h2 : √(2 * a) ^ 2 = 2 * a := Real.sq_sqrt (by linarith)
  have h3 : 0 ≤ √(2 * a) := Real.sqrt_nonneg _
  nlinarith [sq_nonneg (t - √(2 * a) - b)]

/-- `B - A = A⁻¹`-difference: `B⁻¹ - A⁻¹ = A⁻¹ (A - B) B⁻¹` for invertible `A`, `B`. -/
lemma inv_sub_inv_eq {A B : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hA : IsUnit A) (hB : IsUnit B) :
    B⁻¹ - A⁻¹ = A⁻¹ * (A - B) * B⁻¹ := by
  have uA := (Matrix.isUnit_iff_isUnit_det _).1 hA
  have uB := (Matrix.isUnit_iff_isUnit_det _).1 hB
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ uA, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ uB, Matrix.mul_one]

/-- A block of a triple product: `‖J_x^* X Υ Y J_y‖ ≤ ‖J_x^* X‖ ‖Υ‖ ‖Y J_y‖`. -/
lemma norm_block_mul_mul_le (X Υ Y : Matrix (σ × Fin M) (σ × Fin M) ℂ) (x y : σ) :
    ‖block (X * Υ * Y) x y‖ ≤ ‖(fib M x)ᴴ * X‖ * ‖Υ‖ * ‖Y * fib M y‖ := by
  rw [block_eq]
  have e : (fib M x)ᴴ * (X * Υ * Y) * fib M y = (fib M x)ᴴ * X * Υ * (Y * fib M y) := by
    simp only [Matrix.mul_assoc]
  rw [e]
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _))

omit [Fintype σ] in
/-- The anti-Hermitian part of `H - z` for a Hermitian `H`. -/
lemma sub_conj_of_hermitian {H : Matrix (σ × Fin M) (σ × Fin M) ℂ} (hH : H.IsHermitian) (z : ℂ) :
    (H - z • 1) - (H - z • 1)ᴴ = (-(2 * Complex.I)) • orbDiag (fun _ : σ => ((z.im : ℝ) : ℂ)) := by
  have e : (orbDiag (fun _ : σ => ((z.im : ℝ) : ℂ)) : Matrix (σ × Fin M) (σ × Fin M) ℂ) =
      ((z.im : ℝ) : ℂ) • 1 := by
    ext p q
    rcases eq_or_ne p q with rfl | h
    · simp [orbDiag]
    · simp [orbDiag, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  rw [e, Matrix.conjTranspose_sub, hH.eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_smul]
  have ez : z - star z = (-(2 * Complex.I)) * ((z.im : ℝ) : ℂ) * (-1) := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [show H - z • (1 : Matrix (σ × Fin M) (σ × Fin M) ℂ) - (H - star z • 1) = -((z - star z) • 1) by
    rw [sub_smul]; abel, ez]
  rw [mul_neg_one, neg_smul, neg_neg]

section Step1

variable {A₀ A' : Matrix (σ × Fin M) (σ × Fin M) ℂ} {c δ κ υ : ℝ} {d : σ → ℝ}

/-- **Step 1, rows and columns of `G'`**: `‖G' J_y‖, ‖J_y^* G'‖ ≤ √(2κ/δ) + √(κ/c) υ/δ` (proof of Lemma 14.17).
-/
lemma step1_rows (hA₀ : IsUnit A₀) (hA' : IsUnit A') (hc : 0 < c) (hδ : 0 < δ) (hκ : 0 ≤ κ) (hυ : 0 ≤ υ)
    (hA₀d : A₀ - A₀ᴴ = (-(2 * Complex.I)) • orbDiag (fun _ : σ => ((c : ℝ) : ℂ)))
    (hd : ∀ x, δ ≤ d x) (hA'd : A' - A'ᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ)))
    (hΥ : ‖A₀ - A'‖ ≤ υ) (hG0 : ∀ x y, ‖block A₀⁻¹ x y‖ ≤ κ) (y : σ) :
    ‖A'⁻¹ * fib M y‖ ≤ √(2 * (κ / δ)) + √(κ / c) * υ / δ ∧
      ‖(fib M y)ᴴ * A'⁻¹‖ ≤ √(2 * (κ / δ)) + √(κ / c) * υ / δ ∧
      ‖A₀⁻¹ * fib M y‖ ≤ √(κ / c) ∧ ‖(fib M y)ᴴ * A₀⁻¹‖ ≤ √(κ / c) := by
  have hR : ∀ t : ℝ, 0 ≤ t → c * t ^ 2 ≤ κ → t ≤ √(κ / c) := fun t ht h =>
    Real.le_sqrt_of_sq_le (by rw [le_div_iff₀ hc]; linarith)
  obtain ⟨w1, w2⟩ := ward_rows hA₀ hc.le (fun _ => le_rfl) hA₀d y
  have r1 : ‖A₀⁻¹ * fib M y‖ ≤ √(κ / c) := hR _ (norm_nonneg _) (w1.trans (hG0 y y))
  have r2 : ‖(fib M y)ᴴ * A₀⁻¹‖ ≤ √(κ / c) := hR _ (norm_nonneg _) (w2.trans (hG0 y y))
  have e1 : A'⁻¹ = A₀⁻¹ + A₀⁻¹ * (A₀ - A') * A'⁻¹ := by rw [← inv_sub_inv_eq hA₀ hA']; abel
  have e3 : A'⁻¹ - A₀⁻¹ = A'⁻¹ * (A₀ - A') * A₀⁻¹ := by
    have h := inv_sub_inv_eq hA' hA₀
    rw [← neg_sub A' A₀, Matrix.mul_neg, Matrix.neg_mul, ← h, neg_sub]
  have e2 : A'⁻¹ = A₀⁻¹ + A'⁻¹ * (A₀ - A') * A₀⁻¹ := by rw [← e3]; abel
  have hb1 : ‖block A'⁻¹ y y‖ ≤ κ + √(κ / c) * υ * ‖A'⁻¹ * fib M y‖ := by
    conv_lhs => rw [e1, block_add]
    refine (norm_add_le _ _).trans (add_le_add (hG0 y y) ((norm_block_mul_mul_le _ _ _ y y).trans ?_))
    exact mul_le_mul_of_nonneg_right (mul_le_mul r2 hΥ (norm_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hb2 : ‖block A'⁻¹ y y‖ ≤ κ + √(κ / c) * υ * ‖(fib M y)ᴴ * A'⁻¹‖ := by
    conv_lhs => rw [e2, block_add]
    refine (norm_add_le _ _).trans (add_le_add (hG0 y y) ((norm_block_mul_mul_le _ _ _ y y).trans ?_))
    have := mul_le_mul (mul_le_mul_of_nonneg_left hΥ (norm_nonneg ((fib M y)ᴴ * A'⁻¹))) r1 (norm_nonneg _)
      (mul_nonneg (norm_nonneg _) hυ)
    linarith
  obtain ⟨v1, v2⟩ := ward_rows hA' hδ.le hd hA'd y
  have hq : ∀ t : ℝ, 0 ≤ t → δ * t ^ 2 ≤ κ + √(κ / c) * υ * t → t ≤ √(2 * (κ / δ)) + √(κ / c) * υ / δ := by
    intro t ht h
    refine le_of_sq_le_add ht (div_nonneg hκ hδ.le) (div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hυ) hδ.le) ?_
    rw [div_mul_eq_mul_div, ← add_div, le_div_iff₀ hδ]
    linarith
  exact ⟨hq _ (norm_nonneg _) (v1.trans hb1), hq _ (norm_nonneg _) (v2.trans hb2), r1, r2⟩

/-- **Step 1, blocks of `G'`**: `‖G'_{xy}‖ ≤ κ + √(κ/c) υ r` with `r = √(2κ/δ) + √(κ/c) υ/δ` (proof of Lemma
14.17). -/
lemma step1_block (hA₀ : IsUnit A₀) (hA' : IsUnit A') (hc : 0 < c) (hδ : 0 < δ) (hκ : 0 ≤ κ) (hυ : 0 ≤ υ)
    (hA₀d : A₀ - A₀ᴴ = (-(2 * Complex.I)) • orbDiag (fun _ : σ => ((c : ℝ) : ℂ)))
    (hd : ∀ x, δ ≤ d x) (hA'd : A' - A'ᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ)))
    (hΥ : ‖A₀ - A'‖ ≤ υ) (hG0 : ∀ x y, ‖block A₀⁻¹ x y‖ ≤ κ) (x y : σ) :
    ‖block A'⁻¹ x y‖ ≤ κ + √(κ / c) * υ * (√(2 * (κ / δ)) + √(κ / c) * υ / δ) := by
  have e1 : A'⁻¹ = A₀⁻¹ + A₀⁻¹ * (A₀ - A') * A'⁻¹ := by rw [← inv_sub_inv_eq hA₀ hA']; abel
  have hy := step1_rows hA₀ hA' hc hδ hκ hυ hA₀d hd hA'd hΥ hG0 y
  have hx := step1_rows hA₀ hA' hc hδ hκ hυ hA₀d hd hA'd hΥ hG0 x
  conv_lhs => rw [e1, block_add]
  refine (norm_add_le _ _).trans (add_le_add (hG0 x y) ((norm_block_mul_mul_le _ _ _ x y).trans ?_))
  exact mul_le_mul (mul_le_mul hx.2.2.2 hΥ (norm_nonneg _) (Real.sqrt_nonneg _)) hy.1 (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) hυ)

end Step1

section Reverse

variable {A₀ A : Matrix (σ × Fin M) (σ × Fin M) ℂ} {c δ g₀ υ : ℝ} {d : σ → ℝ}

omit [Fintype σ] [DecidableEq σ] in
/-- Multiplication by a nonnegative real is monotone in the Loewner order. -/
lemma real_smul_le_smul {X Y : Matrix (σ × Fin M) (σ × Fin M) ℂ} (h : X ≤ Y) {r : ℝ} (hr : 0 ≤ r) :
    (r : ℂ) • X ≤ (r : ℂ) • Y := by
  rw [Matrix.le_iff] at h ⊢
  rw [← smul_sub]
  exact h.smul (Complex.zero_le_real.2 hr)

/-- `T^*T ≤ ‖T‖² ≤ t²` for `‖T‖ ≤ t`. -/
lemma conjTranspose_mul_self_le {T : Matrix (σ × Fin M) (σ × Fin M) ℂ} {t : ℝ} (ht : ‖T‖ ≤ t) :
    Tᴴ * T ≤ ((t ^ 2 : ℝ) : ℂ) • 1 := by
  have h1 := CStarAlgebra.star_mul_le_algebraMap_norm_sq T
  rw [Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ), Matrix.star_eq_conjTranspose] at h1
  refine h1.trans ?_
  rw [Matrix.le_iff, ← sub_smul]
  refine Matrix.PosSemidef.one.smul ?_
  have h := pow_le_pow_left₀ (norm_nonneg T) ht 2
  rw [sub_nonneg]
  exact Complex.real_le_real.2 h

/-- **The reverse Ward comparison** (proof of Lemma 14.17): `Im G ⪰ δ/(c(1 + g₀υ)²) Im G⁰` for `G = A⁻¹` with Ward weight at
least
`δ`, `G⁰ = A₀⁻¹` with `A₀ - A₀^* = -2ic`, `‖G⁰‖ ≤ g₀` and `‖A₀ - A‖ ≤ υ`. -/
lemma reverse_comparison (hA₀ : IsUnit A₀) (hA : IsUnit A) (hc : 0 < c) (hδ : 0 < δ) (hυ : 0 ≤ υ)
    (hg₀ : ‖A₀⁻¹‖ ≤ g₀) (hA₀d : A₀ - A₀ᴴ = (-(2 * Complex.I)) • orbDiag (fun _ : σ => ((c : ℝ) : ℂ)))
    (hd : ∀ x, δ ≤ d x) (hAd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ)))
    (hΥ : ‖A₀ - A‖ ≤ υ) :
    (matImPart A⁻¹ - ((δ / (c * (1 + g₀ * υ) ^ 2) : ℝ) : ℂ) • matImPart A₀⁻¹).PosSemidef := by
  set t := 1 + g₀ * υ with ht
  have hg0 : 0 ≤ g₀ := (norm_nonneg _).trans hg₀
  have ht1 : 1 ≤ t := by nlinarith
  set T := 1 - A₀⁻¹ * (A₀ - A) with hT
  have hTG : A₀⁻¹ = T * A⁻¹ := by
    rw [hT, Matrix.sub_mul, Matrix.one_mul, ← inv_sub_inv_eq hA₀ hA]
    abel
  have hTn : ‖T‖ ≤ t := by
    have h1 : ‖(1 : Matrix (σ × Fin M) (σ × Fin M) ℂ)‖ ≤ 1 := by
      rw [Matrix.cstar_norm_def, map_one]
      exact ContinuousLinearMap.norm_id_le
    refine (norm_sub_le _ _).trans ?_
    have h2 := (Matrix.l2_opNorm_mul A₀⁻¹ (A₀ - A)).trans (mul_le_mul hg₀ hΥ (norm_nonneg _) hg0)
    linarith
  have hw0 : matImPart A₀⁻¹ = (c : ℂ) • (A₀⁻¹ᴴ * A₀⁻¹) := by
    rw [(QD.Lib.ward_matrix A₀ (fun _ => c) hA₀ hA₀d).1]
    have e : (orbDiag (fun _ : σ => ((c : ℝ) : ℂ)) : Matrix (σ × Fin M) (σ × Fin M) ℂ) = (c : ℂ) • 1 := by
      ext p q
      rcases eq_or_ne p q with rfl | h
      · simp [orbDiag]
      · simp [orbDiag, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
    rw [e, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have hwG := (ward_le hA hd hAd).1
  have h1 : A₀⁻¹ᴴ * A₀⁻¹ ≤ ((t ^ 2 : ℝ) : ℂ) • (A⁻¹ᴴ * A⁻¹) := by
    have := conj_le_conj (conjTranspose_mul_self_le hTn) A⁻¹
    rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at this
    convert this using 1
    rw [hTG, Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc]
  have h4 : ((δ / (c * t ^ 2) : ℝ) : ℂ) • matImPart A₀⁻¹ = ((δ / t ^ 2 : ℝ) : ℂ) • (A₀⁻¹ᴴ * A₀⁻¹) := by
    rw [hw0, smul_smul, ← Complex.ofReal_mul]
    congr 2
    field_simp
  have h5 : ((δ / t ^ 2 : ℝ) : ℂ) • (A₀⁻¹ᴴ * A₀⁻¹) ≤ (δ : ℂ) • (A⁻¹ᴴ * A⁻¹) := by
    have := real_smul_le_smul h1 (div_nonneg hδ.le (by positivity) : 0 ≤ δ / t ^ 2)
    rwa [smul_smul, ← Complex.ofReal_mul, show δ / t ^ 2 * t ^ 2 = δ by field_simp] at this
  rw [← Matrix.le_iff, h4]
  exact h5.trans hwG

end Reverse

end QD.Lib.M9RemovalWard
