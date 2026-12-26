module

public import QD.Lib.SchattenNorm
public import QD.Lib.SchattenZero
public import QD.Lib.SchattenSum
public import QD.Statements.Background.SchattenInequalities

/-!
# Concatenations of matrix families and their Schatten norms

For a finite family `B_ι` of matrices, the row concatenation `(B_ι)_ι` has `R R^* = ∑ B_ι B_ι^*` and the column
concatenation `C^* C = ∑ B_ι^* B_ι` (proof of Lemma 8.18, "the Schatten norm of the row concatenation"). Their `2q`-Schatten
norms
are norms of the family (triangle inequality ), bounded through the Loewner order and by the Hilbert–Schmidt
norm. The duality bound for the martingale.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace QD.Schatten

open QD.Lib.SchattenNorm QD.Lib.SchattenZero QD.Lib.SchattenSum

variable {ι κ m n : Type}

/-- The row concatenation `(B_ι)_ι : m × (ι × n)`. -/
def rowCat (B : ι → Matrix m n ℂ) : Matrix m (ι × n) ℂ := fun a p => B p.1 a p.2

/-- The column concatenation `(B_ι)_ι : (ι × m) × n`. -/
def colCat (B : ι → Matrix m n ℂ) : Matrix (ι × m) n ℂ := fun p b => B p.1 p.2 b

lemma rowCat_mul_conjTranspose [Fintype ι] [Fintype n] (B : ι → Matrix m n ℂ) : rowCat B * (rowCat B)ᴴ = ∑ i, B i * (B i)ᴴ := by
  ext a b
  simp only [rowCat, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma colCat_conjTranspose_mul [Fintype ι] [Fintype m] (B : ι → Matrix m n ℂ) : (colCat B)ᴴ * colCat B = ∑ i, (B i)ᴴ * B i := by
  ext a b
  simp only [colCat, mul_apply, conjTranspose_apply, Fintype.sum_prod_type, Matrix.sum_apply]

lemma colCat_conjTranspose (B : ι → Matrix m n ℂ) : (colCat B)ᴴ = rowCat (fun i => (B i)ᴴ) := by
  ext a p
  rfl

lemma rowCat_sum {s : Finset κ} (c : κ → ℂ) (F : κ → ι → Matrix m n ℂ) :
    rowCat (fun i => ∑ j ∈ s, c j • F j i) = ∑ j ∈ s, c j • rowCat (F j) := by
  ext a p
  simp only [rowCat, Matrix.sum_apply, Matrix.smul_apply]

lemma colCat_sum {s : Finset κ} (c : κ → ℂ) (F : κ → ι → Matrix m n ℂ) :
    colCat (fun i => ∑ j ∈ s, c j • F j i) = ∑ j ∈ s, c j • colCat (F j) := by
  ext p b
  simp only [colCat, Matrix.sum_apply, Matrix.smul_apply]

lemma rowCat_add (B B' : ι → Matrix m n ℂ) : rowCat (fun i => B i + B' i) = rowCat B + rowCat B' := by
  ext a p
  rfl

lemma colCat_add (B B' : ι → Matrix m n ℂ) : colCat (fun i => B i + B' i) = colCat B + colCat B' := by
  ext a p
  rfl

/-- The `2q`-Schatten norm of the row concatenation. -/
noncomputable def rnorm [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n] (q : ℝ) (B : ι → Matrix m n ℂ) : ℝ := schattenNorm (2 * q) (rowCat B)

/-- The `2q`-Schatten norm of the column concatenation. -/
noncomputable def cnorm [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n] (q : ℝ) (B : ι → Matrix m n ℂ) : ℝ := schattenNorm (2 * q) (colCat B)

lemma rnorm_nonneg [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n] (q : ℝ) (B : ι → Matrix m n ℂ) : 0 ≤ rnorm q B := schattenNorm_nonneg _ _

lemma cnorm_nonneg [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n] (q : ℝ) (B : ι → Matrix m n ℂ) : 0 ≤ cnorm q B := schattenNorm_nonneg _ _

lemma schattenNorm_sum_mul_conjTranspose [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 0 < q) (B : ι → Matrix m n ℂ) :
    schattenNorm q (∑ i, B i * (B i)ᴴ) = rnorm q B ^ 2 := by
  rw [← rowCat_mul_conjTranspose, schattenNorm_mul_conjTranspose hq]
  rfl

lemma schattenNorm_sum_conjTranspose_mul [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 0 < q) (B : ι → Matrix m n ℂ) :
    schattenNorm q (∑ i, (B i)ᴴ * B i) = cnorm q B ^ 2 := by
  rw [← colCat_conjTranspose_mul, schattenNorm_conjTranspose_mul_self hq]
  rfl

lemma cnorm_eq_rnorm [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 0 < q) (B : ι → Matrix m n ℂ) : cnorm q B = rnorm q (fun i => (B i)ᴴ) := by
  unfold cnorm rnorm
  rw [← colCat_conjTranspose, schattenNorm_conjTranspose (by positivity)]

lemma rnorm_sum_le [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) (s : Finset κ) (c : κ → ℂ)
    (F : κ → ι → Matrix m n ℂ) :
    rnorm q (fun i => ∑ j ∈ s, c j • F j i) ≤ ∑ j ∈ s, ‖c j‖ * rnorm q (F j) := by
  unfold rnorm
  rw [rowCat_sum]
  exact schattenNorm_sum_smul_le hSI (by linarith) s c _

lemma cnorm_sum_le [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) (s : Finset κ) (c : κ → ℂ)
    (F : κ → ι → Matrix m n ℂ) :
    cnorm q (fun i => ∑ j ∈ s, c j • F j i) ≤ ∑ j ∈ s, ‖c j‖ * cnorm q (F j) := by
  unfold cnorm
  rw [colCat_sum]
  exact schattenNorm_sum_smul_le hSI (by linarith) s c _

lemma rnorm_add_le [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) (B B' : ι → Matrix m n ℂ) :
    rnorm q (fun i => B i + B' i) ≤ rnorm q B + rnorm q B' := by
  unfold rnorm
  rw [rowCat_add]
  exact (hSI m m (ι × n)).1 _ (by linarith) _ _

lemma cnorm_add_le [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] (hSI : QD.SchattenInequalities.Stmt) {q : ℝ} (hq : 1 ≤ q) (B B' : ι → Matrix m n ℂ) :
    cnorm q (fun i => B i + B' i) ≤ cnorm q B + cnorm q B' := by
  unfold cnorm
  rw [colCat_add]
  exact (hSI (ι × m) (ι × m) n).1 _ (by linarith) _ _

lemma rnorm_smul [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 0 < q) (c : ℂ) (B : ι → Matrix m n ℂ) :
    rnorm q (fun i => c • B i) = ‖c‖ * rnorm q B := by
  unfold rnorm
  have e : rowCat (fun i => c • B i) = c • rowCat B := by ext a p; rfl
  rw [e, schattenNorm_smul (by positivity)]

lemma cnorm_smul [Fintype ι] [Fintype m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 0 < q) (c : ℂ) (B : ι → Matrix m n ℂ) :
    cnorm q (fun i => c • B i) = ‖c‖ * cnorm q B := by
  unfold cnorm
  have e : colCat (fun i => c • B i) = c • colCat B := by ext a p; rfl
  rw [e, schattenNorm_smul (by positivity)]

lemma posSemidef_sum_mul_conjTranspose [Fintype ι] [Fintype m] [Fintype n] (B : ι → Matrix m n ℂ) : (∑ i, B i * (B i)ᴴ).PosSemidef := by
  rw [← rowCat_mul_conjTranspose]
  exact posSemidef_self_mul_conjTranspose _

/-- From the Loewner order to the row norm: `∑ B B^* ⪯ c Y Y^*` gives `‖(B_ι)‖_{2q} ≤ √c ‖Y‖_{2q}`. -/
lemma rnorm_le_of_loewner [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {k : Type} [Fintype k] [DecidableEq k] {q : ℝ} (hq : 0 < q) {B : ι → Matrix m n ℂ}
    {Y : Matrix m k ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ((c : ℂ) • (Y * Yᴴ) - ∑ i, B i * (B i)ᴴ).PosSemidef) :
    rnorm q B ≤ √c * schattenNorm (2 * q) Y := by
  have h1 := schattenNorm_le_of_posSemidef_sub hq (posSemidef_sum_mul_conjTranspose B) h
  rw [schattenNorm_sum_mul_conjTranspose hq, schattenNorm_smul hq, schattenNorm_mul_conjTranspose hq,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc] at h1
  rw [← Real.sqrt_sq (rnorm_nonneg q B), ← Real.sqrt_sq (schattenNorm_nonneg (2 * q) Y), ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt h1

/-- The Hilbert–Schmidt norm of the row concatenation. -/
lemma hsNorm_rowCat [Fintype ι] [Fintype m] [Fintype n] (B : ι → Matrix m n ℂ) : hsNorm (rowCat B) = √(∑ i, hsNorm (B i) ^ 2) := by
  unfold hsNorm
  congr 1
  rw [Finset.sum_congr rfl fun i _ => Real.sq_sqrt (Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
    sq_nonneg ‖B i a b‖)]
  simp only [rowCat, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- The row norm is at most the Hilbert–Schmidt norm of the family, for `q ≥ 1`. -/
lemma rnorm_le_hs [Fintype ι] [DecidableEq ι] [Fintype m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 1 ≤ q) (B : ι → Matrix m n ℂ) : rnorm q B ≤ √(∑ i, hsNorm (B i) ^ 2) := by
  unfold rnorm
  rw [← hsNorm_rowCat, ← schattenNorm_two_eq_hsNorm]
  exact schattenNorm_le_schattenNorm_two (by linarith) _

lemma hsNorm_conjTranspose [Fintype m] [Fintype n] (A : Matrix m n ℂ) : hsNorm Aᴴ = hsNorm A := by
  unfold hsNorm
  rw [Finset.sum_comm]
  simp only [conjTranspose_apply, RCLike.star_def, RCLike.norm_conj]

lemma cnorm_le_hs [Fintype ι] [DecidableEq ι] [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] {q : ℝ} (hq : 1 ≤ q) (B : ι → Matrix m n ℂ) : cnorm q B ≤ √(∑ i, hsNorm (B i) ^ 2) := by
  rw [cnorm_eq_rnorm (by linarith)]
  refine (rnorm_le_hs hq _).trans ?_
  simp only [hsNorm_conjTranspose, le_refl]

end QD.Schatten
