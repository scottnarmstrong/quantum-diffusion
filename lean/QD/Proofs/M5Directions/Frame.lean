module

public import QD.Proofs.M5Directions.Pair
public import QD.Lib.ImaginaryTools

/-!
# Frames, monotone counts, and inverses of positive matrices

Auxiliary linear algebra for Steps 4 and 5 (proof of Proposition 9.2): a count on a set of coordinates persists on a
larger set (interlacing through an orthonormal frame); the form of a positive Hermitian matrix dominates `t ‖V^* w‖²` for a frame
`V` of eigenvectors with eigenvalues `≥ t`; a matrix with form `≥ c‖v‖²` is invertible with inverse of norm `≤ 1/c`.
-/

@[expose] public section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M5Directions

open QD.Lib.ImaginaryTools

variable {n : Type} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
lemma star_dot_mulVec {q : ℕ} (A : Matrix n n ℂ) (V : Matrix n (Fin q) ℂ) (c : Fin q → ℂ) :
    star (V *ᵥ c) ⬝ᵥ (A *ᵥ (V *ᵥ c)) = star c ⬝ᵥ ((Vᴴ * A * V) *ᵥ c) := by
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

lemma form_diag {d : n → ℝ} {t : ℝ} (hd : ∀ i, t ≤ d i) (c : n → ℂ) :
    t * (star c ⬝ᵥ c).re ≤ (star c ⬝ᵥ (Matrix.diagonal (fun i => (d i : ℂ)) *ᵥ c)).re := by
  simp only [Matrix.mulVec_diagonal, dotProduct, Pi.star_apply, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : (star (c i) * c i).re = ‖c i‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have h2 : (star (c i) * ((d i : ℂ) * c i)).re = d i * ‖c i‖ ^ 2 := by
    rw [mul_left_comm, Complex.re_ofReal_mul, h1]
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)

/-- A count on `𝒜` persists on `𝒜' ⊇ 𝒜`. -/
lemma count_mono (hI : QD.CauchyInterlacing.Stmt) {ι : Type} [Fintype ι] [DecidableEq ι] {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) {A A' : Finset ι} (h : A ⊆ A') (t : ℝ) :
    eigCountAtLeast (compress X A) t ≤ eigCountAtLeast (compress X A') t := by
  obtain ⟨V, hV, d, hd, hCV⟩ := exists_frame_of_count (hX.submatrix (Subtype.val : A → ι)) (t := t) le_rfl
  have h1 : ∀ (k : A') (j : A), ((incl A')ᴴ * incl A) k j = if (k : ι) = j then 1 else 0 := by
    intro k j
    rw [Matrix.mul_apply, Finset.sum_eq_single (k : ι)]
    · simp [incl, Matrix.one_apply]
    · intro b _ hb
      simp [incl, Matrix.one_apply, hb]
    · simp
  have hP : incl A' * (incl A')ᴴ * incl A = incl A := by
    rw [Matrix.mul_assoc]
    ext a j
    rw [Matrix.mul_apply]
    simp only [h1]
    rw [Finset.sum_eq_single ⟨j.1, h j.2⟩]
    · simp [incl]
    · intro k _ hk
      have : (k : ι) ≠ j := fun e => hk (Subtype.ext e)
      simp [this]
    · simp
  set U := (incl A')ᴴ * incl A with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc (incl A'),
      hP, incl_conjTranspose_mul_incl]
  have hUC : Uᴴ * compress X A' * U = compress X A := by
    rw [compress_eq, compress_eq, hU, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have e1 : (incl A)ᴴ * incl A' * ((incl A')ᴴ * X * incl A') * ((incl A')ᴴ * incl A) =
        (incl A' * (incl A')ᴴ * incl A)ᴴ * X * (incl A' * (incl A')ᴴ * incl A) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [e1, hP]
  refine count_of_frame hI (hX.submatrix _) (U * V) ?_ fun c => ?_
  · rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, hUU, Matrix.one_mul, hV]
  · rw [star_dot_mulVec]
    have e : (U * V)ᴴ * compress X A' * (U * V) = Matrix.diagonal fun i => (d i : ℂ) := by
      rw [Matrix.conjTranspose_mul]
      have : Vᴴ * Uᴴ * compress X A' * (U * V) = Vᴴ * (Uᴴ * compress X A' * U) * V := by
        simp only [Matrix.mul_assoc]
      rw [this, hUC, Matrix.mul_assoc]
      erw [hCV]
      rw [← Matrix.mul_assoc, hV, Matrix.one_mul]
    erw [e]
    exact form_diag hd c

omit [DecidableEq n] in
/-- The form of a positive Hermitian matrix dominates `t ‖V^* w‖²` for a frame `V` of eigenvectors with eigenvalues `≥ t`. -/
lemma form_ge_of_frame {C : Matrix n n ℂ} (hC : C.IsHermitian) (hpos : ∀ w, 0 ≤ (star w ⬝ᵥ (C *ᵥ w)).re) {q : ℕ}
    {V : Matrix n (Fin q) ℂ} (hV : Vᴴ * V = 1) {d : Fin q → ℝ} {t : ℝ} (hd : ∀ i, t ≤ d i)
    (hCV : C * V = V * Matrix.diagonal (fun i => (d i : ℂ))) (w : n → ℂ) :
    t * (star (Vᴴ *ᵥ w) ⬝ᵥ (Vᴴ *ᵥ w)).re ≤ (star w ⬝ᵥ (C *ᵥ w)).re := by
  set c := Vᴴ *ᵥ w with hc
  set D : Matrix (Fin q) (Fin q) ℂ := Matrix.diagonal (fun i => (d i : ℂ)) with hD
  set p := V *ᵥ c with hp
  set r := w - p with hr
  have hVr : Vᴴ *ᵥ r = 0 := by
    rw [hr, Matrix.mulVec_sub, hp, Matrix.mulVec_mulVec, hV, Matrix.one_mulVec, hc, sub_self]
  have hCp : C *ᵥ p = V *ᵥ (D *ᵥ c) := by rw [hp, Matrix.mulVec_mulVec, hCV, ← Matrix.mulVec_mulVec]
  have hw : w = p + r := by rw [hr]; abel
  have h1 : star r ⬝ᵥ (C *ᵥ p) = 0 := by
    rw [hCp, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose V, ← Matrix.star_mulVec, hVr, star_zero,
      zero_dotProduct]
  have h2 : star p ⬝ᵥ (C *ᵥ r) = 0 := by
    have e : star p ᵥ* C = star (C *ᵥ p) := by
      rw [Matrix.star_mulVec C p, hC.eq]
    rw [Matrix.dotProduct_mulVec, e, hCp, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, hVr, dotProduct_zero]
  have h3 : star p ⬝ᵥ (C *ᵥ p) = star c ⬝ᵥ (D *ᵥ c) := by
    rw [hp, star_dot_mulVec, Matrix.mul_assoc, hCV, ← Matrix.mul_assoc, hV, Matrix.one_mul]
  have e : star w ⬝ᵥ (C *ᵥ w) = star c ⬝ᵥ (D *ᵥ c) + star r ⬝ᵥ (C *ᵥ r) := by
    rw [hw, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, h1, h2, h3]
    simp only [add_zero, zero_add]
  rw [e, Complex.add_re]
  have := hpos r
  have := form_diag hd c
  linarith

omit [DecidableEq n] in
lemma nv_sq (f : n → ℂ) : QD.Lib.nv f ^ 2 = (star f ⬝ᵥ f).re := by
  rw [QD.Lib.nv, nsq_toLp, nsq_eq_re]

omit [DecidableEq n] in
lemma norm_dot_le_nv (f g : n → ℂ) : ‖star f ⬝ᵥ g‖ ≤ QD.Lib.nv f * QD.Lib.nv g := by
  have h : star f ⬝ᵥ g = inner ℂ (WithLp.toLp 2 f) (WithLp.toLp 2 g) := by
    rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
  rw [h]
  exact norm_inner_le_norm _ _

/-- A matrix with form `≥ c ‖v‖²`, `c > 0`, is invertible, with inverse of norm at most `1/c`. -/
lemma inv_norm_le_of_form {P : Matrix n n ℂ} {c : ℝ} (hc : 0 < c)
    (h : ∀ v : n → ℂ, c * (star v ⬝ᵥ v).re ≤ (star v ⬝ᵥ (P *ᵥ v)).re) : IsUnit P ∧ matOpNorm P⁻¹ ≤ 1 / c := by
  have hlow : ∀ v, c * QD.Lib.nv v ≤ QD.Lib.nv (P *ᵥ v) := by
    intro v
    have h1 := h v
    rw [← nv_sq] at h1
    have h2 := (Complex.re_le_norm _).trans (norm_dot_le_nv v (P *ᵥ v))
    have hv := norm_nonneg (WithLp.toLp 2 v)
    change 0 ≤ QD.Lib.nv v at hv
    rcases hv.lt_or_eq with hv | hv
    · have : c * QD.Lib.nv v * QD.Lib.nv v ≤ QD.Lib.nv v * QD.Lib.nv (P *ᵥ v) := by nlinarith
      nlinarith
    · rw [← hv, mul_zero]
      exact norm_nonneg _
  have hU : IsUnit P := by
    rw [← Matrix.mulVec_injective_iff_isUnit]
    intro v w hvw
    have := hlow (v - w)
    rw [Matrix.mulVec_sub, hvw, sub_self] at this
    have h0 : QD.Lib.nv (0 : n → ℂ) = 0 := by simp [QD.Lib.nv]
    rw [h0] at this
    have h1 : QD.Lib.nv (v - w) = 0 := le_antisymm (by nlinarith [norm_nonneg (WithLp.toLp 2 (v - w))])
      (norm_nonneg _)
    have : WithLp.toLp 2 (v - w) = 0 := norm_eq_zero.1 h1
    exact sub_eq_zero.1 (congrArg WithLp.ofLp this)
  refine ⟨hU, QD.Lib.norm_le_of_dot (by positivity) fun f w => ?_⟩
  have hPP : P *ᵥ (P⁻¹ *ᵥ w) = w := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det P).1 hU), Matrix.one_mulVec]
  have h1 := hlow (P⁻¹ *ᵥ w)
  rw [hPP] at h1
  refine (norm_dot_le_nv f _).trans ?_
  have hf := norm_nonneg (WithLp.toLp 2 f)
  change 0 ≤ QD.Lib.nv f at hf
  rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, le_div_iff₀ hc]
  nlinarith

end QD.M5Directions
