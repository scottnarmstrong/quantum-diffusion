module

public import QD.Defs.M1.Transforms
public import QD.Lib.Eigenbasis
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tools for the continuation: the pairing against the relative norm, and functions of a Hermitian matrix

A bound `relNorm Φ Y ≤ C` is the same as `|f^* Y w| ≤ C ‖Φ^{1/2} f‖ ‖Φ^{1/2} w‖`. A matrix `U diag(g) U^*` with `U` unitary
(`QD.Continuation.fc`) is a function of a Hermitian matrix in its eigenbasis; products, inverses, norms and relative norms of such
matrices are read off the functions `g`.
-/

@[expose] public section

open scoped Matrix ENNReal Matrix.Norms.L2Operator ComplexOrder ComplexConjugate

namespace QD.Continuation

open QD.Lib

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- From a bound on the relative norm to the pairing. -/
lemma dot_le_of_relNorm {Φ Y : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C) (h : relNorm Φ Y ≤ ENNReal.ofReal C)
    (f w : n → ℂ) :
    ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ C * √((star f ⬝ᵥ (Φ *ᵥ f)).re) * √((star w ⬝ᵥ (Φ *ᵥ w)).re) := by
  set a := √((star f ⬝ᵥ (Φ *ᵥ f)).re)
  set b := √((star w ⬝ᵥ (Φ *ᵥ w)).re)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have key : ∀ t : ℝ, C < t → ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ t * (a * b) := by
    intro t ht
    have ht0 : 0 < t := lt_of_le_of_lt hC ht
    have ht' : relNorm Φ Y < ENNReal.ofReal t :=
      lt_of_le_of_lt h ((ENNReal.ofReal_lt_ofReal_iff ht0).2 ht)
    obtain ⟨d, hd, hdt⟩ := sInf_lt_iff.1 ht'
    have h2 : ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤ ENNReal.ofReal (t * (a * b)) := by
      calc ‖star f ⬝ᵥ (Y *ᵥ w)‖ₑ ≤ d * ENNReal.ofReal a * ENNReal.ofReal b := hd f w
        _ ≤ ENNReal.ofReal t * ENNReal.ofReal a * ENNReal.ofReal b := by gcongr
        _ = ENNReal.ofReal (t * (a * b)) := by
          rw [ENNReal.ofReal_mul ht0.le, ENNReal.ofReal_mul ha, mul_assoc]
    rw [← ofReal_norm] at h2
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  rw [mul_assoc]
  by_contra hlt
  push Not at hlt
  rcases (mul_nonneg ha hb).eq_or_lt with hp | hp
  · have := key (C + 1) (by linarith)
    rw [← hp, mul_zero] at this hlt
    linarith
  · set x := ‖star f ⬝ᵥ (Y *ᵥ w)‖
    have hCx : C < x / (a * b) := (lt_div_iff₀ hp).2 hlt
    have := key ((C + x / (a * b)) / 2) (by linarith)
    have h3 : (C + x / (a * b)) / 2 * (a * b) < x / (a * b) * (a * b) :=
      mul_lt_mul_of_pos_right (by linarith) hp
    rw [div_mul_cancel₀ _ hp.ne'] at h3
    linarith

omit [DecidableEq n] in
/-- From a bound on the pairing to the relative norm. -/
lemma relNorm_le_of_dot {Φ Y : Matrix n n ℂ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ f w : n → ℂ,
      ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ C * √((star f ⬝ᵥ (Φ *ᵥ f)).re) * √((star w ⬝ᵥ (Φ *ᵥ w)).re)) :
    relNorm Φ Y ≤ ENNReal.ofReal C := by
  refine sInf_le fun f w => ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hC, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (h f w)

/-- The matrix `U diag(g) U^*`. -/
noncomputable def fc (U : Matrix n n ℂ) (g : n → ℂ) : Matrix n n ℂ :=
  U * Matrix.diagonal g * star U

section Fc

variable {U : Matrix n n ℂ}

lemma fc_mul (hU : star U * U = 1) (g h : n → ℂ) : fc U g * fc U h = fc U (g * h) := by
  have : U * Matrix.diagonal g * star U * (U * Matrix.diagonal h * star U) =
      U * Matrix.diagonal g * (star U * U) * Matrix.diagonal h * star U := by
    simp only [Matrix.mul_assoc]
  rw [fc, fc, fc, this, hU, Matrix.mul_one, Matrix.mul_assoc U, Matrix.diagonal_mul_diagonal]
  rfl

lemma fc_one (hU : U * star U = 1) : fc U 1 = 1 := by
  rw [fc, show (1 : n → ℂ) = fun _ => 1 from rfl, Matrix.diagonal_one, Matrix.mul_one, hU]

lemma fc_add (g h : n → ℂ) : fc U g + fc U h = fc U (g + h) := by
  rw [fc, fc, fc, ← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
  rfl

lemma fc_sub (g h : n → ℂ) : fc U g - fc U h = fc U (g - h) := by
  rw [fc, fc, fc, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rfl

lemma fc_smul (c : ℂ) (g : n → ℂ) : c • fc U g = fc U (c • g) := by
  rw [fc, fc, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

lemma fc_const (hU : U * star U = 1) (c : ℂ) : fc U (fun _ => c) = c • (1 : Matrix n n ℂ) := by
  rw [show (fun _ : n => c) = c • (1 : n → ℂ) by funext; simp, ← fc_smul, fc_one hU]

lemma fc_inv (hU1 : star U * U = 1) (hU2 : U * star U = 1) {g : n → ℂ} (hg : ∀ k, g k ≠ 0) :
    (fc U g)⁻¹ = fc U g⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fc_mul hU1, show g * g⁻¹ = 1 by funext k; simp [hg k], fc_one hU2]

lemma isUnit_fc (hU1 : star U * U = 1) (hU2 : U * star U = 1) {g : n → ℂ} (hg : ∀ k, g k ≠ 0) :
    IsUnit (fc U g) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse (B := fc U g⁻¹) ?_)
  rw [fc_mul hU1, show g * g⁻¹ = 1 by funext k; simp [hg k], fc_one hU2]

/-- The pairing in the eigenbasis. -/
lemma dot_fc (g : n → ℂ) (f w : n → ℂ) :
    star f ⬝ᵥ (fc U g *ᵥ w) = ∑ k, star ((star U *ᵥ f) k) * (g k * (star U *ᵥ w) k) := by
  have h1 : star (star U *ᵥ f) = star f ᵥ* U := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  rw [fc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← h1]
  simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]

/-- A unitary matrix keeps the sum of squares. -/
lemma sum_norm_sq_unitary (hU : U * star U = 1) (f : n → ℂ) :
    ∑ k, ‖(star U *ᵥ f) k‖ ^ 2 = ∑ k, ‖f k‖ ^ 2 := by
  have h1 : star (star U *ᵥ f) = star f ᵥ* U := by
    rw [Matrix.star_mulVec, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have h2 : star (star U *ᵥ f) ⬝ᵥ (star U *ᵥ f) = star f ⬝ᵥ f := by
    rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have h3 : ∀ x : n → ℂ, star x ⬝ᵥ x = ((∑ k, ‖x k‖ ^ 2 : ℝ) : ℂ) := by
    intro x
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  have := h2
  rw [h3, h3] at this
  exact_mod_cast this

/-- The quadratic form of a real function in the eigenbasis. -/
lemma re_dot_fc_real (e : n → ℝ) (f : n → ℂ) :
    (star f ⬝ᵥ (fc U (fun k => (e k : ℂ)) *ᵥ f)).re = ∑ k, e k * ‖(star U *ᵥ f) k‖ ^ 2 := by
  rw [dot_fc, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  set x := (star U *ᵥ f) k
  rw [show star x * ((e k : ℂ) * x) = (e k : ℂ) * (star x * x) by ring, Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
  push_cast
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The operator norm of a function of a Hermitian matrix. -/
lemma norm_fc_le (hU : U * star U = 1) {g : n → ℂ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ k, ‖g k‖ ≤ C) :
    ‖fc U g‖ ≤ C := by
  refine norm_le_of_dot hC fun f w => ?_
  rw [dot_fc]
  set F := star U *ᵥ f
  set W := star U *ᵥ w
  have hF : nv f = √(∑ k, ‖F k‖ ^ 2) := by
    rw [nv, EuclideanSpace.norm_eq, sum_norm_sq_unitary hU]
  have hW : nv w = √(∑ k, ‖W k‖ ^ 2) := by
    rw [nv, EuclideanSpace.norm_eq, sum_norm_sq_unitary hU]
  rw [hF, hW]
  calc ‖∑ k, star (F k) * (g k * W k)‖ ≤ ∑ k, C * (‖F k‖ * ‖W k‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        nlinarith [hg k, norm_nonneg (F k), norm_nonneg (W k), norm_nonneg (g k),
          mul_nonneg (norm_nonneg (F k)) (norm_nonneg (W k))]
    _ = C * ∑ k, ‖F k‖ * ‖W k‖ := by rw [Finset.mul_sum]
    _ ≤ C * (√(∑ k, ‖F k‖ ^ 2) * √(∑ k, ‖W k‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hC
    _ = _ := by ring

/-- The relative norm of a function of a Hermitian matrix against a nonnegative function of it. -/
lemma relNorm_fc_le {e : n → ℝ} (he : ∀ k, 0 ≤ e k) {g : n → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hg : ∀ k, ‖g k‖ ≤ C * e k) : relNorm (fc U fun k => (e k : ℂ)) (fc U g) ≤ ENNReal.ofReal C := by
  refine relNorm_le_of_dot hC fun f w => ?_
  rw [dot_fc, re_dot_fc_real, re_dot_fc_real]
  set F := star U *ᵥ f
  set W := star U *ᵥ w
  calc ‖∑ k, star (F k) * (g k * W k)‖ ≤ ∑ k, C * ((√(e k) * ‖F k‖) * (√(e k) * ‖W k‖)) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_mul, norm_star]
        have hs : √(e k) * ‖F k‖ * (√(e k) * ‖W k‖) = e k * (‖F k‖ * ‖W k‖) := by
          rw [show √(e k) * ‖F k‖ * (√(e k) * ‖W k‖) = (√(e k) * √(e k)) * (‖F k‖ * ‖W k‖) by ring,
            Real.mul_self_sqrt (he k)]
        rw [hs]
        have := mul_le_mul_of_nonneg_right (hg k) (mul_nonneg (norm_nonneg (F k)) (norm_nonneg (W k)))
        nlinarith [this]
    _ = C * ∑ k, (√(e k) * ‖F k‖) * (√(e k) * ‖W k‖) := by rw [Finset.mul_sum]
    _ ≤ C * (√(∑ k, (√(e k) * ‖F k‖) ^ 2) * √(∑ k, (√(e k) * ‖W k‖) ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hC
    _ = C * √(∑ k, e k * ‖F k‖ ^ 2) * √(∑ k, e k * ‖W k‖ ^ 2) := by
        simp only [mul_pow, Real.sq_sqrt (he _)]
        ring

end Fc

/-- A Hermitian matrix is a function of itself in its eigenbasis. -/
lemma eq_fc_eigenvalues {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    H = fc (hH.eigenvectorUnitary : Matrix n n ℂ) (fun k => (hH.eigenvalues k : ℂ)) := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

lemma eigenvectorUnitary_star_mul {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    star (hH.eigenvectorUnitary : Matrix n n ℂ) * (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.2

lemma eigenvectorUnitary_mul_star {H : Matrix n n ℂ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.mul_star_self_of_mem hH.eigenvectorUnitary.2

end QD.Continuation
