module

public import QD.Defs.M5.Linear
public import QD.Defs.M14.Shells
public import QD.Lib.EigCount
public import QD.Lib.MatrixBasics
public import QD.Lib.ComplexQuadForm
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Lemma 19.7: quadratic forms and frames

Source: ("The nonzero eigenvalues of `Υ P_{𝒜⁺} Υ^*` are those of the compression of `Υ^* Υ` to
`𝒜⁺`"). No square root `Υ` of `C = (Im G^e)_{∂⁺𝖢 ∂⁺𝖢}` is taken: `‖Υ x‖²` is the form `qf C x`, and an orthonormal frame `F`
supported on `𝒜⁺` which diagonalizes `C` on its span gives the lower bounds `frame_bound` and `frame_gram`.
-/

@[expose] public section

open scoped Matrix ComplexOrder
open QD.Lib.ComplexQuadForm

namespace QD.M14Hopping

variable {T S : Type*} [Fintype T] [Fintype S]

lemma qf_one [DecidableEq T] (x : T → ℂ) : qf 1 x = ∑ i, ‖x i‖ ^ 2 := by
  rw [qf, Matrix.one_mulVec, QD.Lib.MatrixBasics.star_dotProduct_self, Complex.ofReal_re]

lemma qf_nonneg {C : Matrix T T ℂ} (hC : C.PosSemidef) (x : T → ℂ) : 0 ≤ qf C x :=
  hC.re_dotProduct_nonneg x

lemma qf_add_le {C : Matrix T T ℂ} (hC : C.PosSemidef) (x y : T → ℂ) : qf C (x + y) ≤ 2 * qf C x + 2 * qf C y := by
  have h := qf_nonneg hC (x - y)
  have e : qf C (x + y) + qf C (x - y) = 2 * qf C x + 2 * qf C y := by
    simp only [qf, star_add, star_sub, Matrix.mulVec_add, Matrix.mulVec_sub, add_dotProduct, sub_dotProduct,
      dotProduct_add, dotProduct_sub, Complex.add_re, Complex.sub_re]
    ring
  linarith

lemma qf_le_opNorm [DecidableEq T] (C : Matrix T T ℂ) (x : T → ℂ) : qf C x ≤ matOpNorm C * ∑ i, ‖x i‖ ^ 2 := by
  set v : EuclideanSpace ℂ T := WithLp.toLp 2 x with hv
  have h1 : qf C x = RCLike.re (inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) C v)) := by
    rw [qf, hv, Matrix.toEuclideanCLM_toLp, EuclideanSpace.inner_toLp_toLp, dotProduct_comm]
    rfl
  have h2 : ∑ i, ‖x i‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  rw [h1, h2, matOpNorm]
  refine (RCLike.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ v) (norm_nonneg v)).trans_eq ?_
  ring

/-- A frame of `n` orthonormal vectors supported on `K` which diagonalizes `C` on its span, with values at least `τ`. -/
def HasFrame (C : Matrix T T ℂ) (K : Finset T) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ (F : Matrix T (Fin n) ℂ) (dv : Fin n → ℝ), Fᴴ * F = 1 ∧ (∀ r ∉ K, ∀ i, F r i = 0) ∧
    Fᴴ * C * F = Matrix.diagonal (fun i => (dv i : ℂ)) ∧ ∀ i, τ ≤ dv i

/-- The standard basis vectors on `K` are a frame for the identity. -/
lemma hasFrame_one [DecidableEq T] {K : Finset T} {n : ℕ} (h : n ≤ K.card) {τ : ℝ} (hτ : τ ≤ 1) :
    HasFrame (1 : Matrix T T ℂ) K n τ := by
  set f : Fin n → T := fun i => (K.equivFin.symm (Fin.castLE h i) : T) with hf
  have hfi : Function.Injective f := fun i j hij =>
    Fin.castLE_injective h (K.equivFin.symm.injective (Subtype.ext hij))
  set F : Matrix T (Fin n) ℂ := (1 : Matrix T T ℂ).submatrix id f with hF
  have hFF : Fᴴ * F = 1 := by
    rw [hF, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
    exact Matrix.submatrix_one _ hfi
  refine ⟨F, fun _ => 1, hFF, fun r hr i => ?_, ?_, fun _ => hτ⟩
  · have : r ≠ f i := fun e => hr (e ▸ (K.equivFin.symm (Fin.castLE h i)).2)
    exact Matrix.one_apply_ne this
  · rw [Matrix.mul_one, hFF]
    simp

/-- Eigenvectors of a compression with large eigenvalues are a frame for the whole matrix, supported on the image. -/
lemma hasFrame_of_count [DecidableEq T] {A : Type*} [Fintype A] [DecidableEq A] (C : Matrix T T ℂ) {e : A → T}
    (he : Function.Injective e) (hC : (C.submatrix e e).IsHermitian) {n : ℕ} {t : ℝ}
    (h : n ≤ eigCountAtLeast (C.submatrix e e) t) : HasFrame C (Finset.univ.image e) n t := by
  classical
  set s := Finset.univ.filter fun i => t ≤ hC.eigenvalues i with hs
  have hn : n ≤ s.card := h.trans (QD.Lib.EigCount.eigCountAtLeast_le_card_filter hC t)
  set f : Fin n → A := fun i => (s.equivFin.symm (Fin.castLE hn i) : A) with hf
  have hfi : Function.Injective f := fun i j hij =>
    Fin.castLE_injective hn (s.equivFin.symm.injective (Subtype.ext hij))
  set U : Matrix A A ℂ := (hC.eigenvectorUnitary : Matrix A A ℂ) with hU
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hC.eigenvectorUnitary.2
  have hUCU : Uᴴ * C.submatrix e e * U = Matrix.diagonal (fun i => (hC.eigenvalues i : ℂ)) := by
    have h1 := hC.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h1
    exact h1
  set P : Matrix T A ℂ := (1 : Matrix T T ℂ).submatrix id e with hP
  have hPP : Pᴴ * P = 1 := by
    rw [hP, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one,
      ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.one_mul]
    exact Matrix.submatrix_one _ he
  have hPCP : Pᴴ * C * P = C.submatrix e e := by
    have h1 : Pᴴ * C = C.submatrix e id := by
      rw [hP, Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
      exact Matrix.one_submatrix_mul e (Equiv.refl T) C
    rw [h1, hP]
    exact Matrix.mul_submatrix_one (Equiv.refl T) e _
  set V : Matrix A (Fin n) ℂ := U.submatrix id f with hV
  have key : ∀ M : Matrix A A ℂ, Vᴴ * M * V = (Uᴴ * M * U).submatrix f f := by
    intro M
    rw [hV, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul _ _ f id f Function.bijective_id,
      Matrix.submatrix_mul _ _ f id id Function.bijective_id, Matrix.submatrix_id_id]
  have hFF : (P * V)ᴴ * (P * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᴴ, hPP, Matrix.one_mul]
    have h1 := key 1
    rw [Matrix.mul_one, Matrix.mul_one, hUU, Matrix.submatrix_one _ hfi] at h1
    exact h1
  refine ⟨P * V, fun i => hC.eigenvalues (f i), hFF, fun r hr i => ?_, ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have : r ≠ e a := fun c => hr (Finset.mem_image.2 ⟨a, Finset.mem_univ a, c.symm⟩)
    have h0 : P r a = 0 := Matrix.one_apply_ne this
    rw [h0, zero_mul]
  · have h1 : (P * V)ᴴ * C * (P * V) = Vᴴ * (Pᴴ * C * P) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hPCP, key, hUCU]
    exact Matrix.submatrix_diagonal _ f hfi
  · have := (s.equivFin.symm (Fin.castLE hn i)).2
    exact (Finset.mem_filter.1 this).2

/-- The matrix `D^{-1/2} F^* C` of a diagonalizing frame. -/
noncomputable def frameMap {n : ℕ} (C : Matrix T T ℂ) (F : Matrix T (Fin n) ℂ) (dv : Fin n → ℝ) :
    Matrix (Fin n) T ℂ :=
  Matrix.diagonal (fun i => (((√(dv i))⁻¹ : ℝ) : ℂ)) * (Fᴴ * C)

/-- `‖D^{-1/2} F^* C x‖² ≤ ⟨x, C x⟩`. -/
lemma frame_bound {n : ℕ} {C : Matrix T T ℂ} (hC : C.PosSemidef) {F : Matrix T (Fin n) ℂ} {dv : Fin n → ℝ}
    (hdv : ∀ i, 0 < dv i) (h : Fᴴ * C * F = Matrix.diagonal (fun i => (dv i : ℂ))) (x : T → ℂ) :
    ∑ i, ‖(frameMap C F dv *ᵥ x) i‖ ^ 2 ≤ qf C x := by
  set w : Fin n → ℂ := Fᴴ *ᵥ (C *ᵥ x) with hw
  set c : Fin n → ℂ := fun i => (((dv i)⁻¹ : ℝ) : ℂ) * w i with hc
  set y : T → ℂ := F *ᵥ c with hy
  set a : ℝ := ∑ i, (dv i)⁻¹ * ‖w i‖ ^ 2 with ha
  have hlhs : ∑ i, ‖(frameMap C F dv *ᵥ x) i‖ ^ 2 = a := by
    refine Finset.sum_congr rfl fun i => ?_
    have e : (frameMap C F dv *ᵥ x) i = (((√(dv i))⁻¹ : ℝ) : ℂ) * w i := by
      rw [frameMap, ← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, ← Matrix.mulVec_mulVec]
    intro _
    rw [e, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt (hdv i).le]
  have hcw : star c ⬝ᵥ w = (a : ℂ) := by
    rw [ha, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, hc]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    rw [mul_assoc, Complex.conj_mul', Complex.ofReal_mul, Complex.ofReal_pow]
  have hyx : star y ⬝ᵥ (C *ᵥ x) = (a : ℂ) := by
    rw [hy, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← hw, hcw]
  have hxy : star x ⬝ᵥ (C *ᵥ y) = (a : ℂ) := by
    have e : star (star y ⬝ᵥ (C *ᵥ x)) = star x ⬝ᵥ (C *ᵥ y) := by
      rw [Matrix.star_dotProduct, star_star, Matrix.star_mulVec, hC.isHermitian.eq,
        ← Matrix.dotProduct_mulVec]
    rw [← e, hyx, Complex.star_def, Complex.conj_ofReal]
  have hyy : star y ⬝ᵥ (C *ᵥ y) = (a : ℂ) := by
    have e : Fᴴ *ᵥ (C *ᵥ y) = w := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, h]
      funext i
      rw [Matrix.mulVec_diagonal, hc]
      simp only [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hdv i).ne', Complex.ofReal_one, one_mul]
    conv_lhs => rw [hy, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, ← hy, e]
    exact hcw
  have h0 := qf_nonneg hC (x - y)
  have e : qf C (x - y) = qf C x - a := by
    simp only [qf, star_sub, Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, Complex.sub_re, hxy, hyx, hyy,
      Complex.ofReal_re]
    ring
  rw [hlhs]
  linarith

/-- If `M₀ M₀^* = diag σ` with `σ ≥ s` on `K`, then `Z Z^* ≥ s τ` for `Z = D^{-1/2} F^* C M₀`. -/
lemma frame_gram [DecidableEq T] {n : ℕ} {C : Matrix T T ℂ} (hC : C.IsHermitian) {F : Matrix T (Fin n) ℂ}
    {dv : Fin n → ℝ} (hF : Fᴴ * F = 1) {K : Finset T} (hK : ∀ r ∉ K, ∀ i, F r i = 0)
    (h : Fᴴ * C * F = Matrix.diagonal (fun i => (dv i : ℂ))) {s τ : ℝ} (hs : 0 ≤ s) (hτ : 0 < τ) (hdv : ∀ i, τ ≤ dv i)
    (M₀ : Matrix T S ℂ) {σ : T → ℝ} (hM : M₀ * M₀ᴴ = Matrix.diagonal (fun r => (σ r : ℂ))) (hσ : ∀ r, 0 ≤ σ r)
    (hσK : ∀ r ∈ K, s ≤ σ r) :
    (frameMap C F dv * M₀ * (frameMap C F dv * M₀)ᴴ - ((s * τ : ℝ) : ℂ) • 1).PosSemidef := by
  set Dm : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (((√(dv i))⁻¹ : ℝ) : ℂ)) with hDm
  set P : Matrix T T ℂ := Matrix.diagonal (fun r => if r ∈ K then (1 : ℂ) else 0) with hP
  have hPF : P * F = F := by
    ext r i
    rw [hP, Matrix.diagonal_mul]
    split_ifs with hr
    · rw [one_mul]
    · rw [hK r hr i, mul_zero]
  have hPh : Pᴴ = P := by
    rw [hP, Matrix.diagonal_conjTranspose]
    congr 1
    funext r
    by_cases hr : r ∈ K <;> simp [hr]
  have hPP : P * P = P := by
    rw [hP, Matrix.diagonal_mul_diagonal]
    congr 1
    funext r
    split_ifs <;> simp
  have hFP : Fᴴ * P = Fᴴ := by
    have := congrArg Matrix.conjTranspose hPF
    rwa [Matrix.conjTranspose_mul, hPh] at this
  set Q := P - F * Fᴴ with hQ
  have hQQ : Qᴴ * Q = Q := by
    have h1 : Qᴴ = Q := by
      rw [hQ, Matrix.conjTranspose_sub, hPh, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have h2 : P * (F * Fᴴ) = F * Fᴴ := by rw [← Matrix.mul_assoc, hPF]
    have h3 : F * Fᴴ * P = F * Fᴴ := by rw [Matrix.mul_assoc, hFP]
    have h4 : F * Fᴴ * (F * Fᴴ) = F * Fᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Fᴴ, hF, Matrix.one_mul]
    rw [h1, hQ, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hPP, h2, h3, h4]
    abel
  have hQpos : Q.PosSemidef := hQQ ▸ Matrix.posSemidef_conjTranspose_mul_self Q
  set R : Matrix T T ℂ := Matrix.diagonal (fun r => (σ r : ℂ)) - (s : ℂ) • (F * Fᴴ) with hR
  have hRpos : R.PosSemidef := by
    have e : R = Matrix.diagonal (fun r => ((σ r - s * (if r ∈ K then 1 else 0) : ℝ) : ℂ)) + (s : ℂ) • Q := by
      have e1 : Matrix.diagonal (fun r => (σ r : ℂ)) =
          Matrix.diagonal (fun r => ((σ r - s * (if r ∈ K then 1 else 0) : ℝ) : ℂ)) + (s : ℂ) • P := by
        rw [hP, ← Matrix.diagonal_smul, Matrix.diagonal_add]
        congr 1
        funext r
        by_cases hr : r ∈ K <;> simp [hr]
      rw [hR, e1, hQ, smul_sub]
      abel
    rw [e]
    refine Matrix.PosSemidef.add (Matrix.PosSemidef.diagonal fun r => Complex.zero_le_real.2 ?_)
      (hQpos.smul (Complex.zero_le_real.2 hs))
    by_cases hr : r ∈ K
    · simpa [hr] using hσK r hr
    · simpa [hr] using hσ r
  have hmain : Matrix.diagonal (fun i => ((s * dv i : ℝ) : ℂ)) =
      Dm * (Fᴴ * C) * ((s : ℂ) • (F * Fᴴ)) * (Dm * (Fᴴ * C))ᴴ := by
    have e1 : (Fᴴ * C)ᴴ = C * F := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hC.eq]
    have e2 : Dmᴴ = Dm := by
      rw [hDm, Matrix.diagonal_conjTranspose]
      congr 1
      funext i
      simp
    have e3 : Dm * (Fᴴ * C) * ((s : ℂ) • (F * Fᴴ)) * (Dm * (Fᴴ * C))ᴴ =
        (s : ℂ) • (Dm * ((Fᴴ * C * F) * (Fᴴ * C * F)) * Dm) := by
      rw [Matrix.conjTranspose_mul, e1, e2]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    rw [e3, h, hDm, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_smul]
    congr 1
    funext i
    have hi : 0 < dv i := hτ.trans_le (hdv i)
    have h1 : (√(dv i))⁻¹ * (dv i * dv i) * (√(dv i))⁻¹ = dv i := by
      have h2 : √(dv i) * √(dv i) = dv i := Real.mul_self_sqrt hi.le
      have h3 : √(dv i) ≠ 0 := (Real.sqrt_pos.2 hi).ne'
      field_simp
      rw [sq, h2]
    rw [Pi.smul_apply, smul_eq_mul]
    exact_mod_cast congrArg (s * ·) h1.symm
  have hsplit : frameMap C F dv * M₀ * (frameMap C F dv * M₀)ᴴ - ((s * τ : ℝ) : ℂ) • 1 =
      Matrix.diagonal (fun i => ((s * dv i - s * τ : ℝ) : ℂ)) +
        Dm * (Fᴴ * C) * R * (Dm * (Fᴴ * C))ᴴ := by
    have e0 : frameMap C F dv = Dm * (Fᴴ * C) := rfl
    have e1 : Matrix.diagonal (fun i => ((s * dv i - s * τ : ℝ) : ℂ)) =
        Matrix.diagonal (fun i => ((s * dv i : ℝ) : ℂ)) - ((s * τ : ℝ) : ℂ) • 1 := by
      rw [Matrix.smul_one_eq_diagonal, Matrix.diagonal_sub]
      congr 1
      funext i
      push_cast
      ring
    have e2 : Dm * (Fᴴ * C) * M₀ * (Dm * (Fᴴ * C) * M₀)ᴴ =
        Dm * (Fᴴ * C) * (M₀ * M₀ᴴ) * (Dm * (Fᴴ * C))ᴴ := by
      rw [Matrix.conjTranspose_mul (Dm * (Fᴴ * C)) M₀]
      simp only [Matrix.mul_assoc]
    rw [e0, e1, hmain, e2, hM, hR, Matrix.mul_sub, Matrix.sub_mul]
    abel
  rw [hsplit]
  refine Matrix.PosSemidef.add (Matrix.PosSemidef.diagonal fun i => Complex.zero_le_real.2 ?_)
    (hRpos.mul_mul_conjTranspose_same _)
  have := mul_le_mul_of_nonneg_left (hdv i) hs
  linarith

end QD.M14Hopping
