module

public import QD.Proofs.Rowslattice.CubeCut
public import QD.Defs.M13.Rows

/-!
# Proposition 18.2, piece (a): from vectors normalized by the form `U` to the operator norm of a block

Lemma 18.7 (is stated for `U(ψ₁) = U(ψ₂) = 1`) and the proof of Proposition 18.2 ("`U(ψ) ≤ C L^{ν₀} ‖ψ‖²`"). For
vectors at one site, `U(ψ) = Re ψ^* P ψ + j ‖ψ‖²` with the block `P = [Im G_{s_J}(E)]_{xx}` (`rowForm_cubeVecAt`). If a block `X`
has `|u^* X v| ≤ ε₀` whenever `U_x(u) = U_y(v) = 1`, and `0 ≤ Re u^* P u ≤ Λ ‖u‖²` at both sites, then `‖X‖ ≤ ε₀ (Λ + j)` (scale the
vectors; the form is homogeneous of degree two).
-/

@[expose] public section

open scoped Matrix ComplexConjugate

namespace QD.Rowslattice

variable {M : ℕ}

/-- The form `U` at one site: `Re u^* P u + j ‖u‖²`. -/
noncomputable def siteForm (P : Matrix (Fin M) (Fin M) ℂ) (j : ℝ) (u : Fin M → ℂ) : ℝ :=
  (star u ⬝ᵥ (P *ᵥ u)).re + j * (star u ⬝ᵥ u).re

lemma form_smul_real (P : Matrix (Fin M) (Fin M) ℂ) (t : ℝ) (u : Fin M → ℂ) :
    star ((t : ℂ) • u) ⬝ᵥ (P *ᵥ ((t : ℂ) • u)) = ((t ^ 2 : ℝ) : ℂ) * (star u ⬝ᵥ (P *ᵥ u)) := by
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

lemma siteForm_smul (P : Matrix (Fin M) (Fin M) ℂ) (j t : ℝ) (u : Fin M → ℂ) :
    siteForm P j ((t : ℂ) • u) = t ^ 2 * siteForm P j u := by
  have h1 := form_smul_real 1 t u
  rw [Matrix.one_mulVec, Matrix.one_mulVec] at h1
  rw [siteForm, siteForm, form_smul_real, h1, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma form_smul_smul (X : Matrix (Fin M) (Fin M) ℂ) (s t : ℝ) (u v : Fin M → ℂ) :
    star ((s : ℂ) • u) ⬝ᵥ (X *ᵥ ((t : ℂ) • v)) = ((s * t : ℝ) : ℂ) * (star u ⬝ᵥ (X *ᵥ v)) := by
  rw [star_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
    Complex.conj_ofReal]
  push_cast
  ring

/-- **Normalization**: the bound on `U`-normalized vectors at the two sites bounds the operator norm of the block. -/
lemma matOpNorm_le_of_siteForm (X Px Py : Matrix (Fin M) (Fin M) ℂ) {j Λ ε₀ : ℝ} (hj : 0 < j) (hΛ : 0 ≤ Λ) (hε₀ : 0 ≤ ε₀)
    (hPx : ∀ u, 0 ≤ (star u ⬝ᵥ (Px *ᵥ u)).re ∧ (star u ⬝ᵥ (Px *ᵥ u)).re ≤ Λ * (star u ⬝ᵥ u).re)
    (hPy : ∀ u, 0 ≤ (star u ⬝ᵥ (Py *ᵥ u)).re ∧ (star u ⬝ᵥ (Py *ᵥ u)).re ≤ Λ * (star u ⬝ᵥ u).re)
    (h : ∀ u v, siteForm Px j u = 1 → siteForm Py j v = 1 → ‖star u ⬝ᵥ (X *ᵥ v)‖ ≤ ε₀) :
    matOpNorm X ≤ ε₀ * (Λ + j) := by
  refine QD.Lib.OpNormBilin.matOpNorm_le_of_bilin X (by positivity) fun u v hu hv => ?_
  have hQ : ∀ (P : Matrix (Fin M) (Fin M) ℂ) (w : EuclideanSpace ℂ (Fin M)), ‖w‖ = 1 →
      (∀ u, 0 ≤ (star u ⬝ᵥ (P *ᵥ u)).re ∧ (star u ⬝ᵥ (P *ᵥ u)).re ≤ Λ * (star u ⬝ᵥ u).re) →
      j ≤ siteForm P j w.ofLp ∧ siteForm P j w.ofLp ≤ Λ + j := by
    intro P w hw hP
    have e : (star w.ofLp ⬝ᵥ w.ofLp).re = 1 := by rw [re_star_dotProduct_self, hw, one_pow]
    obtain ⟨h0, h1⟩ := hP w.ofLp
    rw [e, mul_one] at h1
    rw [siteForm, e, mul_one]
    constructor <;> linarith
  obtain ⟨hu0, hu1⟩ := hQ Px u hu hPx
  obtain ⟨hv0, hv1⟩ := hQ Py v hv hPy
  set Qu := siteForm Px j u.ofLp
  set Qv := siteForm Py j v.ofLp
  have hQu : 0 < Qu := hj.trans_le hu0
  have hQv : 0 < Qv := hj.trans_le hv0
  set su : ℝ := (√Qu)⁻¹
  set sv : ℝ := (√Qv)⁻¹
  have hsu : su ^ 2 * Qu = 1 := by
    rw [inv_pow, Real.sq_sqrt hQu.le, inv_mul_cancel₀ hQu.ne']
  have hsv : sv ^ 2 * Qv = 1 := by
    rw [inv_pow, Real.sq_sqrt hQv.le, inv_mul_cancel₀ hQv.ne']
  have key := h ((su : ℂ) • u.ofLp) ((sv : ℂ) • v.ofLp) (by rw [siteForm_smul, hsu]) (by rw [siteForm_smul, hsv])
  rw [form_smul_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at key
  have hsu0 : 0 < su := inv_pos.2 (Real.sqrt_pos.2 hQu)
  have hsv0 : 0 < sv := inv_pos.2 (Real.sqrt_pos.2 hQv)
  rw [abs_of_pos (mul_pos hsu0 hsv0)] at key
  have e2 : ‖star u.ofLp ⬝ᵥ (X *ᵥ v.ofLp)‖ ≤ ε₀ * (√Qu * √Qv) := by
    have e3 : su * sv * (√Qu * √Qv) = 1 := by
      simp only [su, sv]
      field_simp
    calc ‖star u.ofLp ⬝ᵥ (X *ᵥ v.ofLp)‖ = su * sv * ‖star u.ofLp ⬝ᵥ (X *ᵥ v.ofLp)‖ * (√Qu * √Qv) := by
          rw [mul_comm (su * sv), mul_assoc, e3, mul_one]
      _ ≤ ε₀ * (√Qu * √Qv) := mul_le_mul_of_nonneg_right key (by positivity)
  have e4 : √Qu * √Qv ≤ Λ + j := by
    rw [← Real.sqrt_mul hQu.le]
    calc √(Qu * Qv) ≤ √((Λ + j) * (Λ + j)) := Real.sqrt_le_sqrt (mul_le_mul hu1 hv1 hQv.le (by positivity))
      _ = Λ + j := Real.sqrt_mul_self (by positivity)
  exact e2.trans (mul_le_mul_of_nonneg_left e4 hε₀)

variable {Λ : Finset Site}

lemma block_one (x : Λ) : block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x x = 1 := by
  ext a b
  simp only [block, Matrix.one_apply, Prod.mk.injEq, true_and]

lemma block_conjTranspose (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block Gᴴ x y = (block G y x)ᴴ := by
  ext a b
  rfl

lemma block_sub (G G' : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (G - G') x y = block G x y - block G' x y := by
  ext a b
  rfl

lemma block_smul (c : ℂ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) : block (c • G) x y = c • block G x y := by
  ext a b
  rfl

lemma block_matImPart (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) : block (matImPart G) x x = matImPart (block G x x) := by
  rw [matImPart, matImPart, block_smul, block_sub, block_conjTranspose]

lemma cubeVecAt_support (x : Λ) (u : Fin M → ℂ) (a : Λ × Fin M) (ha : a.1 ≠ x) : cubeVecAt x u a = 0 := by
  rw [cubeVecAt]
  exact ite_eq_right ha

/-- The form `U = rowForm` of a vector at one site is the form `siteForm` of the block of `Im G`. -/
lemma rowForm_cubeVecAt (J : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (u : Fin M → ℂ) :
    rowForm J G (cubeVecAt x u) = siteForm (matImPart (block G x x)) (J ^ (-(1 / 10 ^ 10 : ℝ))) u := by
  have h1 := form_cubeVecAt (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x x u u
  rw [Matrix.one_mulVec, block_one, Matrix.one_mulVec] at h1
  rw [rowForm, siteForm, form_cubeVecAt, h1, block_matImPart]

end QD.Rowslattice
