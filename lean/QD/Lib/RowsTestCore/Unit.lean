module

public import QD.Lib.RowsTestCore.Algebra
public import QD.Lib.DiagonalForms

/-!
# Lemma 18.6: inputs at one site and the regularized form `U`

An input supported at the site `x` is `atSite x v` for `v ∈ ℂ^M`. When `R⁻¹ ⪯ Im G_{xx} ⪯ R` (the crude bounds at `s_J`):
* `U(ψ) = 1` forces `‖ψ‖² ≤ R` (`sq_le_of_rowForm_eq_one`; the paper's `‖ψ‖² ≤ J^{10^{-10}}`, here with `R = J^{ν₀}`);
* a unit `ψ` has `R⁻¹ ≤ U(ψ) ≤ R + 1` (`rowForm_le_of_unit`, `rowForm_pos_of_unit`);
* `rowVector_rescale`: the row of unit inputs is `√U₂ √U₁` times the row of the inputs rescaled to `U = 1`.
Also the forms of supported inputs: `form_atSite` reduces `⟨ψ₂, Q ψ₁⟩` to the block `Q_{x₀ y}`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate

namespace QD.Lib.RowsTestCore

open QD.Lib.DiagonalForms (atSite)

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- An input supported at a site is the vector of its coordinates placed there. -/
lemma eq_atSite {ψ : Λ × Fin M → ℂ} {x : Λ} (h : ∀ a : Λ × Fin M, a.1 ≠ x → ψ a = 0) :
    ψ = atSite x (fun o => ψ (x, o)) := by
  funext p
  unfold atSite
  split_ifs with hp
  · rw [← hp]
  · exact h p hp

/-- The form of inputs at two sites is the form of the block. -/
lemma form_atSite (Q : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x y : Λ) (v w : Fin M → ℂ) :
    star (atSite x v) ⬝ᵥ (Q *ᵥ atSite y w) = star v ⬝ᵥ (block Q x y *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, atSite, Pi.star_apply, block]
  rw [Finset.sum_eq_single x]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [ite_eq_left_iff.2 (fun h => absurd rfl h)]
    congr 1
    rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h
      exact absurd (Finset.mem_univ y) h
  · intro b _ hb
    simp [hb]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma norm_sq_atSite (x : Λ) (v : Fin M → ℂ) : ∑ a, ‖atSite x v a‖ ^ 2 = ∑ o, ‖v o‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x]
  · simp [atSite]
  · intro y _ hy
    simp [atSite, hy]
  · intro h
    exact absurd (Finset.mem_univ x) h

lemma re_dot_self (v : Fin M → ℂ) : (star v ⬝ᵥ v).re = ∑ o, ‖v o‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- The regularized form of an input at a site, through the diagonal block. -/
lemma rowForm_atSite (J : ℝ) (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (x : Λ) (v : Fin M → ℂ) :
    rowForm J G (atSite x v) =
      (star v ⬝ᵥ (matImPart (block G x x) *ᵥ v)).re + J ^ (-(1 / 10 ^ 10 : ℝ)) * ∑ o, ‖v o‖ ^ 2 := by
  unfold rowForm
  have h1 := form_atSite (matImPart G) x x v v
  have h2 := form_atSite 1 x x v v
  rw [Matrix.one_mulVec] at h2
  rw [h1, h2, QD.Lib.DiagonalForms.block_matImPart]
  congr 2
  have : block (1 : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) x x = 1 := by
    ext a b
    simp [block, Matrix.one_apply]
  rw [this, Matrix.one_mulVec, re_dot_self]

/-- The crude bounds on the imaginary part of a diagonal block bound its form. -/
lemma form_block_bounds {B : Matrix (Fin M) (Fin M) ℂ} {R : ℝ}
    (hlo : Matrix.PosSemidef (matImPart B - ((R⁻¹ : ℝ) : ℂ) • 1)) (hhi : Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart B))
    (v : Fin M → ℂ) :
    R⁻¹ * ∑ o, ‖v o‖ ^ 2 ≤ (star v ⬝ᵥ (matImPart B *ᵥ v)).re ∧
      (star v ⬝ᵥ (matImPart B *ᵥ v)).re ≤ R * ∑ o, ‖v o‖ ^ 2 := by
  have h1 := (Complex.nonneg_iff.1 (hlo.dotProduct_mulVec_nonneg v)).1
  have h2 := (Complex.nonneg_iff.1 (hhi.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, re_dot_self] at h1 h2
  constructor <;> linarith

/-- `U(ψ) = 1` at a site forces `‖ψ‖² ≤ R`. -/
lemma sq_le_of_rowForm_eq_one {J R : ℝ} (hJ : 0 < J) (hR : 0 < R) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x : Λ}
    (hlo : Matrix.PosSemidef (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1)) (v : Fin M → ℂ)
    (hU : rowForm J G (atSite x v) = 1) : ∑ o, ‖v o‖ ^ 2 ≤ R := by
  rw [rowForm_atSite] at hU
  have h1 := (Complex.nonneg_iff.1 (hlo.dotProduct_mulVec_nonneg v)).1
  rw [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, re_dot_self] at h1
  have hN : 0 ≤ ∑ o, ‖v o‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hJe : 0 ≤ J ^ (-(1 / 10 ^ 10 : ℝ)) := Real.rpow_nonneg hJ.le _
  have h3 : R⁻¹ * ∑ o, ‖v o‖ ^ 2 ≤ 1 := by nlinarith
  rwa [inv_mul_le_iff₀ hR, mul_one] at h3

/-- A unit input at a site has `R⁻¹ ≤ U(ψ) ≤ R + 1`. -/
lemma rowForm_bounds_of_unit {J R : ℝ} (hJ : 1 ≤ J) {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {x : Λ}
    (hlo : Matrix.PosSemidef (matImPart (block G x x) - ((R⁻¹ : ℝ) : ℂ) • 1))
    (hhi : Matrix.PosSemidef (((R : ℝ) : ℂ) • 1 - matImPart (block G x x))) (v : Fin M → ℂ) (hv : ∑ o, ‖v o‖ ^ 2 = 1) :
    R⁻¹ ≤ rowForm J G (atSite x v) ∧ rowForm J G (atSite x v) ≤ R + 1 := by
  rw [rowForm_atSite, hv]
  obtain ⟨h1, h2⟩ := form_block_bounds hlo hhi v
  rw [hv, mul_one] at h1 h2
  have hJe : 0 ≤ J ^ (-(1 / 10 ^ 10 : ℝ)) := Real.rpow_nonneg (zero_le_one.trans hJ) _
  have hJe1 : J ^ (-(1 / 10 ^ 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ (by norm_num)
  constructor <;> linarith

/-- Rescaling to `U = 1`: with `c = √U`, `ψ = c (c⁻¹ ψ)` and `U(c⁻¹ψ) = 1`. -/
lemma rowForm_rescale {J : ℝ} {G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {ψ : Λ × Fin M → ℂ} (hU : 0 < rowForm J G ψ) :
    rowForm J G (((√(rowForm J G ψ))⁻¹ : ℝ) • ψ) = 1 := by
  have e : (((√(rowForm J G ψ))⁻¹ : ℝ) • ψ) = (((√(rowForm J G ψ))⁻¹ : ℝ) : ℂ) • ψ := by
    funext a
    simp [Complex.real_smul]
  rw [e, rowForm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), inv_pow,
    Real.sq_sqrt hU.le, inv_mul_cancel₀ hU.ne']

lemma smul_rescale {u : ℝ} (hu : 0 < u) (ψ : Λ × Fin M → ℂ) : ψ = ((√u : ℝ) : ℂ) • (((√u)⁻¹ : ℝ) • ψ) := by
  funext a
  have h : (√u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hu).ne'
  simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv]
  field_simp

/-- **The row of unit inputs from the row of inputs with `U = 1`**: `‖Y(ψ₂, ψ₁)‖₂ = √U₂ √U₁ ‖Y(ψ₂', ψ₁')‖₂`. -/
lemma rowVector_rescale (G₂ G₁ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) {u₂ u₁ : ℝ} (hu₂ : 0 < u₂) (hu₁ : 0 < u₁)
    (ψ₂ ψ₁ : Λ × Fin M → ℂ) :
    √(∑ x, ‖rowVector G₂ G₁ ψ₂ ψ₁ x‖ ^ 2) =
      √u₂ * √u₁ * √(∑ x, ‖rowVector G₂ G₁ (((√u₂)⁻¹ : ℝ) • ψ₂) (((√u₁)⁻¹ : ℝ) • ψ₁) x‖ ^ 2) := by
  conv_lhs => rw [smul_rescale hu₂ ψ₂, smul_rescale hu₁ ψ₁, rowVector_smul]
  simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, Complex.conj_ofReal, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [← mul_pow, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end QD.Lib.RowsTestCore
