module

public import QD.Defs.M1.Shifted
public import QD.Lib.Cplx

/-!
# Proposition 11.1: the continuation of a real conjugate pair stays real and nonnegative

proof of Proposition 5.9 ("Let `ι := τ'/τ`. The nonnegative matrix `(s' - s)XS` has norm `1 - ι` in the supremum norm with
weight `v`, by (5.19). Thus `𝒴` exists"). For a real conjugate pair (`Δ = 0`, `v > 0`, `X ≥ 0` entrywise, the Ward
identity `X(τSv) = v`) the matrix `A = δXS` (`0 ≤ δ < τ`) is nonnegative with `Av = (δ/τ)v`, so the Neumann series of
`(1 - A)⁻¹` has nonnegative terms; equivalently (the form used here) `(1 - A)⁻¹ ≥ 0` entrywise by the minimum principle for
`u/v` on each column. Hence the continuation `𝒴 = (1 - δXS)⁻¹X` is the image of a real matrix with nonnegative entries.
-/

@[expose] public section

open scoped Matrix

namespace QD.Propagation

open QD.Lib.Cplx

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- **The minimum principle.** If `A ≥ 0` entrywise, `v > 0` and `Av ≤ l v` with `l < 1`, and `1 - A` is invertible, then
`(1 - A)⁻¹ ≥ 0` entrywise. -/
lemma inv_one_sub_nonneg {A : Matrix Λ Λ ℝ} (hA : ∀ x y, 0 ≤ A x y) {v : Λ → ℝ} (hv : ∀ x, 0 < v x) {l : ℝ}
    (hl : l < 1) (hAv : ∀ x, (A *ᵥ v) x ≤ l * v x) (hU : IsUnit (1 - A)) : ∀ x y, 0 ≤ (1 - A)⁻¹ x y := by
  intro x₀ y
  by_contra hneg
  push Not at hneg
  set N := (1 - A)⁻¹ with hN
  have hmul : (1 - A) * N = 1 := Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hU)
  have hrow : ∀ x, N x y = (1 : Matrix Λ Λ ℝ) x y + ∑ z, A x z * N z y := by
    intro x
    have h := congrFun (congrFun hmul x) y
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.mul_apply] at h
    linarith only [h]
  obtain ⟨x₁, -, hmin⟩ := Finset.exists_min_image Finset.univ (fun x => N x y / v x) ⟨x₀, Finset.mem_univ _⟩
  set m := N x₁ y / v x₁ with hm_def
  have hm : m < 0 := (hmin x₀ (Finset.mem_univ _)).trans_lt (div_neg_of_neg_of_pos hneg (hv x₀))
  have hge : ∀ z, m * v z ≤ N z y := fun z => (le_div_iff₀ (hv z)).1 (hmin z (Finset.mem_univ _))
  have h1 : m * (A *ᵥ v) x₁ ≤ ∑ z, A x₁ z * N z y := by
    have e : (A *ᵥ v) x₁ = ∑ z, A x₁ z * v z := rfl
    rw [e, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    calc m * (A x₁ z * v z) = A x₁ z * (m * v z) := by ring
      _ ≤ A x₁ z * N z y := mul_le_mul_of_nonneg_left (hge z) (hA x₁ z)
  have h2 : (0 : ℝ) ≤ (1 : Matrix Λ Λ ℝ) x₁ y := by
    rw [Matrix.one_apply]
    split_ifs <;> norm_num
  have h3 : m * (l * v x₁) ≤ m * (A *ᵥ v) x₁ := mul_le_mul_of_nonpos_left (hAv x₁) hm.le
  have h4 : N x₁ y = m * v x₁ := by
    rw [hm_def, div_mul_cancel₀ _ (hv x₁).ne']
  have h5 : m * (l * v x₁) ≤ m * v x₁ := by
    rw [← h4, hrow x₁]
    linarith only [h1, h2, h3]
  have h6 : m * (l * v x₁) - m * v x₁ = (-m) * (1 - l) * v x₁ := by ring
  have h7 : 0 < (-m) * (1 - l) * v x₁ := mul_pos (mul_pos (by linarith only [hm]) (by linarith only [hl])) (hv x₁)
  linarith only [h5, h6, h7]

omit [DecidableEq Λ] in
/-- The Ward identity `X(Δ𝟙 + τSv) = v` at `Δ = 0` of real data, in real form: `τ X(Sv) = v`. -/
lemma ward_real {S X : Matrix Λ Λ ℝ} {τ : ℝ} {v : Λ → ℝ}
    (hw : WardPair S τ 0 (fun x => (v x : ℂ)) (cplx X)) : ∀ x, τ * (X *ᵥ (S *ᵥ v)) x = v x := by
  have e : (fun x => (0 : ℂ) + ((τ : ℂ) • (cplx S *ᵥ fun x => (v x : ℂ))) x) =
      fun x => (((τ • (S *ᵥ v)) x : ℝ) : ℂ) := by
    rw [cplx_mulVec]
    funext x
    simp
  have h := hw.1
  rw [e, cplx_mulVec] at h
  intro x
  have hx := congrFun h x
  rw [Complex.ofReal_inj, Matrix.mulVec_smul] at hx
  simpa using hx

/-- **The continuation of a real conjugate pair is real and nonnegative** (proof of Proposition 5.9): for `0 ≤ δ < τ`,
`v > 0`,
`X ≥ 0` entrywise with (5.19) at `Δ = 0`, `S ≥ 0` entrywise and the continuation inverse defined, the continuation
`(1 - δXS)⁻¹X` is the image of a real matrix with nonnegative entries. -/
theorem continuation_real_nonneg {S : Matrix Λ Λ ℝ} (hS : ∀ x y, 0 ≤ S x y) {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 ≤ δ)
    (hδ : δ < τ) {v : Λ → ℝ} (hv : ∀ x, 0 < v x) {X : Matrix Λ Λ ℝ} (hX : ∀ x y, 0 ≤ X x y)
    (hw : WardPair S τ 0 (fun x => (v x : ℂ)) (cplx X)) (hU : IsUnit (1 - (δ : ℂ) • (cplx X * cplx S))) :
    ∃ Y : Matrix Λ Λ ℝ, (∀ x y, 0 ≤ Y x y) ∧ cplx Y = continuation S δ (cplx X) := by
  set A : Matrix Λ Λ ℝ := δ • (X * S) with hA
  have hcA : cplx (1 - A) = 1 - (δ : ℂ) • (cplx X * cplx S) := by
    rw [cplx_sub, cplx_one, hA, cplx_smul, cplx_mul]
  refine ⟨(1 - A)⁻¹ * X, ?_, ?_⟩
  · have hAnn : ∀ x y, 0 ≤ A x y := by
      intro x y
      rw [hA, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
      exact mul_nonneg hδ0 (Finset.sum_nonneg fun z _ => mul_nonneg (hX x z) (hS z y))
    have hAv : ∀ x, (A *ᵥ v) x ≤ δ / τ * v x := by
      intro x
      have hw' := ward_real hw x
      have e : (A *ᵥ v) x = δ * (X *ᵥ (S *ᵥ v)) x := by
        rw [hA, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
        rfl
      rw [e]
      apply le_of_eq
      rw [← hw']
      field_simp
    have hUr : IsUnit (1 - A) := by
      have hd := (Matrix.isUnit_iff_isUnit_det _).1 (hcA ▸ hU : IsUnit (cplx (1 - A)))
      have e : (cplx (1 - A)).det = ((1 - A).det : ℂ) := (Complex.ofRealHom.map_det (1 - A)).symm
      rw [e, isUnit_iff_ne_zero, Complex.ofReal_ne_zero] at hd
      exact (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hd)
    have hN := inv_one_sub_nonneg hAnn hv ((div_lt_one hτ).2 hδ) hAv hUr
    intro x y
    rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ => mul_nonneg (hN x z) (hX z y)
  · rw [cplx_mul, ← cplx_inv, hcA]
    rfl

end QD.Propagation
