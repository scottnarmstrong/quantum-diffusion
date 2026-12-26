module

public import QD.Proofs.PResponse.Coercive
public import QD.Proofs.PResponse.Normalize
public import QD.Defs.M11.Cube

/-!
# Proposition 17.1: the perturbation bound and the comparison of the two solutions (Steps 2-3, opposite signs)

proof of Proposition 17.1.

* `formBd_perturb` (17.16)-(17.17): `r²τ𝒞' - ℒ` splits into `r²τ(𝒞' - α'diag(ϖ') - 𝒞)`,
  `½r²τ(𝒞 - 𝒞ᵗ)`, `(r²τα' - ζ)diag(ϖ')` and `ζ diag(ϖ' - ϖ)`, each bounded in the form norm.
* `cube_transpose`: `ℒ = r²τ𝒞_s + ζ diag(ϖ)` is symmetric.
* `norm_sub_le_of_coercive` (Step 3 ): if `ℒu = Tᵗf`, `𝒜u' = T'ᵗf`, `ℒ` is `½a`-coercive and
  `‖𝒜 - ℒ‖_* ≤ e ≤ ¼a`, `‖T‖ ≤ 2`, `‖T' - T‖ ≤ d ≤ 1`, then `‖T'u' - Tu‖₂ ≤ (16d/a + 48e/a²)‖f‖₂`.
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.PResponse

variable {n : Type*} [Fintype n] {κ : ℝ} {Φ : Matrix n n ℂ}

lemma formBd_smul {Y : Matrix n n ℂ} {e : ℝ} (h : FormBd κ Φ Y e) (c : ℂ) : FormBd κ Φ (c • Y) (‖c‖ * e) :=
  fun f w => by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, norm_mul]
    have := h f w
    have := norm_nonneg c
    calc ‖c‖ * ‖star f ⬝ᵥ (Y *ᵥ w)‖ ≤ ‖c‖ * (e * starNorm κ Φ f * starNorm κ Φ w) := by gcongr
      _ = ‖c‖ * e * starNorm κ Φ f * starNorm κ Φ w := by ring

/-- The triangle inequality for the `ℓ²` norm. -/
lemma l2_add_le (φ ψ : n → ℂ) :
    √(∑ x, ‖(φ + ψ) x‖ ^ 2) ≤ √(∑ x, ‖φ x‖ ^ 2) + √(∑ x, ‖ψ x‖ ^ 2) := by
  have h := norm_add_le (WithLp.toLp 2 φ : EuclideanSpace ℂ n) (WithLp.toLp 2 ψ)
  rw [← WithLp.toLp_add, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h
  simpa using h

variable [DecidableEq n]

/-- `‖T'‖ ≤ ‖T' - T‖ + ‖T‖`. -/
lemma matOpNorm_le_sub_add (T' T : Matrix n n ℂ) : matOpNorm T' ≤ matOpNorm (T' - T) + matOpNorm T := by
  unfold matOpNorm
  conv_lhs => rw [← sub_add_cancel T' T]
  rw [map_add]
  exact norm_add_le _ _

/-- **Step 3** (proof of Proposition 17.1): comparison of the solutions `u` of `ℒu = Tᵗf` and `u'` of
`𝒜u' = T'ᵗf`. -/
theorem norm_sub_le_of_coercive {κ : ℝ} {Φ : Matrix n n ℂ} (hκ : 0 ≤ κ)
    (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) {L A T T' : Matrix n n ℂ} {a e d : ℝ} (ha : 0 < a)
    (he : 0 ≤ e) (hea : e ≤ a / 4)
    (hL : ∀ u, a / 2 * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ (L *ᵥ u)).re) (hY : FormBd κ Φ (A - L) e)
    (hT : matOpNorm T ≤ 2) (hd : matOpNorm (T' - T) ≤ d) (hd1 : d ≤ 1) {u u' f : n → ℂ} (hu : L *ᵥ u = Tᵀ *ᵥ f)
    (hu' : A *ᵥ u' = T'ᵀ *ᵥ f) :
    √(∑ x, ‖(T' *ᵥ u' - T *ᵥ u) x‖ ^ 2) ≤ (16 * d / a + 48 * e / a ^ 2) * √(∑ x, ‖f x‖ ^ 2) := by
  set nf := √(∑ x, ‖f x‖ ^ 2) with hnf
  have hnf0 : 0 ≤ nf := Real.sqrt_nonneg _
  have hd0 : 0 ≤ d := (by unfold matOpNorm; exact norm_nonneg _ : 0 ≤ matOpNorm (T' - T)).trans hd
  have hA : ∀ w, a / 4 * starNorm κ Φ w ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re := fun w => by
    have h := re_ge_of_formBd hL hY w
    have := sq_nonneg (starNorm κ Φ w)
    nlinarith
  -- `|u|_* ≤ 4‖f‖/a`
  have hZ : FormBd κ Φ (0 : Matrix n n ℂ) 0 := fun f w => by simp
  have hu1 : starNorm κ Φ u ≤ 4 * nf / a := by
    have h := starNorm_le_of_eq hκ hΦ (by linarith) le_rfl hL hZ (v := u) (b := Tᵀ *ᵥ f) (w := 0)
      (by rw [hu, Matrix.zero_mulVec, sub_zero])
    have h2 := QD.Lib.ResponseForms.sqrt_sum_mulVec_le Tᵀ f
    rw [matOpNorm_transpose] at h2
    refine h.trans ?_
    rw [zero_mul, add_zero, div_le_div_iff₀ (by linarith) ha]
    have h3 := mul_le_mul_of_nonneg_right hT hnf0
    nlinarith
  -- `|u' - u|_* ≤ (4d + 16e/a)‖f‖/a`
  have hv1 : starNorm κ Φ (u' - u) ≤ (4 * d + 16 * e / a) * nf / a := by
    have hv : A *ᵥ (u' - u) = (T' - T)ᵀ *ᵥ f - (A - L) *ᵥ u := by
      rw [Matrix.mulVec_sub, hu', Matrix.sub_mulVec, hu, Matrix.transpose_sub, Matrix.sub_mulVec]
      abel
    have h := starNorm_le_of_eq hκ hΦ (by linarith) he hA hY hv
    have h2 := QD.Lib.ResponseForms.sqrt_sum_mulVec_le (T' - T)ᵀ f
    rw [matOpNorm_transpose] at h2
    refine h.trans ?_
    rw [div_le_div_iff₀ (by linarith) ha]
    have h3 : e * starNorm κ Φ u ≤ e * (4 * nf / a) := mul_le_mul_of_nonneg_left hu1 he
    have h4 : e * (4 * nf / a) * a = 4 * e * nf := by field_simp
    have h5 : (4 * d + 16 * e / a) * nf * (a / 4) = d * nf * a + 4 * e * nf := by field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_right hd hnf0]
  have hu0 := l2_le_starNorm hκ hΦ u
  have hv0 := l2_le_starNorm hκ hΦ (u' - u)
  have e1 : T' *ᵥ u' - T *ᵥ u = (T' - T) *ᵥ u + T' *ᵥ (u' - u) := by
    rw [Matrix.mulVec_sub, Matrix.sub_mulVec]
    abel
  have hT' : matOpNorm T' ≤ 3 := by
    have := matOpNorm_le_sub_add T' T
    linarith
  rw [e1]
  have k1 := QD.Lib.ResponseForms.sqrt_sum_mulVec_le (T' - T) u
  have k2 := QD.Lib.ResponseForms.sqrt_sum_mulVec_le T' (u' - u)
  have k3 := l2_add_le ((T' - T) *ᵥ u) (T' *ᵥ (u' - u))
  have m0 : 0 ≤ matOpNorm T' := by unfold matOpNorm; exact norm_nonneg _
  have s1 : matOpNorm (T' - T) * √(∑ x, ‖u x‖ ^ 2) ≤ d * (4 * nf / a) :=
    mul_le_mul hd (hu0.trans hu1) (Real.sqrt_nonneg _) hd0
  have s2 : matOpNorm T' * √(∑ x, ‖(u' - u) x‖ ^ 2) ≤ 3 * ((4 * d + 16 * e / a) * nf / a) :=
    mul_le_mul hT' (hv0.trans hv1) (Real.sqrt_nonneg _) (by norm_num)
  have s3 : d * (4 * nf / a) + 3 * ((4 * d + 16 * e / a) * nf / a) ≤ (16 * d / a + 48 * e / a ^ 2) * nf := by
    have : d * (4 * nf / a) + 3 * ((4 * d + 16 * e / a) * nf / a) = (16 * d / a + 48 * e / a ^ 2) * nf := by
      field_simp
      ring
    exact this.le
  linarith

/-- `ℒ = κ𝒞_s + ζ diag(ϖ)` is symmetric. -/
lemma cube_transpose {κ : ℝ} {Λ : Finset Site} (C : Matrix Λ Λ ℂ) (ζ : ℂ) (ϖ : Λ → ℂ) :
    (((κ : ℝ) : ℂ) • symPart C + ζ • Matrix.diagonal ϖ)ᵀ = ((κ : ℝ) : ℂ) • symPart C + ζ • Matrix.diagonal ϖ := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.diagonal_transpose, symPart,
    Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm Cᵀ]

/-- **(17.16)-(17.17)** (proof of Proposition 17.1): the form norm of `κ𝒞' - ℒ`. -/
theorem formBd_perturb {Λ : Finset Site} {κ : ℝ} {Φ : Matrix Λ Λ ℂ} (hκ : 0 ≤ κ)
    (hΦ : ∀ f : Λ → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re) {C C' : Matrix Λ Λ ℂ} {ϖ ϖ' : Λ → ℂ} {α ζ : ℂ} {ε₁ ε₂ ε₃ ε₄ Z : ℝ} (h₁ : 0 ≤ ε₁) (h₂ : 0 ≤ ε₂) (h₃ : 0 ≤ ε₃)
    (hC' : relNorm Φ (C' - α • Matrix.diagonal ϖ' - C) ≤ ENNReal.ofReal ε₁)
    (hC : relNorm Φ (C - Cᵀ) ≤ ENNReal.ofReal ε₂) (hϖ : ∀ x, ‖ϖ' x - ϖ x‖ ≤ ε₃) (hϖ' : ∀ x, ‖ϖ' x‖ ≤ 3)
    (hα : ‖((κ : ℝ) : ℂ) * α - ζ‖ ≤ ε₄) (hζ : ‖ζ‖ ≤ Z) :
    FormBd κ Φ (((κ : ℝ) : ℂ) • C' - (((κ : ℝ) : ℂ) • symPart C + ζ • Matrix.diagonal ϖ))
      (ε₁ + ε₂ / 2 + 3 * ε₄ + Z * ε₃) := by
  have e : ((κ : ℝ) : ℂ) • C' - (((κ : ℝ) : ℂ) • symPart C + ζ • Matrix.diagonal ϖ) =
      ((κ : ℝ) : ℂ) • (C' - α • Matrix.diagonal ϖ' - C) + (1 / 2 : ℂ) • (((κ : ℝ) : ℂ) • (C - Cᵀ)) +
        (((κ : ℝ) : ℂ) * α - ζ) • Matrix.diagonal ϖ' + ζ • Matrix.diagonal (ϖ' - ϖ) := by
    have hd : Matrix.diagonal (ϖ' - ϖ) = Matrix.diagonal ϖ' - Matrix.diagonal ϖ := by
      ext i j
      by_cases h : i = j <;> simp [h]
    rw [symPart, hd]
    module
  rw [e]
  have b1 := formBd_smul_of_relNorm hκ h₁ hC'
  have b2 := formBd_smul (formBd_smul_of_relNorm hκ h₂ hC) (1 / 2 : ℂ)
  have b3 := formBd_smul (formBd_diagonal hκ hΦ (by norm_num) hϖ') (((κ : ℝ) : ℂ) * α - ζ)
  have b4 := formBd_smul (formBd_diagonal hκ hΦ h₃ (fun x => by simpa using hϖ x)) ζ
  refine formBd_mono (formBd_add (formBd_add (formBd_add b1 b2) b3) b4) ?_
  have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [hn]
  have := norm_nonneg (((κ : ℝ) : ℂ) * α - ζ)
  have := norm_nonneg ζ
  nlinarith

end QD.PResponse
