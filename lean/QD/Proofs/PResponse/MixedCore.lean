module

public import QD.Proofs.PResponse.Mixed
public import QD.Proofs.PResponse.Solve
public import QD.Lib.PropagationShared
public import QD.Lib.ContinuationReverse

/-!
# Proposition 17.1: the vector estimate for the continuation at opposite signs (Steps 2-3)

proof of Proposition 17.1. At one pair of opposite signs, from the bounds of Lemma 16.5 (`‖𝓡‖_τ ≤ δ`, `‖T - 1‖ ≤ ½`,
`|ϖ - 1| ≤ ½`, `‖𝒞 - 𝒞ᵗ‖_τ ≤ ε₂`), of Lemma 17.3 (`‖T' - T‖ + |ϖ' - ϖ|_∞ ≤ d`, `‖𝒞' - α'diag(ϖ') - 𝒞‖_τ ≤ ε₁`),
of the parameters (`Re ζ ≥ a`, `|ζ| ≤ Z`, `|r²τα' - ζ| ≤ ε₄`) and the invertibility of the factors of the continuation:

`‖r^{-2}𝒴f - Tu‖₂ ≤ (16d/a + 48e/a² + (r²τ)⁻¹)‖f‖₂` and the same for `𝒴ᵗ`, where `u` solves the symmetric equation
`ℒu = Tᵗf` and `e = ε₁ + ε₂/2 + 3ε₄ + Zd ≤ a/4` (`mixed_vec_bound`).
-/

@[expose] public section

open scoped Matrix ENNReal

namespace QD.PResponse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The vector estimate from the equation of the continuation: if `τ𝒴f = κT'u' - f` whenever `𝒜u' = T'ᵗf`, with `𝒜`
coercive near `ℒ`, then `‖r^{-2}𝒴f - Tu‖₂ ≤ (16d/a + 48e/a² + κ⁻¹)‖f‖₂` (`κ = r²τ`). -/
theorem vec_bound_of_solve {κ : ℝ} {Φ : Matrix n n ℂ} (hκ : 0 < κ) (hΦ : ∀ f : n → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re)
    {L A T T' Y : Matrix n n ℂ} {a e d τ ρ : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hea : e ≤ a / 4)
    (hL : ∀ u, a / 2 * starNorm κ Φ u ^ 2 ≤ (star u ⬝ᵥ (L *ᵥ u)).re) (hY : FormBd κ Φ (A - L) e)
    (hT : matOpNorm T ≤ 2) (hd : matOpNorm (T' - T) ≤ d) (hd1 : d ≤ 1) (hρ : ρ * κ = τ) {u f : n → ℂ}
    (hu : L *ᵥ u = Tᵀ *ᵥ f)
    (hsolve : ∀ u', A *ᵥ u' = T'ᵀ *ᵥ f → (τ : ℂ) • (Y *ᵥ f) = (κ : ℂ) • (T' *ᵥ u') - f) :
    √(∑ x, ‖((ρ : ℂ) • (Y *ᵥ f) - T *ᵥ u) x‖ ^ 2) ≤ (16 * d / a + 48 * e / a ^ 2 + κ⁻¹) * √(∑ x, ‖f x‖ ^ 2) := by
  have hA : ∀ w, a / 4 * starNorm κ Φ w ^ 2 ≤ (star w ⬝ᵥ (A *ᵥ w)).re := fun w => by
    have h := re_ge_of_formBd hL hY w
    have := sq_nonneg (starNorm κ Φ w)
    nlinarith
  have hAu : IsUnit A := isUnit_of_coercive hκ.le hΦ (by linarith) hA
  set u' := A⁻¹ *ᵥ (T'ᵀ *ᵥ f) with hu'
  have hu'' : A *ᵥ u' = T'ᵀ *ᵥ f := by
    rw [hu', Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hAu),
      Matrix.one_mulVec]
  have hs := hsolve u' hu''
  have hκ0 : (κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hκ.ne'
  have e1 : (ρ : ℂ) • (Y *ᵥ f) - T *ᵥ u = (T' *ᵥ u' - T *ᵥ u) + (-(κ⁻¹ : ℂ)) • f := by
    have hρ' : (ρ : ℂ) = (κ : ℂ)⁻¹ * (τ : ℂ) := by
      rw [← hρ, Complex.ofReal_mul]
      field_simp
    rw [hρ', mul_smul, hs, smul_sub, smul_smul, inv_mul_cancel₀ hκ0, one_smul, neg_smul]
    abel
  rw [e1]
  refine (l2_add_le _ _).trans ?_
  have h1 := norm_sub_le_of_coercive hκ.le hΦ ha he hea hL hY hT hd hd1 hu hu''
  have h2 : √(∑ x, ‖((-(κ⁻¹ : ℂ)) • f) x‖ ^ 2) = κ⁻¹ * √(∑ x, ‖f x‖ ^ 2) := by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, norm_neg, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hκ.le, mul_pow, ← Finset.mul_sum]
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hκ.le)]
  rw [h2]
  linarith

variable {Λ : Finset Site}

/-- **Steps 2-3 at opposite signs** (proof of Proposition 17.1): `‖r^{-2}𝒴f - Tu‖₂` and `‖r^{-2}𝒴ᵗf - Tu‖₂`
are at most
`(16d/a + 48e/a² + (r²τ)⁻¹)‖f‖₂`; and `1 - τXS` is invertible (from `1 + τX(1 - S)` and the coercive `𝒞'`). -/
theorem mixed_vec_bound {S : Matrix Λ Λ ℝ} {Φ : Matrix Λ Λ ℂ} (hΦ : ∀ f : Λ → ℂ, 0 ≤ (star f ⬝ᵥ (Φ *ᵥ f)).re)
    (hstar : ∀ f : Λ → ℂ, QD.Lib.RelNormForms.formLen Φ (star f) = QD.Lib.RelNormForms.formLen Φ f)
    {r τ : ℝ} (hr : 0 < r) (hτ : 0 < τ) {X T T' C : Matrix Λ Λ ℂ} {α ζ : ℂ} {a d δ ε₁ ε₂ ε₄ Z : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hζ : a ≤ ζ.re) (hZ : ‖ζ‖ ≤ Z) (hα : ‖((r ^ 2 * τ : ℝ) : ℂ) * α - ζ‖ ≤ ε₄)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hR : relNorm Φ (symPart C - Φ) ≤ ENNReal.ofReal δ)
    (hT1 : matOpNorm (T - 1) ≤ 1 / 2) (hϖ1 : ∀ x, ‖transposeSum T x - 1‖ ≤ 1 / 2)
    (hϖim : ∀ x, (transposeSum T x).im = 0) (hε₂ : 0 ≤ ε₂) (hCC : relNorm Φ (C - Cᵀ) ≤ ENNReal.ofReal ε₂)
    (hd : matOpNorm (T' - T) + (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d) (hd1 : d ≤ 1 / 4)
    (hε₁ : 0 ≤ ε₁)
    (hC' : relNorm Φ (comparisonC T' (transfer S τ X) - α • Matrix.diagonal (transposeSum T') - C) ≤
      ENNReal.ofReal ε₁)
    (he : ε₁ + ε₂ / 2 + 3 * ε₄ + Z * d ≤ a / 4)
    (hN : IsUnit (1 + (τ : ℂ) • (X * (1 - cplx S)))) {f u : Λ → ℂ}
    (hu : (((r ^ 2 * τ : ℝ) : ℂ) • symPart C + ζ • Matrix.diagonal (transposeSum T)) *ᵥ u = Tᵀ *ᵥ f) :
    IsUnit (1 - (τ : ℂ) • (X * cplx S)) ∧
    √(∑ x, ‖((((r ^ (-2 : ℤ) : ℝ) : ℂ)) • (continuation S τ X *ᵥ f) - T *ᵥ u) x‖ ^ 2) ≤
        (16 * d / a + 48 * (ε₁ + ε₂ / 2 + 3 * ε₄ + Z * d) / a ^ 2 + (r ^ 2 * τ)⁻¹) * √(∑ x, ‖f x‖ ^ 2) ∧
      √(∑ x, ‖((((r ^ (-2 : ℤ) : ℝ) : ℂ)) • ((continuation S τ X)ᵀ *ᵥ f) - T *ᵥ u) x‖ ^ 2) ≤
        (16 * d / a + 48 * (ε₁ + ε₂ / 2 + 3 * ε₄ + Z * d) / a ^ 2 + (r ^ 2 * τ)⁻¹) * √(∑ x, ‖f x‖ ^ 2) := by
  set κ := r ^ 2 * τ with hκdef
  have hκ : 0 < κ := mul_pos (pow_pos hr 2) hτ
  set e := ε₁ + ε₂ / 2 + 3 * ε₄ + Z * d with hedef
  have hsup0 : 0 ≤ ⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖ := Real.iSup_nonneg fun _ => norm_nonneg _
  have hm0 : 0 ≤ matOpNorm (T' - T) := by unfold matOpNorm; exact norm_nonneg _
  have hsup' : (⨆ x : Λ, ‖transposeSum T' x - transposeSum T x‖) ≤ d := by linarith
  have hsup : ∀ x, ‖transposeSum T' x - transposeSum T x‖ ≤ d := fun x =>
    (le_ciSup (Set.finite_range fun x : Λ => ‖transposeSum T' x - transposeSum T x‖).bddAbove x).trans hsup'
  have hd' : matOpNorm (T' - T) ≤ d := by linarith
  have hd0 : 0 ≤ d := (by unfold matOpNorm; exact norm_nonneg _ : 0 ≤ matOpNorm (T' - T)).trans hd'
  have hT : matOpNorm T ≤ 2 := by
    have := matOpNorm_le_sub_add T 1
    have := QD.Lib.ContinuationReverse.matOpNorm_one_le (n := Λ)
    linarith
  have hT'u : IsUnit T' := by
    refine QD.Lib.PropagationShared.isUnit_of_norm_sub_one_le (q := 3 / 4) ?_ (by norm_num)
    have := matOpNorm_le_sub_add (T' - 1) (T - 1)
    rw [sub_sub_sub_cancel_right] at this
    change matOpNorm (T' - 1) ≤ 3 / 4
    linarith
  have hϖ' : ∀ x, ‖transposeSum T' x‖ ≤ 3 := fun x => by
    have h1 := norm_le_norm_add_norm_sub' (transposeSum T x) 1
    have h2 := norm_le_norm_add_norm_sub' (transposeSum T' x) (transposeSum T x)
    have := hϖ1 x
    have := hsup x
    rw [norm_one] at h1
    linarith
  have hZ0 : 0 ≤ Z := (norm_nonneg _).trans hZ
  have hε₄ : 0 ≤ ε₄ := (norm_nonneg _).trans hα
  have he0 : 0 ≤ e := by positivity
  set L := ((κ : ℝ) : ℂ) • symPart C + ζ • Matrix.diagonal (transposeSum T) with hLdef
  have hϖ : ∀ x, (transposeSum T x).im = 0 ∧ 1 / 2 ≤ (transposeSum T x).re := fun x => by
    refine ⟨hϖim x, ?_⟩
    have h1 := Complex.abs_re_le_norm (transposeSum T x - 1)
    rw [Complex.sub_re, Complex.one_re] at h1
    linarith [neg_abs_le ((transposeSum T x).re - 1), hϖ1 x]
  have hL : ∀ w, a / 2 * starNorm κ Φ w ^ 2 ≤ (star w ⬝ᵥ (L *ᵥ w)).re := fun w =>
    re_cube_ge hκ.le hΦ hδ0 hδ hR hϖ ha ha1 hζ w
  set C' := comparisonC T' (transfer S τ X) with hC'def
  have hY : FormBd κ Φ (((κ : ℝ) : ℂ) • C' - L) e :=
    formBd_perturb hκ.le hΦ hε₁ hε₂ hd0 hC' hCC hsup hϖ' hα hZ
  have hYt : FormBd κ Φ (((κ : ℝ) : ℂ) • C'ᵀ - L) e := by
    have h := formBd_transpose hΦ hstar hY
    have hLt : Lᵀ = L := cube_transpose C ζ (transposeSum T)
    rwa [Matrix.transpose_sub, Matrix.transpose_smul, hLt] at h
  have hρ : r ^ (-2 : ℤ) * κ = τ := by
    rw [hκdef, ← mul_assoc, zpow_neg, zpow_two, ← pow_two, inv_mul_cancel₀ (pow_pos hr 2).ne', one_mul]
  have hρ' : ((r ^ (-2 : ℤ) : ℝ)) * κ = τ := hρ
  have hA : IsUnit (1 - (τ : ℂ) • (X * cplx S)) := by
    have hcoer : ∀ w, a / 4 * starNorm κ Φ w ^ 2 ≤ (star w ⬝ᵥ ((((κ : ℝ) : ℂ) • C') *ᵥ w)).re := fun w => by
      have h := re_ge_of_formBd hL hY w
      have := sq_nonneg (starNorm κ Φ w)
      nlinarith
    have hCu : IsUnit (((κ : ℝ) : ℂ) • C') := isUnit_of_coercive hκ.le hΦ (by linarith) hcoer
    have hC'u : IsUnit C'.det := by
      have h := (Matrix.isUnit_iff_isUnit_det _).1 hCu
      rw [Matrix.det_smul] at h
      exact isUnit_of_mul_isUnit_right h
    have hFu : IsUnit (transfer S τ X).det := by
      rw [hC'def, comparisonC, Matrix.det_mul, Matrix.det_mul] at hC'u
      exact isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hC'u)
    have e : 1 - (τ : ℂ) • (X * cplx S) = (1 + (τ : ℂ) • (X * (1 - cplx S))) * transfer S τ X := by
      rw [QD.Lib.TransferSums.transfer_eq_factor S τ X hN, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hN), Matrix.one_mul]
    rw [e]
    exact hN.mul ((Matrix.isUnit_iff_isUnit_det _).2 hFu)
  refine ⟨hA, ?_, ?_⟩
  · refine vec_bound_of_solve hκ hΦ ha he0 (by linarith) hL hY hT hd' (by linarith) hρ' hu fun u' hu' => ?_
    refine tau_continuation_mulVec hN hA hT'u ?_
    rw [← hu', Matrix.smul_mulVec]
  · refine vec_bound_of_solve hκ hΦ ha he0 (by linarith) hL hYt hT hd' (by linarith) hρ' hu fun u' hu' => ?_
    refine tau_continuation_transpose_mulVec hN hA hT'u ?_
    rw [← hu', Matrix.smul_mulVec]

end QD.PResponse
