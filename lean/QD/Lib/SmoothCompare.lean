module

public import QD.Lib.SmoothForm
public import QD.Lib.CellAverage
public import QD.Lib.DirichletForms
public import QD.Lib.SiteTrace
public import QD.Lib.WardContinuation
public import QD.Lib.WardIdentity

/-!
# Library: the difference `𝒞⁰ - Φ`

proof of Lemma 14.11: the zero row and column sums of `𝒞 - Φ` (Ward identity) and its bound in the `Φ` norms
(relative error, transform and (5.45)).
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator ENNReal

open QD.Lib.RelNormForms

namespace QD.Lib.Smooth

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ} {S : Matrix Λ Λ ℝ}

/-- (5.19) at a real energy: `X⁺ τ S v = v = X⁺ᵗ τ S v`, `v = Im g`. -/
lemma ward_pair {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hH : H.IsHermitian) {s E : ℝ} {g : Λ → ℂ}
    (hbr : IsPositiveBranch H S s E g) :
    WardPair S (1 - s) 0 (fun x => ((g x).im : ℂ))
      (twoRes (shiftedResolvent H S s E g) (shiftedResolvent H S s E g)ᴴ) := by
  obtain ⟨-, ⟨hu, hg⟩, -, -⟩ := hbr
  set A := shiftedArg H S s E g with hA
  set G := shiftedResolvent H S s E g with hG
  have hGA : G = A⁻¹ := rfl
  set d : Λ → ℝ := fun x => (1 - s) * (S *ᵥ fun y => (g y).im) x with hd
  have hAd : A - Aᴴ = (-(2 * Complex.I)) • orbDiag (fun x => ((d x : ℝ) : ℂ)) := by
    have h1 : Aᴴ = H - (E : ℂ) • 1 - ((1 - s : ℝ) : ℂ) • orbDiag (fun x => conj ((cplx S *ᵥ g) x)) := by
      rw [hA, shiftedArg, Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hH.eq]
      simp only [Complex.star_def, Complex.conj_ofReal, orbDiag, Matrix.diagonal_conjTranspose, Pi.star_def]
    have h2 : ∀ x, (cplx S *ᵥ g) x - conj ((cplx S *ᵥ g) x) = 2 * Complex.I * (((S *ᵥ fun y => (g y).im) x : ℝ) : ℂ) := by
      intro x
      rw [Complex.sub_conj]
      have : ((cplx S *ᵥ g) x).im = (S *ᵥ fun y => (g y).im) x := by
        rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct, Complex.im_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [cplx, Matrix.map_apply, Complex.im_ofReal_mul]
      rw [this]
      push_cast
      ring
    rw [h1, hA, shiftedArg]
    ext p q
    simp only [Matrix.sub_apply, Matrix.smul_apply, orbDiag, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with hpq
    · have h3 := h2 p.1
      simp only [hd]
      push_cast
      linear_combination (-(1 - (s : ℂ))) * h3
    · ring
  have hw := QD.Lib.ward_matrix A d hu hAd
  have htr : ∀ x, siteTrace Gᴴ x = conj (g x) := by
    intro x
    rw [hg x, siteTrace, siteTrace, map_mul, map_inv₀, Complex.conj_natCast, map_sum]
    rfl
  have him : ∀ x, siteTrace (matImPart G) x = (((g x).im : ℝ) : ℂ) := by
    intro x
    have h1 : siteTrace (matImPart G) x = (2 * Complex.I)⁻¹ * (siteTrace G x - siteTrace Gᴴ x) := by
      simp only [siteTrace, matImPart, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib]
      ring
    rw [h1, ← hg x, htr, Complex.sub_conj, inv_mul_eq_iff_eq_mul₀ (by simp [Complex.I_ne_zero])]
    push_cast
    ring
  have hdv : (fun x => ((d x : ℝ) : ℂ)) =
      fun x => 0 + (((1 - s : ℝ) : ℂ) • (cplx S *ᵥ fun y => (((g y).im : ℝ) : ℂ))) x := by
    funext x
    have h1 : (cplx S *ᵥ fun y => (((g y).im : ℝ) : ℂ)) x = (((S *ᵥ fun y => (g y).im) x : ℝ) : ℂ) := by
      simp only [Matrix.mulVec, dotProduct, cplx, Matrix.map_apply, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [zero_add, Pi.smul_apply, h1, smul_eq_mul, hd, Complex.ofReal_mul]
  unfold WardPair
  rw [← hdv]
  constructor
  · funext x
    rw [← him x, hGA, hw.2, ← QD.Lib.siteTrace_mul_orbDiag_mul]
  · funext x
    rw [← QD.Lib.twoRes_swap, ← him x, hGA, hw.1, ← QD.Lib.siteTrace_mul_orbDiag_mul]

lemma cplx_conjTranspose (hS : IsWalk S) : (cplx S)ᴴ = cplx S := by
  ext x y
  rw [Matrix.conjTranspose_apply, cplx, Matrix.map_apply, Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
    hS.symm]

lemma cplx_transpose (hS : IsWalk S) : (cplx S)ᵀ = cplx S := by
  ext x y
  rw [Matrix.transpose_apply, cplx, Matrix.map_apply, Matrix.map_apply, hS.symm]

lemma phi_transpose (hS : IsWalk S) (J : ℝ) : (phi J S)ᵀ = phi J S := by
  rw [phi, smo, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_nonsing_inv, Matrix.transpose_add,
    Matrix.transpose_one, Matrix.transpose_smul, Matrix.transpose_sub, Matrix.transpose_one, cplx_transpose hS]

lemma phi_posSemidef (hS : IsWalk S) (J : ℝ) : (phi J S).PosSemidef := by
  have h1 : (phi J S).IsHermitian := by
    refine Matrix.isHermitian_one.sub (Matrix.IsHermitian.inv ?_)
    change _ᴴ = _
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_one, cplx_conjTranspose hS, Complex.star_def, Complex.conj_ofReal]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg h1 fun x => ?_
  rw [Complex.nonneg_iff]
  exact ⟨phi_form_nonneg hS J x, (h1.im_star_dotProduct_mulVec_self x).symm⟩

lemma phi_one (hS : IsWalk S) (J : ℝ) : phi J S *ᵥ (fun _ => 1) = 0 := by
  rw [phi_mulVec, smo_one hS, sub_self]

lemma re_form_smul (c : ℝ) (A : Matrix Λ Λ ℂ) (f : Λ → ℂ) :
    (star f ⬝ᵥ ((c • A) *ᵥ f)).re = c * (star f ⬝ᵥ (A *ᵥ f)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.smul_re, smul_eq_mul]

/-- `|g^*(𝒞 - Φ)h| ≤ 7ε ‖g‖_Φ ‖h‖_Φ` from the relative error to `𝒰` and (5.45). -/
lemma form_bound (hS : IsWalk S) (J : ℝ) {C U T : Matrix Λ Λ ℂ}
    (hup : (((1 + ‖T - 1‖) ^ 2 : ℝ) • phi J S - U).PosSemidef)
    (hlow : ‖T - 1‖ ≤ 1 → (U - ((1 - ‖T - 1‖) ^ 2 : ℝ) • phi J S).PosSemidef)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 14) (hd : ‖T - 1‖ ≤ ε)
    (hrel : relNorm U (C - U) ≤ ENNReal.ofReal ε) (g h : Λ → ℂ) :
    ‖star g ⬝ᵥ ((C - phi J S) *ᵥ h)‖ ≤ 7 * ε * formLen (phi J S) g * formLen (phi J S) h := by
  set d := ‖T - 1‖ with hddef
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d ≤ 1 / 14 := hd.trans hε
  have hΦ := phi_posSemidef hS J
  have hlen : ∀ f, formLen U f ≤ (1 + d) * formLen (phi J S) f := by
    intro f
    have h1 := hup.re_dotProduct_nonneg f
    rw [Matrix.sub_mulVec, dotProduct_sub, map_sub, sub_nonneg] at h1
    change (star f ⬝ᵥ (U *ᵥ f)).re ≤ (star f ⬝ᵥ ((((1 + d) ^ 2 : ℝ) • phi J S) *ᵥ f)).re at h1
    rw [re_form_smul] at h1
    refine (Real.sqrt_le_sqrt h1).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith), formLen]
  have hc : ∀ c : ℝ, 0 ≤ c → (c • phi J S).PosSemidef := fun c hc => hΦ.smul hc
  have hcast : ((3 * d : ℝ) : ℂ) • phi J S = (3 * d : ℝ) • phi J S := Complex.coe_smul _ _
  have hA := QD.Lib.DirichletForms.norm_form_le_of_sandwich (Φ := phi J S) (D := U - phi J S) (k := 3 * d) (by linarith)
    (by
      have e : ((3 * d : ℝ) : ℂ) • phi J S - (U - phi J S) =
          (((1 + d) ^ 2 : ℝ) • phi J S - U) + (d - d ^ 2 : ℝ) • phi J S := by
        rw [hcast]
        module
      rw [e]
      exact hup.add (hc _ (by nlinarith)))
    (by
      have e : ((3 * d : ℝ) : ℂ) • phi J S + (U - phi J S) =
          (U - ((1 - d) ^ 2 : ℝ) • phi J S) + (d + d ^ 2 : ℝ) • phi J S := by
        rw [hcast]
        module
      rw [e]
      exact (hlow (by linarith)).add (hc _ (by positivity))) g h
  have hB := norm_form_le_of_relNorm_le hε0 hrel g h
  have e : C - phi J S = (C - U) + (U - phi J S) := by abel
  rw [e, Matrix.add_mulVec, dotProduct_add]
  refine (norm_add_le _ _).trans ?_
  have hg0 := formLen_nonneg (phi J S) g
  have hh0 := formLen_nonneg (phi J S) h
  have hB' : ‖star g ⬝ᵥ ((C - U) *ᵥ h)‖ ≤
      ε * ((1 + d) * formLen (phi J S) g) * ((1 + d) * formLen (phi J S) h) :=
    hB.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hlen g) hε0) (hlen h) (formLen_nonneg _ _)
      (mul_nonneg hε0 (mul_nonneg (by linarith) hg0)))
  have h1 : ε * (1 + d) ^ 2 + 3 * d ≤ 7 * ε := by
    have h2 : (1 + d) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hε0]
  have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hg0 hh0)
  nlinarith

/-- The zero row and column sums of `𝒞⁰`. -/
lemma comparison_one {T F : Matrix Λ Λ ℂ} {v : Λ → ℂ} (hT : T *ᵥ (fun _ => 1) = v) (hF : F *ᵥ v = 0) :
    comparisonC T F *ᵥ (fun _ => 1) = 0 := by
  rw [comparisonC, ← Matrix.mulVec_mulVec, hT, ← Matrix.mulVec_mulVec, hF, Matrix.mulVec_zero]

lemma comparison_transpose (T F : Matrix Λ Λ ℂ) : (comparisonC T F)ᵀ = comparisonC T Fᵀ := by
  rw [comparisonC, comparisonC, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

end QD.Lib.Smooth
