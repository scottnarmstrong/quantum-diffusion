module

public import QD.Statements.M8.M8DualClaim
public import QD.Lib.ContinuationMap
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Proof of the claim (13.23)

proof of Lemma 13.9. With `B_s = 1 - (s - s₁) S X₁` one has `X̄_s = X₁ B_s⁻¹`,
`1 - (s' - s) S X̄_s = B_{s'} B_s⁻¹` and `u_s = B_s B_{s'}⁻¹ f`.
-/

public section

open scoped Matrix Matrix.Norms.Operator

namespace QD.M8DualClaim

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

/-- The entries of the derivative `X̄ S X̄` of the continuation of `X₁`. -/
private lemma hasDerivAt_xbar (S : Matrix σ σ ℝ) (X₁ : Matrix σ σ ℂ) (s₁ x : ℝ)
    (h : IsUnit (1 - ((x - s₁ : ℝ) : ℂ) • (X₁ * cplx S))) (i j : σ) :
    HasDerivAt (fun y => continuation S (y - s₁) X₁ i j)
      ((continuation S (x - s₁) X₁ * cplx S * continuation S (x - s₁) X₁) i j) x := by
  have key : HasDerivAt (fun y => continuation S (y - s₁) X₁)
      (continuation S (x - s₁) X₁ * cplx S * continuation S (x - s₁) X₁) x := by
    obtain ⟨u, hu⟩ := h
    have hc : HasDerivAt (fun y : ℝ => ((y - s₁ : ℝ) : ℂ)) 1 x := by
      simpa using ((hasDerivAt_id x).sub_const s₁).ofReal_comp
    have hA := (hc.smul_const (X₁ * cplx S)).const_sub 1
    rw [one_smul] at hA
    have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
    rw [hu] at hf
    have h1 := hf.comp_hasDerivAt x hA
    have hinv : (↑u⁻¹ : Matrix σ σ ℂ) = (1 - ((x - s₁ : ℝ) : ℂ) • (X₁ * cplx S))⁻¹ := by
      rw [Matrix.nonsing_inv_eq_ringInverse, ← hu, Ring.inverse_unit]
    have e : (fun y => continuation S (y - s₁) X₁)
        = fun y => (Ring.inverse ∘ fun t : ℝ => 1 - ((t - s₁ : ℝ) : ℂ) • (X₁ * cplx S)) y * X₁ := by
      funext y
      simp only [Function.comp_apply, continuation, Matrix.nonsing_inv_eq_ringInverse]
    rw [e]
    refine (h1.mul_const X₁).congr_deriv ?_
    simp only [neg_apply, ContinuousLinearMap.mulLeftRight_apply, hinv, Matrix.mul_neg,
      Matrix.neg_mul, neg_neg, continuation, Matrix.mul_assoc]
  exact hasDerivAt_pi.1 (hasDerivAt_pi.1 key i) j

omit [DecidableEq σ] in
/-- The product rule for a matrix path applied to a vector path, from the derivatives of the entries. -/
private lemma hasDerivAt_apply {A : ℝ → Matrix σ σ ℂ} {A' : Matrix σ σ ℂ} {v : ℝ → σ → ℂ} {v' : σ → ℂ} {x : ℝ}
    (hA : ∀ i j, HasDerivAt (fun t => A t i j) (A' i j) x) (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t => A t *ᵥ v t) (A' *ᵥ v x + A x *ᵥ v') x := by
  refine hasDerivAt_pi.2 fun i => ?_
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (hA i j).mul (hasDerivAt_pi.1 hv j)
  refine h.congr_deriv ?_
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]

theorem proof : QD.M8DualClaim.Stmt := by
  intro σ _ _ S X₁ s₁ s' hs hunit Xbar f u
  -- the right factors `B_s`
  set B : ℝ → Matrix σ σ ℂ := fun s => 1 - ((s - s₁ : ℝ) : ℂ) • (cplx S * X₁) with hB
  have hBu : ∀ s, s₁ ≤ s → s ≤ s' → IsUnit (B s) := fun s h1 h2 =>
    (QD.Lib.ContinuationMap.continuation_swap S (s - s₁) X₁ (hunit s h1 h2)).1
  have hXbar : ∀ s, s₁ ≤ s → s ≤ s' → Xbar s = X₁ * (B s)⁻¹ := fun s h1 h2 =>
    (QD.Lib.ContinuationMap.continuation_swap S (s - s₁) X₁ (hunit s h1 h2)).2
  have hBdet : ∀ s, s₁ ≤ s → s ≤ s' → IsUnit (B s).det := fun s h1 h2 =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hBu s h1 h2)
  have hs' : IsUnit (B s').det := hBdet s' hs.le le_rfl
  have hBB : ∀ s, B s' = B s - ((s' - s : ℝ) : ℂ) • (cplx S * X₁) := by
    intro s
    simp only [hB]
    rw [sub_sub, ← add_smul]
    congr 2
    push_cast
    ring
  have hfac : ∀ s, s₁ ≤ s → s ≤ s' →
      1 - ((s' - s : ℝ) : ℂ) • (cplx S * Xbar s) = B s' * (B s)⁻¹ := by
    intro s h1 h2
    rw [hXbar s h1 h2, hBB s, Matrix.sub_mul, Matrix.mul_nonsing_inv _ (hBdet s h1 h2),
      Matrix.smul_mul, Matrix.mul_assoc]
  have hu : ∀ s, u s = (B s * (B s')⁻¹) *ᵥ f := by
    intro s
    have h : B s = B s' + ((s' - s : ℝ) : ℂ) • (cplx S * X₁) := by rw [hBB s, sub_add_cancel]
    change f + ((s' - s : ℝ) : ℂ) • ((cplx S * Xbar s') *ᵥ f) = _
    rw [h, Matrix.add_mul, Matrix.mul_nonsing_inv _ hs', Matrix.smul_mul, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mul_assoc, ← hXbar s' hs.le le_rfl]
  have hSu : ∀ s, s₁ ≤ s → s ≤ s' → (cplx S * Xbar s) *ᵥ u s = (cplx S * Xbar s') *ᵥ f := by
    intro s h1 h2
    rw [hu s, Matrix.mulVec_mulVec, hXbar s h1 h2, hXbar s' hs.le le_rfl]
    simp only [Matrix.mul_assoc]
    rw [Matrix.nonsing_inv_mul_cancel_left _ _ (hBdet s h1 h2)]
  have hder : ∀ s, s₁ < s → s < s' → HasDerivAt u (-((cplx S * Xbar s) *ᵥ u s)) s := by
    intro s h1 h2
    rw [hSu s h1.le h2.le]
    have hc : HasDerivAt (fun y : ℝ => ((s' - y : ℝ) : ℂ)) (-1) s := by
      simpa using ((hasDerivAt_id s).const_sub s').ofReal_comp
    have h := (hc.smul_const ((cplx S * Xbar s') *ᵥ f)).const_add f
    rw [neg_one_smul] at h
    exact h
  refine ⟨fun s h1 h2 => ?_, hder, fun X Z s h1 h2 hX => ?_⟩
  · have hi : (B s' * (B s)⁻¹) * (B s * (B s')⁻¹) = 1 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (hBdet s h1 h2),
        Matrix.mul_nonsing_inv _ hs']
    rw [hfac s h1 h2, Matrix.inv_eq_right_inv hi]
    exact ⟨IsUnit.of_mul_eq_one _ hi, hu s⟩
  · have hXe : ∀ i j, HasDerivAt (fun t => X t i j) ((X s * cplx S * X s + Z s) i j) s := fun i j =>
      hasDerivAt_pi.1 (hasDerivAt_pi.1 hX i) j
    have hE : ∀ i j, HasDerivAt (fun t => (X t - Xbar t) i j)
        ((X s * cplx S * X s + Z s - Xbar s * cplx S * Xbar s) i j) s := fun i j =>
      (hXe i j).sub (hasDerivAt_xbar S X₁ s₁ s (hunit s h1.le h2.le) i j)
    refine (hasDerivAt_apply (A := fun t => X t - Xbar t) hE (hder s h1 h2)).congr_deriv ?_
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← sub_eq_add_neg, ← Matrix.sub_mulVec,
      ← Matrix.add_mulVec]
    congr 1
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel

end QD.M8DualClaim
