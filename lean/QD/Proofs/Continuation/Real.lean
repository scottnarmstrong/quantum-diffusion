module

public import QD.Proofs.Continuation.RealCore
public import QD.Lib.Resolvent
public import QD.Lib.Cplx
public import QD.Lib.MatrixBasics
public import QD.Lib.TransferSums

/-!
# The relative error estimate of Proposition 5.9 at a real conjugate pair

For a real conjugate pair (`Δ = 0`, `v > 0`, `X ≥ 0` entrywise, (5.19)) with a real invertible transform `T`, the
continuation exists (the nonnegative matrix `(s' - s) X S` has `v` as eigenvector with eigenvalue `1 - ι`), the transfer
satisfies (5.37), and the relative error does not increase. The reference `𝓕_{*,τ} = 𝒦(𝒦 + τ)⁻¹` is a function of the
real symmetric form `𝒦 = T^{-t}(1 - S)T⁻¹`, written in an eigenbasis of `𝒦`.
-/

@[expose] public section

open scoped Matrix ComplexOrder ComplexConjugate ENNReal

namespace QD.Continuation

open QD.Lib.Cplx QD.Lib.TransferSums

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- For a matrix with real entries, `f^* Tᵗ g = (T f)^* g`. -/
lemma dot_transpose_of_real {T : Matrix n n ℂ} (hT : ∀ x y, star (T x y) = T x y) (f g : n → ℂ) :
    star f ⬝ᵥ (Tᵀ *ᵥ g) = star (T *ᵥ f) ⬝ᵥ g := by
  have hH : Tᴴ = Tᵀ := by
    ext x y
    simp [Matrix.conjTranspose_apply, hT]
  rw [Matrix.star_mulVec, hH, Matrix.dotProduct_mulVec]

/-- `𝒦(𝒦 + t)⁻¹` in an eigenbasis of `𝒦`. -/
lemma refF_fc {U : Matrix n n ℂ} (hU1 : star U * U = 1) (hU2 : U * star U = 1) {κ : n → ℝ} (hκ : ∀ k, 0 ≤ κ k)
    {t : ℝ} (ht : 0 < t) :
    refF t (fc U fun k => (κ k : ℂ)) = fc U fun k => ((κ k / (κ k + t) : ℝ) : ℂ) := by
  have hne : ∀ k, ((κ k + t : ℝ) : ℂ) ≠ 0 := fun k => by
    have : 0 < κ k + t := by linarith [hκ k]
    exact_mod_cast this.ne'
  have h1 : (fc U fun k => (κ k : ℂ)) + (t : ℂ) • (1 : Matrix n n ℂ) = fc U fun k => ((κ k + t : ℝ) : ℂ) := by
    rw [← fc_const hU2, fc_add]
    congr 1
    funext k
    push_cast
    rfl
  rw [refF, h1, fc_inv hU1 hU2 hne, fc_mul hU1]
  congr 1
  funext k
  simp only [Pi.mul_apply, Pi.inv_apply]
  push_cast
  ring

/-- The estimate at a real conjugate pair, for a real invertible transform `T` (proof of Proposition
5.9). -/
theorem real_estimate {S : Matrix n n ℝ} (hSnn : ∀ x y, 0 ≤ S x y) (hL : (1 - cplx S).PosSemidef)
    {T : Matrix n n ℂ} (hT : IsUnit T) (hTr : ∀ x y, star (T x y) = T x y)
    {s s' : ℝ} (hss' : s ≤ s') (hs'1 : s' < 1) {v : n → ℝ} (hv : ∀ x, 0 < v x)
    {X : Matrix n n ℝ} (hX : ∀ x y, 0 ≤ X x y)
    (hward : WardPair S (1 - s) 0 (fun x => (v x : ℂ)) (cplx X))
    (hN : IsUnit (1 + ((1 - s : ℝ) : ℂ) • (cplx X * (1 - cplx S))))
    (herr : relError S (1 - s) T (cplx X) ≤ 1) :
    IsUnit (1 - ((s' - s : ℝ) : ℂ) • (cplx X * cplx S)) ∧
      IsUnit (1 + ((1 - s' : ℝ) : ℂ) • (continuation S (s' - s) (cplx X) * (1 - cplx S))) ∧
      IsUnit ((((1 - s') / (1 - s) : ℝ) : ℂ) • (1 : Matrix n n ℂ) +
        ((1 - (1 - s') / (1 - s) : ℝ) : ℂ) • transfer S (1 - s) (cplx X)) ∧
      transfer S (1 - s') (continuation S (s' - s) (cplx X)) = transfer S (1 - s) (cplx X) *
        ((((1 - s') / (1 - s) : ℝ) : ℂ) • (1 : Matrix n n ℂ) +
          ((1 - (1 - s') / (1 - s) : ℝ) : ℂ) • transfer S (1 - s) (cplx X))⁻¹ ∧
      relError S (1 - s') T (continuation S (s' - s) (cplx X)) ≤ relError S (1 - s) T (cplx X) := by
  set τ : ℝ := 1 - s with hτ_def
  set τ' : ℝ := 1 - s' with hτ'_def
  have hτ' : 0 < τ' := by rw [hτ'_def]; linarith
  have hτ : 0 < τ := by rw [hτ_def]; linarith
  have hττ' : τ' ≤ τ := by rw [hτ_def, hτ'_def]; linarith
  set ι : ℝ := τ' / τ with hι_def
  have hι0 : 0 < ι := div_pos hτ' hτ
  have hι1 : ι ≤ 1 := (div_le_one hτ).2 hττ'
  have hιτ : ι * τ = τ' := div_mul_cancel₀ _ hτ.ne'
  have hδ : s' - s = τ - τ' := by rw [hτ_def, hτ'_def]; ring
  set Xc := cplx X with hXc
  set Sc := cplx S with hSc
  -- (1) existence: `(s' - s) X S v = (1 - ι) v`
  have hXSv : ∀ x, τ * (X *ᵥ (S *ᵥ v)) x = v x := by
    intro x
    have h1 := congrFun hward.1 x
    have e : (fun x => (0 : ℂ) + ((τ : ℂ) • (Sc *ᵥ fun x => (v x : ℂ))) x) = fun x => ((τ • (S *ᵥ v)) x : ℂ) := by
      funext y
      rw [hSc, cplx_mulVec]
      simp
    rw [e, hXc, cplx_mulVec] at h1
    have h2 := congrArg Complex.re h1
    simp only [Complex.ofReal_re] at h2
    rw [← h2, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  have hM : IsUnit (1 - ((s' - s : ℝ) : ℂ) • (Xc * Sc)) := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun u u' huu => ?_
    have h0 : (1 - ((s' - s : ℝ) : ℂ) • (Xc * Sc)) *ᵥ (u - u') = 0 := by
      rw [Matrix.mulVec_sub, huu, sub_self]
    have hu : u - u' = ((s' - s : ℝ) : ℂ) • ((Xc * Sc) *ᵥ (u - u')) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, Matrix.smul_mulVec] at h0
      exact h0
    have := QD.Lib.Resolvent.eq_zero_of_contraction (S := S) (by linarith) hSnn Xc v hv (fun x => ?_) (u - u') hu
    · exact sub_eq_zero.1 this
    · have e : ∑ y, ‖Xc x y‖ * (S *ᵥ v) y = (X *ᵥ (S *ᵥ v)) x := by
        simp only [hXc, cplx, Matrix.map_apply, Complex.norm_real, Real.norm_of_nonneg (hX _ _), Matrix.mulVec,
          dotProduct]
      rw [e]
      have h1 := hXSv x
      have h2 : (X *ᵥ (S *ᵥ v)) x = v x / τ := by rw [eq_div_iff hτ.ne']; linarith
      rw [h2, hδ]
      have : (τ - τ') * (v x / τ) = (1 - ι) * v x := by
        rw [hι_def]
        field_simp
      rw [this]
      nlinarith [hv x]
  -- the algebra of (5.37)
  set N := 1 + (τ : ℂ) • (Xc * (1 - Sc)) with hN_def
  set M := 1 - ((s' - s : ℝ) : ℂ) • (Xc * Sc) with hM_def
  set Y := continuation S (s' - s) Xc with hY_def
  set N' := 1 + (τ' : ℂ) • (Y * (1 - Sc)) with hN'_def
  set F := transfer S τ Xc with hF_def
  set D := (ι : ℂ) • (1 : Matrix n n ℂ) + ((1 - ι : ℝ) : ℂ) • F with hD_def
  have hNd := (Matrix.isUnit_iff_isUnit_det _).1 hN
  have hMd := (Matrix.isUnit_iff_isUnit_det _).1 hM
  have hFfac : F = N⁻¹ * (1 - (τ : ℂ) • (Xc * Sc)) := transfer_eq_factor S τ Xc hN
  have hMY : M * Y = Xc := by
    rw [hY_def, continuation, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hMd, Matrix.one_mul]
  have hτc : ((s' - s : ℝ) : ℂ) = (τ : ℂ) - (ι : ℂ) * τ := by
    rw [hδ, ← hιτ]
    push_cast
    ring
  have hτ'c : (τ' : ℂ) = (ι : ℂ) * τ := by rw [← hιτ]; push_cast; ring
  have hMN' : M * N' = N * D := by
    have e1 : M * N' = M + (τ' : ℂ) • (Xc * (1 - Sc)) := by
      rw [hN'_def, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hMY]
    have e2 : N * D = (ι : ℂ) • N + ((1 - ι : ℝ) : ℂ) • (1 - (τ : ℂ) • (Xc * Sc)) := by
      rw [hD_def, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_smul, hFfac, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hNd, Matrix.one_mul]
    rw [e1, e2, hM_def, hN_def, hτc, hτ'c, Matrix.mul_sub, Matrix.mul_one]
    push_cast
    module
  -- (3) the denominator is invertible
  have hTd := (Matrix.isUnit_iff_isUnit_det _).1 hT
  have hTinv : (T⁻¹)ᵀ = (T⁻¹)ᴴ := by
    rw [Matrix.conjTranspose_nonsing_inv, Matrix.transpose_nonsing_inv]
    congr 1
    ext x y
    simp [Matrix.conjTranspose_apply, hTr]
  have hKpsd : (refK S T).PosSemidef := by
    rw [refK, hTinv]
    exact hL.conjTranspose_mul_mul_same _
  set U := (hKpsd.1.eigenvectorUnitary : Matrix n n ℂ) with hU_def
  have hU1 : star U * U = 1 := eigenvectorUnitary_star_mul hKpsd.1
  have hU2 : U * star U = 1 := eigenvectorUnitary_mul_star hKpsd.1
  set κ := hKpsd.1.eigenvalues with hκ_def
  have hκ : ∀ k, 0 ≤ κ k := hKpsd.eigenvalues_nonneg
  have hK : refK S T = fc U fun k => (κ k : ℂ) := eq_fc_eigenvalues hKpsd.1
  set φ : n → ℝ := fun k => κ k / (κ k + τ) with hφ_def
  have hφ : ∀ k, 0 ≤ φ k := fun k => div_nonneg (hκ k) (by linarith [hκ k])
  have hFs : refF τ (refK S T) = fc U fun k => (φ k : ℂ) := by rw [hK, refF_fc hU1 hU2 hκ hτ]
  have hFs' : refF τ' (refK S T) = fc U fun k => ((φ k / (ι + (1 - ι) * φ k) : ℝ) : ℂ) := by
    rw [hK, refF_fc hU1 hU2 hκ hτ']
    congr 1
    funext k
    congr 1
    have h1 : 0 < κ k + τ := by linarith [hκ k]
    have h2 : 0 < κ k + τ' := by linarith [hκ k]
    simp only [hφ_def]
    rw [← hιτ]
    field_simp
    ring
  -- the relative error as a pairing bound
  have herr' : relError S τ T Xc ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top herr
  set ε := (relError S τ T Xc).toReal with hε_def
  have hε0 : 0 ≤ ε := ENNReal.toReal_nonneg
  have hε1 : ε ≤ 1 := by
    rw [hε_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have hεeq : ENNReal.ofReal ε = relError S τ T Xc := ENNReal.ofReal_toReal herr'
  have hΔ : ∀ a b : n → ℂ, ‖star a ⬝ᵥ ((F - fc U fun k => (φ k : ℂ)) *ᵥ b)‖ ≤
      ε * √((star a ⬝ᵥ ((fc U fun k => (φ k : ℂ)) *ᵥ a)).re) *
        √((star b ⬝ᵥ ((fc U fun k => (φ k : ℂ)) *ᵥ b)).re) := by
    intro a b
    have h1 := dot_le_of_relNorm hε0 hεeq.ge (T⁻¹ *ᵥ a) (T⁻¹ *ᵥ b)
    have hTa : ∀ c : n → ℂ, T *ᵥ (T⁻¹ *ᵥ c) = c := fun c => by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hTd, Matrix.one_mulVec]
    have hsand : ∀ (Z : Matrix n n ℂ) (f g : n → ℂ),
        star f ⬝ᵥ ((Tᵀ * Z * T) *ᵥ g) = star (T *ᵥ f) ⬝ᵥ (Z *ᵥ (T *ᵥ g)) := fun Z f g => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose_of_real hTr]
    have hdiff : comparisonC T F - refU S τ T = Tᵀ * (F - refF τ (refK S T)) * T := by
      rw [comparisonC, refU, Matrix.mul_sub, Matrix.sub_mul]
    rw [hdiff, refU, hsand, hsand, hsand, hTa, hTa, hFs] at h1
    exact h1
  -- (3)
  have hDu : IsUnit D := by
    rcases hι1.eq_or_lt with h1 | h1
    · rw [hD_def, h1, sub_self, Complex.ofReal_zero, zero_smul, add_zero, Complex.ofReal_one, one_smul]
      exact isUnit_one
    refine Matrix.mulVec_injective_iff_isUnit.1 fun f f' hff => ?_
    set g := f - f' with hg
    have hDg : D *ᵥ g = 0 := by rw [hg, Matrix.mulVec_sub, hff, sub_self]
    have hFg : F *ᵥ g = (-(ι / (1 - ι) : ℝ) : ℂ) • g := by
      rw [hD_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hDg
      have hne : ((1 - ι : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (sub_pos.2 h1).ne'
      have := congrArg (fun x => ((1 - ι : ℝ) : ℂ)⁻¹ • x) hDg
      simp only [smul_add, smul_smul, inv_mul_cancel₀ hne, one_smul, smul_zero] at this
      rw [eq_neg_of_add_eq_zero_right this, ← neg_smul]
      congr 1
      push_cast
      rw [div_eq_inv_mul]
    have hq := hΔ g g
    set q := ∑ k, φ k * ‖(star U *ᵥ g) k‖ ^ 2 with hq_def
    have hq0 : 0 ≤ q := Finset.sum_nonneg fun k _ => mul_nonneg (hφ k) (sq_nonneg _)
    have hform : star g ⬝ᵥ ((fc U fun k => (φ k : ℂ)) *ᵥ g) = (q : ℂ) := by
      rw [dot_fc, hq_def, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [show star ((star U *ᵥ g) k) * ((φ k : ℂ) * (star U *ᵥ g) k) =
          (φ k : ℂ) * (star ((star U *ᵥ g) k) * (star U *ᵥ g) k) by ring, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    rw [hform, Complex.ofReal_re, mul_assoc, ← Real.sqrt_mul hq0, Real.sqrt_mul_self hq0, Matrix.sub_mulVec, dotProduct_sub,
      hFg, dotProduct_smul, hform, QD.Lib.MatrixBasics.star_dotProduct_self] at hq
    set G := ∑ k, ‖g k‖ ^ 2 with hG
    have hG0 : 0 ≤ G := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hβ : 0 ≤ ι / (1 - ι) := div_nonneg hι0.le (sub_pos.2 h1).le
    have e : (-(ι / (1 - ι) : ℝ) : ℂ) • (G : ℂ) - (q : ℂ) = ((-(ι / (1 - ι) * G + q)) : ℝ) := by
      rw [smul_eq_mul]
      push_cast
      ring
    rw [e, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at hq
    have hG' : ι / (1 - ι) * G ≤ 0 := by nlinarith
    have hG'' : G = 0 := by
      have : 0 < ι / (1 - ι) := div_pos hι0 (sub_pos.2 h1)
      nlinarith
    have : g = 0 := by
      funext k
      have := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg ‖g k‖).1 hG'' k (Finset.mem_univ _)
      simpa using this
    exact sub_eq_zero.1 this
  have hDd := (Matrix.isUnit_iff_isUnit_det _).1 hDu
  -- (2) and (4)
  have hN'u : IsUnit N' := by
    have : N' = M⁻¹ * (N * D) := by
      rw [← hMN', ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMd, Matrix.one_mul]
    rw [this]
    exact ((Matrix.isUnit_nonsing_inv_iff.2 hM).mul (hN.mul hDu))
  have hfrac : transfer S τ' Y = F * D⁻¹ := by
    have h1 : M * (1 - (τ' : ℂ) • (Y * Sc)) = 1 - (τ : ℂ) • (Xc * Sc) := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, ← Matrix.mul_assoc, hMY, hM_def, hτc, hτ'c]
      module
    have h2 : 1 - (τ' : ℂ) • (Y * Sc) = M⁻¹ * (1 - (τ : ℂ) • (Xc * Sc)) := by
      rw [← h1, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hMd, Matrix.one_mul]
    have hcomm : D⁻¹ * F = F * D⁻¹ := by
      have hFD : F * D = D * F := by
        rw [hD_def, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul,
          Matrix.mul_smul, Matrix.smul_mul]
      calc D⁻¹ * F = D⁻¹ * (F * D) * D⁻¹ := by
            rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hDd, Matrix.mul_one]
        _ = F * D⁻¹ := by
            rw [hFD, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hDd, Matrix.one_mul]
    rw [transfer_eq_factor S τ' Y hN'u, h2, ← Matrix.mul_assoc, ← Matrix.mul_inv_rev, hMN', Matrix.mul_inv_rev,
      Matrix.mul_assoc, ← hFfac, hcomm]
  refine ⟨hM, hN'u, hDu, hfrac, ?_⟩
  -- (5) the relative error does not increase
  rw [← hεeq]
  refine relNorm_le_of_dot hε0 fun f g => ?_
  have hsand : ∀ (Z : Matrix n n ℂ) (f g : n → ℂ),
      star f ⬝ᵥ ((Tᵀ * Z * T) *ᵥ g) = star (T *ᵥ f) ⬝ᵥ (Z *ᵥ (T *ᵥ g)) := fun Z f g => by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_transpose_of_real hTr]
  have hdiff : comparisonC T (transfer S τ' Y) - refU S τ' T = Tᵀ * (transfer S τ' Y - refF τ' (refK S T)) * T := by
    rw [comparisonC, refU, Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, refU, hsand, hsand, hsand, hfrac, hFs']
  exact fraction_le hU1 hU2 hφ hι0 hι1 hε0 hε1 hΔ hDu _ _

end QD.Continuation
