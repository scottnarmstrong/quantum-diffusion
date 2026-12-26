module

public import QD.Proofs.M12Averages.Matrix
public import QD.Defs.M1.Matrices
public import QD.Defs.M1.Transforms
public import QD.Defs.M11.Cube
public import QD.Lib.Eigenbasis

/-!
# Lemma 17.3: the change of variables

The algebra of the last step of the proof (proof of Lemma 17.3): with `Υ = T̂⁻¹T'` and `Υ₀ = T₀⁻¹T` the
difference `𝒞' - α' diag(ϖ') - 𝒞` is the changed mixed form, two terms with `Υ - Υ₀`, and `α̂` times a symmetric matrix with
zero row sums.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator ComplexOrder ENNReal

open QD.Lib.RelNormForms

namespace QD.M12Averages

variable {Λ : Finset (Fin 3 → ℤ)}

/-- What the range lemma Lemma 6.12 gives for the energy `Φ`, at range `J`. -/
structure RangeForm (Φ : Matrix Λ Λ ℂ) (C J : ℝ) : Prop where
  posSemidef : Φ.PosSemidef
  len_le : ∀ u : Λ → ℂ, formLen Φ u ≤ √(∑ x, ‖u x‖ ^ 2)
  len_star : ∀ u : Λ → ℂ, formLen Φ (star u) = formLen Φ u
  pairing : ∀ Z : Matrix Λ Λ ℂ, SiteHasRange J Z → (fun _ => (1 : ℂ)) ᵥ* Z = 0 → ∀ f g : Λ → ℂ,
    ‖star f ⬝ᵥ (Z *ᵥ g)‖ ≤ C * ‖Z‖ * formLen Φ f * √(∑ x, ‖g x‖ ^ 2)
  symm : ∀ Z : Matrix Λ Λ ℂ, SiteHasRange J Z → (fun _ => (1 : ℂ)) ᵥ* Z = 0 → Zᵀ = Z →
    relNorm Φ Z ≤ ENNReal.ofReal (C * ‖Z‖)

/-- **The change of variables** (proof of Lemma 17.3). -/
lemma change_bound [Nonempty Λ] {Φ : Matrix Λ Λ ℂ} {CR J : ℝ} (hCR : 0 ≤ CR) (hJ : 0 ≤ J) (hΦ : RangeForm Φ CR J)
    {T' T That T₀ F F₀ : Matrix Λ Λ ℂ} {α αh ι : ℂ} (hα : α = αh * ι) (hU : IsUnit That) (hU0 : IsUnit T₀)
    (h1' : (T' *ᵥ fun _ => 1) = ι • (That *ᵥ fun _ => 1)) (h1 : (T *ᵥ fun _ => 1) = T₀ *ᵥ fun _ => 1)
    {ρg K d β ρ c₀ Bw : ℝ} (hr : 2 * ρg ≤ J) (hρg : ρg ≤ J) (hρ : 0 ≤ ρ) (hc0 : 0 ≤ c₀)
    (hY : SiteHasRange ρg (That⁻¹ * T')) (hY0 : SiteHasRange ρg (T₀⁻¹ * T))
    (hK : ‖That⁻¹ * T'‖ ≤ K) (hK0 : ‖T₀⁻¹ * T‖ ≤ K) (hd : ‖That⁻¹ * T' - T₀⁻¹ * T‖ ≤ d) (hι1 : ‖ι - 1‖ ≤ d)
    (hι : ‖ι‖ ≤ 2) (hβ : ‖αh‖ ≤ β) (hw : ∀ x, ‖(Thatᵀ *ᵥ fun _ => 1) x‖ ≤ Bw) (hw' : ∀ x, ‖(T'ᵀ *ᵥ fun _ => 1) x‖ ≤ Bw)
    (hR : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ ((comparisonC That F - αh • Matrix.diagonal (Thatᵀ *ᵥ fun _ => 1) -
      comparisonC T₀ F₀) *ᵥ w)‖ ≤ ρ * formLen Φ f * formLen Φ w)
    (hC0 : ∀ f w : Λ → ℂ, ‖star f ⬝ᵥ (comparisonC T₀ F₀ *ᵥ w)‖ ≤ c₀ * formLen Φ f * formLen Φ w) :
    relNorm Φ (comparisonC T' F - α • Matrix.diagonal (T'ᵀ *ᵥ fun _ => 1) - comparisonC T F₀) ≤
      ENNReal.ofReal (ρ * (2 + CR * (K + 2)) ^ 2 + 2 * (c₀ * ((1 + 2 * CR) * d) * (2 + CR * (K + 2))) +
        β * (CR * (K * Bw * K + 2 * Bw))) := by
  have hK00 : 0 ≤ K := (norm_nonneg _).trans hK
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hβ0 : 0 ≤ β := (norm_nonneg _).trans hβ
  have hBw : 0 ≤ Bw := (norm_nonneg _).trans (hw (Classical.arbitrary Λ))
  have hdet := (Matrix.isUnit_iff_isUnit_det That).1 hU
  have hdet0 := (Matrix.isUnit_iff_isUnit_det T₀).1 hU0
  obtain ⟨Y, hYd⟩ : ∃ Y, Y = That⁻¹ * T' := ⟨_, rfl⟩
  obtain ⟨Y₀, hY0d⟩ : ∃ Y₀, Y₀ = T₀⁻¹ * T := ⟨_, rfl⟩
  rw [← hYd] at hY hK hd
  rw [← hY0d] at hY0 hK0 hd
  have hTY : T' = That * Y := by rw [hYd, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have hTY0 : T = T₀ * Y₀ := by rw [hY0d, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet0, Matrix.one_mul]
  have hY1 : (Y *ᵥ fun _ => (1 : ℂ)) = fun _ => ι := by
    rw [hYd, ← Matrix.mulVec_mulVec, h1', Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mulVec]
    funext x
    simp
  have hY01 : (Y₀ *ᵥ fun _ => (1 : ℂ)) = fun _ => (1 : ℂ) := by
    rw [hY0d, ← Matrix.mulVec_mulVec, h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet0, Matrix.one_mulVec]
  have hρJ : ρg ≤ J := hρg
  have hone : ‖(1 : Matrix Λ Λ ℂ)‖ ≤ 1 := norm_one.le
  have hsmul : ∀ c : ℂ, ‖c • (1 : Matrix Λ Λ ℂ)‖ ≤ ‖c‖ := fun c =>
    (norm_smul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hone)
  set k := 2 + CR * (K + 2) with hk
  have hk0 : 0 ≤ k := add_nonneg two_pos.le (mul_nonneg hCR (by linarith))
  have hlen : ∀ (W : Matrix Λ Λ ℂ) (κ : ℂ), SiteHasRange ρg W → (W *ᵥ fun _ => 1) = (fun _ => κ) → ‖W‖ ≤ K → ‖κ‖ ≤ 2 →
      ∀ u, formLen Φ (W *ᵥ u) ≤ k * formLen Φ u := by
    intro W κ hW hW1 hWK hκ u
    refine (formLen_mulVec_le hΦ.posSemidef hΦ.len_le hΦ.len_star hCR hΦ.pairing hJ (siteHasRange_mono hW hρJ) hW1
      u).trans (mul_le_mul_of_nonneg_right (add_le_add hκ (mul_le_mul_of_nonneg_left ?_ hCR)) (formLen_nonneg _ _))
    exact (norm_sub_le _ _).trans (add_le_add hWK ((hsmul κ).trans hκ))
  have hYl := hlen Y ι hY hY1 hK hι
  have hY0l := hlen Y₀ 1 hY0 hY01 hK0 (by rw [norm_one]; norm_num)
  have hDl : ∀ u, formLen Φ ((Y - Y₀) *ᵥ u) ≤ (1 + 2 * CR) * d * formLen Φ u := by
    intro u
    have hD1 : ((Y - Y₀) *ᵥ fun _ => (1 : ℂ)) = fun _ => ι - 1 := by
      rw [Matrix.sub_mulVec, hY1, hY01]
      rfl
    refine (formLen_mulVec_le hΦ.posSemidef hΦ.len_le hΦ.len_star hCR hΦ.pairing hJ
      (siteHasRange_mono (siteHasRange_sub hY hY0) hρJ) hD1 u).trans
      (mul_le_mul_of_nonneg_right ?_ (formLen_nonneg _ _))
    have h2 : ‖Y - Y₀ - (ι - 1) • (1 : Matrix Λ Λ ℂ)‖ ≤ 2 * d := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add hd ((hsmul _).trans hι1))
    refine (add_le_add hι1 (mul_le_mul_of_nonneg_left h2 hCR)).trans_eq (by ring)
  set wh := Thatᵀ *ᵥ (fun _ => (1 : ℂ)) with hwh
  set w' := T'ᵀ *ᵥ (fun _ => (1 : ℂ)) with hw'd
  set Sm : Matrix Λ Λ ℂ := Yᵀ * Matrix.diagonal wh * Y - ι • Matrix.diagonal w' with hSm
  have hSsymm : Smᵀ = Sm := by
    rw [hSm, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hS1 : (Sm *ᵥ fun _ => (1 : ℂ)) = 0 := by
    have e1 : (Matrix.diagonal wh *ᵥ fun _ => ι) = ι • wh := by
      funext x
      rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
    have e2 : Yᵀ *ᵥ wh = w' := by rw [hwh, hw'd, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hTY]
    have e3 : (Matrix.diagonal w' *ᵥ fun _ => (1 : ℂ)) = w' := by
      funext x
      rw [Matrix.mulVec_diagonal, mul_one]
    rw [hSm, Matrix.sub_mulVec, Matrix.smul_mulVec, e3, ← Matrix.mulVec_mulVec, hY1, ← Matrix.mulVec_mulVec, e1,
      Matrix.mulVec_smul, e2, sub_self]
  have hSr : SiteHasRange J Sm := by
    refine siteHasRange_sub (siteHasRange_mono (siteHasRange_mul (siteHasRange_mul (siteHasRange_transpose hY)
      (siteHasRange_diagonal le_rfl _)) hY) (by linarith)) (siteHasRange_smul (siteHasRange_diagonal hJ _) _)
  have hSn : ‖Sm‖ ≤ K * Bw * K + 2 * Bw := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · refine (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans ?_) hK (norm_nonneg _) (mul_nonneg hK00 hBw))
      exact mul_le_mul ((QD.Lib.MatrixBasics.norm_transpose_le_self _).trans hK) (QD.Lib.norm_diagonal_le hBw hw) (norm_nonneg _) hK00
    · exact (norm_smul_le _ _).trans (mul_le_mul hι (QD.Lib.norm_diagonal_le hBw hw') (norm_nonneg _) two_pos.le)
  have hSrel : relNorm Φ Sm ≤ ENNReal.ofReal (CR * (K * Bw * K + 2 * Bw)) := by
    refine (hΦ.symm Sm hSr ?_ hSsymm).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hSn hCR))
    rw [← hSsymm, Matrix.vecMul_transpose, hS1]
  have hSf := norm_form_le_of_relNorm_le (mul_nonneg hCR (by positivity)) hSrel
  set R := comparisonC That F - αh • Matrix.diagonal wh - comparisonC T₀ F₀ with hRd
  set C0 := comparisonC T₀ F₀ with hC0d
  have dec : comparisonC T' F - α • Matrix.diagonal w' - comparisonC T F₀ =
      Yᵀ * R * Y + (Y - Y₀)ᵀ * C0 * Y + Y₀ᵀ * C0 * (Y - Y₀) + αh • Sm := by
    have eT : comparisonC T' F = Yᵀ * comparisonC That F * Y := by
      rw [comparisonC, comparisonC, hTY, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    have eT0 : comparisonC T F₀ = Y₀ᵀ * C0 * Y₀ := by
      rw [hC0d, comparisonC, comparisonC, hTY0, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [eT, eT0, hα, hRd, hSm]
    simp only [Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_smul]
    abel
  refine relNorm_le_of_norm_form_le ?_ fun f w => ?_
  · have h1 : 0 ≤ (1 + 2 * CR) * d := mul_nonneg (by linarith) hd0
    exact add_nonneg (add_nonneg (mul_nonneg hρ (sq_nonneg _))
      (mul_nonneg two_pos.le (mul_nonneg (mul_nonneg hc0 h1) hk0)))
      (mul_nonneg hβ0 (mul_nonneg hCR (by positivity)))
  have h1 : 0 ≤ (1 + 2 * CR) * d := mul_nonneg (by linarith) hd0
  have t1 := form_sandwich hρ hk0 hΦ.len_star hR hYl hYl f w
  have t2 := form_sandwich hc0 h1 hΦ.len_star hC0 hDl hYl f w
  have t3 := form_sandwich hc0 hk0 hΦ.len_star hC0 hY0l hDl f w
  have t4 : ‖star f ⬝ᵥ ((αh • Sm) *ᵥ w)‖ ≤ β * (CR * (K * Bw * K + 2 * Bw)) * formLen Φ f * formLen Φ w := by
    rw [Matrix.smul_mulVec, dotProduct_smul, norm_smul]
    refine (mul_le_mul hβ (hSf f w) (norm_nonneg _) hβ0).trans_eq (by ring)
  rw [dec, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.add_mulVec, dotProduct_add, dotProduct_add, dotProduct_add]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add t1 t2)) t3)) t4).trans_eq (by ring))

end QD.M12Averages
