module

public import QD.Proofs.M3Boxdrift.Bounds
public import QD.Defs.M2.Ito
public import QD.Defs.M1.Shifted
public import QD.Lib.ResidualAlgebra
public import QD.Lib.Resolvent
public import QD.Lib.PersistShared

/-!
# Lemma 7.9 at one time

The drift of `X = 𝒳(G₁, G₂)` from (6.8) with all roots and no input drift is `X S X + X_res`
(`QD.Lib.ResidualAlgebra.sum_pairRootDrift`, `QD.Lib.Direction.sum_rootMatrix`; (7.20)). With `X = X⁺`,
`b_f ≥ 0` (the entries of `X⁺` are nonnegative), `‖𝟙_𝒜‖₁ ≤ |𝒜|`, the symmetric reference `K⁺` and the walk facts, the
deterministic bounds of `Bounds` give both lines of (7.34).
-/

public section

open scoped Matrix ComplexConjugate

namespace QD.M3Boxdrift

open QD.Lib.PersistShared

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma cplx_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix Λ Λ ℝ) : cplx (∑ i ∈ s, A i) = ∑ i ∈ s, cplx (A i) := by
  ext x y
  simp only [cplx, Matrix.map_apply, Matrix.sum_apply, Complex.ofReal_sum]

lemma twoRes_zero_left (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes 0 Z = 0 := by
  ext x y
  simp [twoRes]

lemma twoRes_zero_right (Z : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) : twoRes Z 0 = 0 := by
  ext x y
  simp [twoRes]

/-- The drift of (6.8) with all roots and `H'_dr = 0` is `X S X + X_res`. -/
lemma pairDrift_eq (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) (s : ℝ)
    (G₁ G₂ : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) :
    ∑ r : Root Λ, (twoRes G₁ G₂ * cplx (rootMatrix (walkMatrix c Λ) r) * twoRes G₁ G₂ +
        pairRootDrift (walkMatrix c Λ) s G₁ G₂ r) +
      (twoRes (inputDrift (walkMatrix c Λ) s G₁ 0) G₂ + twoRes G₁ (inputDrift (walkMatrix c Λ) s G₂ 0)) =
    twoRes G₁ G₂ * cplx (walkMatrix c Λ) * twoRes G₁ G₂ + M3.residualDrift (walkMatrix c Λ) s G₁ G₂ Finset.univ := by
  have hnn : ∀ x y, 0 ≤ walkMatrix c Λ x y := QD.Lib.Walk.walkMatrix_nonneg hc hdeg
  have hsymm : ∀ x y, walkMatrix c Λ x y = walkMatrix c Λ y x := QD.Lib.Walk.walkMatrix_symm
  have hroot : ∑ r : Root Λ, rootMatrix (walkMatrix c Λ) r = walkMatrix c Λ :=
    QD.Lib.Direction.sum_rootMatrix c _ fun x y hxy => ite_eq_right hxy
  rw [inputDrift_zero, inputDrift_zero, twoRes_zero_left, twoRes_zero_right, add_zero, add_zero,
    Finset.sum_add_distrib, QD.Lib.ResidualAlgebra.sum_pairRootDrift _ hnn hsymm, ← Finset.sum_mul,
    ← Finset.mul_sum, ← cplx_sum, hroot]

/-- `b_f ≥ 0` for `X⁺ = 𝒳(G, G^*)` and an indicator. -/
lemma boxMass_nonneg (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (𝒜 : Finset (Fin 3 → ℤ)) :
    0 ≤ M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) := by
  have hf : ∀ x : Λ, (indicator 𝒜 x : ℂ) = ((if x.1 ∈ 𝒜 then 1 else 0 : ℝ) : ℂ) := by
    intro x
    unfold indicator
    split_ifs <;> simp
  have hsum : indicator 𝒜 ⬝ᵥ (twoRes G Gᴴ *ᵥ indicator 𝒜) =
      ((∑ x : Λ, (if x.1 ∈ 𝒜 then 1 else 0 : ℝ) *
        ∑ y : Λ, QD.Lib.Resolvent.blockSq G x y * (if y.1 ∈ 𝒜 then 1 else 0 : ℝ) : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, hf, QD.Lib.Resolvent.twoRes_conjTranspose, Complex.ofReal_sum,
      Complex.ofReal_mul, QD.Lib.Resolvent.blockSq]
  rw [M3.boxMass, hsum, Complex.ofReal_re]
  refine Finset.sum_nonneg fun x _ => mul_nonneg (by split_ifs <;> norm_num)
    (Finset.sum_nonneg fun y _ => mul_nonneg (QD.Lib.Resolvent.blockSq_nonneg _ _ _) (by split_ifs <;> norm_num))

/-- `‖𝟙_𝒜‖₁ ≤ |𝒜|`. -/
lemma sum_norm_indicator_le (𝒜 : Finset (Fin 3 → ℤ)) : ∑ y : Λ, ‖(indicator 𝒜 : Λ → ℂ) y‖ ≤ 𝒜.card := by
  have h : ∀ y : Λ, ‖(indicator 𝒜 : Λ → ℂ) y‖ = if y.1 ∈ 𝒜 then 1 else 0 := by
    intro y
    unfold indicator
    split_ifs <;> simp
  simp only [h, Finset.sum_boole]
  exact_mod_cast Finset.card_le_card_of_injOn Subtype.val (fun y hy => (Finset.mem_filter.1 hy).2)
    (fun y _ y' _ hyy => Subtype.ext hyy)

/-- The reference `K_s = (λ - sS)⁻¹` is symmetric. -/
lemma walkKernel_transpose (S : Matrix Λ Λ ℝ) (hsymm : ∀ x y, S x y = S y x) (s : ℝ) (m₁ m₂ : ℂ) :
    (walkKernel S s m₁ m₂)ᵀ = walkKernel S s m₁ m₂ := by
  rw [walkKernel, Matrix.transpose_nonsing_inv, Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_smul,
    Matrix.transpose_one, cplx_transpose S hsymm]

/-- **Both lines of (7.34) at one time.** -/
theorem point_bounds (c : Cond) (hc : ∀ x j, 0 ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2)
    (G : Matrix (Λ × Fin M) (Λ × Fin M) ℂ) (Xres : Matrix Λ Λ ℂ) (N : CubeDirection Λ M → Matrix Λ Λ ℂ)
    (𝒜 : Finset (Fin 3 → ℤ)) (s : ℝ) (m : ℂ) {h R CV CV₁ CP υ : ℝ} (hh : 0 < h) (hR : 1 ≤ R) (hCV₁ : 0 < CV₁)
    (hCV : CV₁ ≤ CV) (hCP : 0 < CP) (hυ : 0 < υ)
    (hcol : ∀ y, ∑ x, ‖twoRes G Gᴴ x y‖ ≤ R ^ 4 * h ^ 2) (hrow : ∀ x, ∑ y, ‖twoRes G Gᴴ x y‖ ≤ R ^ 4 * h ^ 2)
    (hres : √(M3.euclidNormSq (Xres *ᵥ indicator 𝒜)) + √(M3.euclidNormSq (Xresᵀ *ᵥ indicator 𝒜)) ≤
      CV₁ * R ^ 154 * υ * h ^ 3 *
        √(M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜)))
    (hnoise : ∑ i, (M3.euclidNormSq (N i *ᵥ indicator 𝒜) + M3.euclidNormSq ((N i)ᵀ *ᵥ indicator 𝒜)) ≤
      CV₁ * R ^ 8 * υ * h ^ 4 * (M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜)))
    (hXK : matOpNorm (twoRes G Gᴴ - walkKernel (walkMatrix c Λ) s m (conj m)) ≤ h ^ 2 / 16)
    (hKcol : ∀ y : Λ, √(∑ x : Λ, ‖walkKernel (walkMatrix c Λ) s m (conj m) x y‖ ^ 2) ≤ CP * √h)
    (hsmall : 32 * CV * R ^ 1000 * υ ≤ 1) :
    (h ^ 2)⁻¹ * (boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ))
          (Matrix.of.symm (twoRes G Gᴴ * cplx (walkMatrix c Λ) * twoRes G Gᴴ + Xres)) +
        boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ * cplx (walkMatrix c Λ) * twoRes G Gᴴ + Xres))
          (Matrix.of.symm (twoRes G Gᴴ)) +
        ∑ i, boxForm (indicator 𝒜) (Matrix.of.symm (N i)) (Matrix.of.symm (N i))) -
      boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (twoRes G Gᴴ)) ≤
      -(1 / 2) * h ^ 2 * M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜) + 32 * CP ^ 2 * R ^ 8 * h * (𝒜.card : ℝ) ^ 2 +
        4 * CV * R ^ 1000 * υ * h ^ 2 * M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) ∧
    ∑ i, ((h ^ 2)⁻¹ * (boxForm (indicator 𝒜) (Matrix.of.symm (twoRes G Gᴴ)) (Matrix.of.symm (N i)) +
        boxForm (indicator 𝒜) (Matrix.of.symm (N i)) (Matrix.of.symm (twoRes G Gᴴ)))) ^ 2 ≤
      8 * CV * R ^ 1000 * υ * h ^ 2 * M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜) *
        (M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜)) := by
  have hb := boxMass_nonneg G 𝒜
  have hQ : 0 ≤ M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜) :=
    mul_nonneg (inv_nonneg.2 (sq_nonneg h)) (add_nonneg (E_nonneg _) (E_nonneg _))
  have hR0 : 0 ≤ R := by linarith
  have hres' : √(M3.euclidNormSq (Xres *ᵥ indicator 𝒜)) + √(M3.euclidNormSq (Xresᵀ *ᵥ indicator 𝒜)) ≤
      CV * R ^ 154 * υ * h ^ 3 *
        √(M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜)) := by
    refine hres.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have : 0 ≤ R ^ 154 * υ * h ^ 3 := by positivity
    nlinarith
  have hnoise' : ∑ i, (M3.euclidNormSq (N i *ᵥ indicator 𝒜) + M3.euclidNormSq ((N i)ᵀ *ᵥ indicator 𝒜)) ≤
      CV * R ^ 8 * υ * h ^ 4 * (M3.boxMass (twoRes G Gᴴ) (indicator 𝒜) + M3.boxQ h (twoRes G Gᴴ) (indicator 𝒜)) := by
    refine hnoise.trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg hb hQ))
    have : 0 ≤ R ^ 8 * υ * h ^ 4 := by positivity
    nlinarith
  have hsymm : ∀ x y, walkMatrix c Λ x y = walkMatrix c Λ y x := QD.Lib.Walk.walkMatrix_symm
  refine ⟨drift_le (indicator 𝒜) (twoRes G Gᴴ) (walkKernel (walkMatrix c Λ) s m (conj m)) Xres (walkMatrix c Λ) N
    hh hCP hR (hCV₁.trans_le hCV) hυ hsymm (QD.Lib.Walk.walkMatrix_nonneg hc hdeg) QD.Lib.Walk.walkMatrix_row_sum
    (walkKernel_transpose _ hsymm _ _ _) hXK hKcol hcol hrow (sum_norm_indicator_le 𝒜) hb hres' hnoise' hsmall,
    bracket_le (indicator 𝒜) (twoRes G Gᴴ) N hh hR (hCV₁.trans_le hCV) hυ hb hnoise'⟩

end QD.M3Boxdrift
