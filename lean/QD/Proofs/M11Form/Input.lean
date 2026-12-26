module

public import QD.Proofs.M11Form.Relative
public import QD.Proofs.M11Form.Remainder
public import QD.Defs.Setting.Inputs
public import QD.Lib.ShiftedImPos

/-!
# Lemma 16.5 for one good input on a cube

(16.11) (from Lemma 5.13), the norms of `𝓡 = 𝒞_s - ℰ_τ`, its commutators through order `200` and
(16.9), each for a fixed Hermitian matrix with its positive branch.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate ENNReal

open QD.Lib.Smooth

namespace QD.M11Form

/-- (16.11) (proof of Lemma 16.5). -/
lemma inverse_bounds (hMR : QD.M1Recover.Stmt) (hMW : QD.M1Walk.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) :
    ∃ c₀ Cr : ℝ, 0 < c₀ ∧ 0 < Cr ∧ ∀ (c : Fin 3 → ℤ) (n : ℕ), IsBox (cube c n) → 1 ≤ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ (M : ℕ), 0 < M → ∀ H : Matrix (cube c n × Fin M) (cube c n × Fin M) ℂ, H.IsHermitian →
      ∀ J E : ℝ, 1 ≤ J → J ≤ n → |E| ≤ A →
      ∀ (g : cube c n → ℂ) (𝒢 : Finpartition (cube c n)),
        IsPositiveBranch H (walkMatrix cf (cube c n)) (timeOf J) E g →
      ∀ e d δ : ℝ, 0 ≤ e → 0 ≤ d → d < 1 → e + d ≤ δ → δ ≤ c₀ → Cr * δ ≤ 1 / 4 →
      let S := walkMatrix cf (cube c n)
      let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
      let Xp := twoRes G Gᴴ
      let Kp := walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))
      IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (Xp * (1 - cplx S))) →
      relNorm (realU S (cellAverage 𝒢) (timeOf J) E g)
        (realC S (cellAverage 𝒢) (timeOf J) E g G - realU S (cellAverage 𝒢) (timeOf J) E g) ≤ ENNReal.ofReal e →
      ‖realT (cellAverage 𝒢) (timeOf J) E g - 1‖ ≤ d →
      tauOf J * ‖Xp - Kp‖ ≤ Cr * δ ∧ ‖(1 + ((tauOf J : ℝ) : ℂ) • (Xp * (1 - cplx S)))⁻¹‖ ≤ 2 := by
  obtain ⟨c₀, Cr, hc₀, hCr, hrec⟩ := QD.Lib.RealFactors.recover_branch hMR hc0 hc12 hA
  obtain ⟨Cm, hwalk⟩ := walk_moments hMW hc0 hc12 hA0 hA
  refine ⟨c₀, Cr, hc₀, hCr, fun c n hbox hn1 cf hcf hdeg M hM H hH J E hJ1 hJn hE g 𝒢 hbr e d δ he0 hd0 hd1 hed
    hδc hCrδ => ?_⟩
  intro S G Xp Kp hN hG3 hTg
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hcf0 : ∀ x i, 0 ≤ cf x i := fun x i => hc0.le.trans (hcf x i)
  have hS : IsWalk S := isWalk_walkMatrix cf hcf0 hdeg
  obtain ⟨-, -, -, hSn, -, hL, -⟩ := QD.Lib.Walk.walkMatrix_facts (cf := cf) (Λ := cube c n) hcf0 hdeg
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 hτ1
  have hs1 : timeOf J < 1 := hbr.1
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hpos : ∀ x, 0 < (g x).im := by
    intro x
    obtain ⟨-, hsol, hz, -⟩ := hbr
    refine QD.Lib.ShiftedImPos.im_pos_of_solvesShifted hH hM hsol (fun y => ?_) x
    rw [Complex.ofReal_im, zero_add]
    exact mul_pos (sub_pos.2 hs1) (hz y)
  have hrelerr : relError S (1 - timeOf J) (realT (cellAverage 𝒢) (timeOf J) E g) (twoRes G Gᴴ) ≤
      ENNReal.ofReal e := by
    have h1 := QD.Lib.RealFactors.relNorm_real_eq_relError (c := cf) (Λ := cube c n) hcf0 hdeg 𝒢 (E := E) hs1
      (g := g) (lt_of_le_of_lt hTg hd1) G
    exact le_of_eq_of_le h1.symm hG3
  have hrec' := hrec (cube c n) hbox cf hcf hdeg M 𝒢 E (timeOf J) e d H g hE hs0 hs1 hH hbr hpos
    (by rwa [hsτ]) hrelerr hTg he0 hd0 (hed.trans hδc)
  have hXK : tauOf J * ‖Xp - Kp‖ ≤ Cr * δ := by
    have h := hrec'.1
    rw [hsτ] at h
    exact h.trans (mul_le_mul_of_nonneg_left hed hCr.le)
  have hXKn : ‖((tauOf J : ℝ) : ℂ) • (Xp - Kp)‖ ≤ Cr * δ := by
    rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
  have hm1 : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
    obtain ⟨-, -, hE4⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, QD.Lib.BranchRegularity.norm_mscBoundary hE4]
    simp
  have hhs : heightLength (1 - timeOf J) 0 = J := by
    rw [hsτ]
    exact heightLength_tauOf hJ0
  have hwalks := hwalk c n hn1 cf hcf hdeg E hE (timeOf J) hs0 hs1 (by rw [hhs]; exact hJn)
  exact ⟨hXK, norm_inv_le_two hS hL hSn hJ1 hm1 hwalks.1 Xp (hXKn.trans hCrδ) hN⟩

/-- The commutators of `τX⁺ = τ(X⁺ - K⁺) + τK⁺` and of `ℰ_τ` through order `200` (proof of Lemma 16.5).
-/
lemma commutator_bounds (hMW : QD.M1Walk.Stmt) (hMI : QD.M2Interp.Stmt) {cstar : ℝ} (hc0 : 0 < cstar)
    (hc12 : cstar ≤ 1 / 12) {A : ℝ} (hA0 : 0 ≤ A) (hA : A < 2) :
    ∃ βX βE : ℝ, 0 ≤ βX ∧ 0 ≤ βE ∧ ∀ (c : Fin 3 → ℤ) (n : ℕ), 1 ≤ n →
      ∀ cf : Cond, (∀ x j, cstar ≤ cf x j) → (∀ x, cf.degree x ≤ 1 / 2) →
      ∀ J E : ℝ, 1 ≤ J → 2 * J ≤ n → |E| ≤ A →
      let S := walkMatrix cf (cube c n)
      let Kp := walkKernel S (timeOf J) (mscBoundary E) (conj (mscBoundary E))
      ∀ Xp : Matrix (cube c n) (cube c n) ℂ, ‖((tauOf J : ℝ) : ℂ) • (Xp - Kp)‖ ≤ 1 →
        (∀ i, displacementError (tauOf J) 0 i Xp Kp ≤ Numbers.displacementBound) →
        ∀ i, DBd (coordW J i) (((tauOf J : ℝ) : ℂ) • Xp) βX ∧ DBd (coordW J i) (energyForm S (tauOf J) 0) βE := by
  obtain ⟨Cm, hwalk⟩ := walk_moments hMW hc0 hc12 hA0 hA
  obtain ⟨CI, hCI, hinterp⟩ := dbd_interp hMI
  refine ⟨CI * 1 + momBound Cm, 1 + momBound Cm, add_nonneg (mul_nonneg (by linarith) zero_le_one)
    (momBound_nonneg _), add_nonneg zero_le_one (momBound_nonneg _),
    fun c n hn1 cf hcf hdeg J E hJ1 h2Jn hE => ?_⟩
  intro S Kp Xp hXK hdisp i
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hτ0 : 0 < tauOf J := Real.rpow_pos_of_pos hJ0 _
  have hτ1 : tauOf J ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hJ1 (by norm_num)
  have hs0 : 0 ≤ timeOf J := sub_nonneg.2 hτ1
  have hs1 : timeOf J < 1 := sub_lt_self 1 hτ0
  have hsτ : 1 - timeOf J = tauOf J := sub_sub_cancel 1 _
  have hm1 : walkLambda (mscBoundary E) (conj (mscBoundary E)) = 1 := by
    obtain ⟨-, -, hE4⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
    rw [walkLambda, Complex.mul_conj, Complex.normSq_eq_norm_sq, QD.Lib.BranchRegularity.norm_mscBoundary hE4]
    simp
  have hhs : heightLength (1 - timeOf J) 0 = J := by
    rw [hsτ]
    exact heightLength_tauOf hJ0
  have hwalks := hwalk c n hn1 cf hcf hdeg E hE (timeOf J) hs0 hs1 (by rw [hhs]; linarith)
  obtain ⟨-, hhJ, -⟩ := heightLength_shift_sq hJ1
  have hs'0 : 0 ≤ (1 + tauOf J)⁻¹ := inv_nonneg.2 (by linarith)
  have hs'1 : (1 + tauOf J)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  have hwalks' := hwalk c n hn1 cf hcf hdeg E hE (1 + tauOf J)⁻¹ hs'0 hs'1 (hhJ.trans h2Jn)
  refine ⟨?_, dbd_energyForm hJ1 hm1 hwalks'.1 hwalks'.2 i⟩
  have hXKd : DBd (coordW J i) (((tauOf J : ℝ) : ℂ) • (Xp - Kp)) (CI * 1) := by
    refine hinterp (cube c n) J 1 hJ0 _ hXK (fun j => ?_) i
    have h1 := hdisp j
    rw [displacementError_eq_dpow hJ0] at h1
    have h2 : dpow (coordW J j) 200 (((tauOf J : ℝ) : ℂ) • (Xp - Kp)) =
        ((tauOf J : ℝ) : ℂ) • dpow (coordW J j) 200 (Xp - Kp) := by
      ext x y
      simp only [dpow, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
      exact mul_left_comm _ _ _
    rw [h2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    exact h1.trans (by norm_num [Numbers.displacementBound])
  have hKd : DBd (coordW J i) (((tauOf J : ℝ) : ℂ) • Kp) (momBound Cm) := by
    refine dbd_of_moments hJ0 hJ0 (by linarith) ?_ (hhs ▸ hwalks.2) i
    have h1 : tauOf J = (J ^ 2)⁻¹ := by
      rw [tauOf, Real.rpow_neg hJ0.le, Real.rpow_two]
    rw [h1]
    exact inv_mul_cancel₀ (pow_pos hJ0 2).ne'
  have h1 := hXKd.add hKd
  rwa [← smul_add, sub_add_cancel] at h1

/-- The relative and the operator norm of `𝓡 = 𝒞_s - ℰ_τ`, from the relative bound of `𝒞 - ℰ_τ`. -/
lemma remainder_bounds {Λ : Finset (Fin 3 → ℤ)} {S : Matrix Λ Λ ℝ} (hS : IsWalk S) {J ρ : ℝ} (hJ : 0 < J)
    (hρ : 0 ≤ ρ) {C : Matrix Λ Λ ℂ} (h : relNorm (phi J S) (C - phi J S) ≤ ENNReal.ofReal ρ) :
    relNorm (energyForm S (tauOf J) 0) (formRemainder S (tauOf J) (symPart C)) ≤ ENNReal.ofReal ρ ∧
      ‖formRemainder S (tauOf J) (symPart C)‖ ≤ ρ := by
  have hΦ : energyForm S (tauOf J) 0 = phi J S := energyForm_eq_phi hS hJ
  have e : formRemainder S (tauOf J) (symPart C) = (1 / 2 : ℂ) • ((C - phi J S) + (C - phi J S)ᵀ) := by
    rw [formRemainder, hΦ, symPart, Matrix.transpose_sub, phi_transpose hS]
    module
  have h1 := relNorm_phi_transpose_le hS J hρ h
  have h2 : relNorm (phi J S) ((C - phi J S) + (C - phi J S)ᵀ) ≤ ENNReal.ofReal (2 * ρ) := by
    refine (QD.Lib.RelNorm.relNorm_add_le _ _ _).trans ((add_le_add h h1).trans_eq ?_)
    rw [← ENNReal.ofReal_add hρ hρ, two_mul]
  have h3 : relNorm (phi J S) (formRemainder S (tauOf J) (symPart C)) ≤ ENNReal.ofReal ρ := by
    refine QD.Lib.RelNormForms.relNorm_le_of_norm_form_le hρ fun f w => ?_
    have h4 := QD.Lib.RelNormForms.norm_form_le_of_relNorm_le (mul_nonneg zero_le_two hρ) h2 f w
    have h5 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [e, Matrix.smul_mulVec, dotProduct_smul, norm_smul, h5]
    refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans_eq ?_
    ring
  refine ⟨?_, norm_le_of_relNorm_phi hS J hρ h3⟩
  rwa [hΦ]

/-- The transpose average of `|υ - 1|²`: `sup_x ∑_y 𝒬_yx|υ_y - 1|² ≤ 8d²`. -/
lemma iSup_average_le {ℓ n : ℕ} {c : Fin 3 → ℤ} (hℓ : ℓ + 1 ≤ n) (υ : cube c n → ℝ) {d : ℝ}
    (hυ : ∀ y : cube c n, boxMean (nbhd (cube c n) ℓ y.1) (fun x => |υ x - 1| ^ 2) ≤ d ^ 2) :
    (⨆ x : cube c n, ∑ y, (slidingAverage (cube c n) ℓ y x).re * |υ y - 1| ^ 2) ≤ 8 * d ^ 2 := by
  refine Real.iSup_le (fun x => ?_) (mul_nonneg (by norm_num) (sq_nonneg d))
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun y _ => ?_))
    (sum_avgReal_col_le hℓ x (fun y => |υ y - 1| ^ 2) (fun _ => sq_nonneg _) (hυ x))
  rw [slidingAverage_apply, Complex.ofReal_re, mul_comm]

end QD.M11Form
