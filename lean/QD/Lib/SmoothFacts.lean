module

public import QD.Lib.SmoothCompare
public import QD.Statements.M1.M1Variational
public import QD.Lib.EnergyForm
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Library: the transform and `𝒞⁰ - Φ` on the real event

§14.8: on the real event, where the relative error plus `‖T - Id‖` is at most `ε`, the transform
is real and `𝒞⁰ - Φ` has zero row and column sums and is bounded by `7ε` in the `Φ` norms ((5.45),
Lemma 5.11).
-/

public section

open scoped Matrix ComplexConjugate ComplexOrder Matrix.Norms.L2Operator ENNReal

open QD.Lib.RelNormForms

namespace QD.Lib.Smooth

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

lemma realForms_facts (hM1 : QD.M1Variational.Stmt) {cstar : ℝ} (hc0 : 0 < cstar) (hc12 : cstar ≤ 1 / 12)
    (hbox : IsBox Λ) {c : Cond} (hc : ∀ x j, cstar ≤ c x j) (hdeg : ∀ x, c.degree x ≤ 1 / 2) {J : ℝ} (hJ0 : 0 < J)
    {H : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} (hHerm : H.IsHermitian) {E : ℝ} (hvE0 : 0 < √(4 - E ^ 2) / 2) {g : Λ → ℂ}
    (hbr : IsPositiveBranch H (walkMatrix c Λ) (timeOf J) E g) (𝒢 : Finpartition Λ) {ε : ℝ} (hε0 : 0 < ε)
    (hε14 : ε ≤ 1 / 14) :
    let S := walkMatrix c Λ
    let G := shiftedResolvent H S (timeOf J) (E : ℂ) g
    let T := realT (cellAverage 𝒢) (timeOf J) E g
    let C := realC S (cellAverage 𝒢) (timeOf J) E g G
    let U := realU S (cellAverage 𝒢) (timeOf J) E g
    IsUnit (1 + ((tauOf J : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) →
    (relNorm U (C - U)).toReal + matOpNorm (T - 1) ≤ ε → relNorm U (C - U) ≠ ⊤ →
    (∀ x y, (T x y).im = 0) ∧ matOpNorm (T - 1) ≤ ε ∧
      (∀ g h : Λ → ℂ, ‖star g ⬝ᵥ ((C - phi J S) *ᵥ h)‖ ≤ 7 * ε * formLen (phi J S) g * formLen (phi J S) h) ∧
      (C - phi J S) *ᵥ (fun _ => 1) = 0 ∧ (C - phi J S)ᵀ *ᵥ (fun _ => 1) = 0 := by
  intro S G T C U hfac hsmall hfin
  set s := timeOf J with hsdef
  set τ := tauOf J with hτdef
  set 𝒬 := cellAverage 𝒢 with h𝒬
  have hS : IsWalk S := isWalk_walkMatrix c (fun x j => hc0.le.trans (hc x j)) hdeg
  have hτ : 0 < τ := Real.rpow_pos_of_pos hJ0 _
  have hsτ : 1 - s = τ := sub_sub_cancel 1 _
  have hTeq : T = 1 + Matrix.diagonal (fun x => (((g x).im / (√(4 - E ^ 2) / 2) - 1 : ℝ) : ℂ)) * cellAverage 𝒢 :=
    realT_eq 𝒬 hbr.1 hvE0 g
  have hsmall' : (relNorm U (C - U)).toReal + ‖T - 1‖ ≤ ε := by
    rw [Matrix.cstar_norm_def]
    exact hsmall
  have hd : ‖T - 1‖ ≤ ε := (le_add_of_nonneg_left ENNReal.toReal_nonneg).trans hsmall'
  have hrel : relNorm U (C - U) ≤ ENNReal.ofReal ε :=
    (ENNReal.le_ofReal_iff_toReal_le hfin hε0.le).2 ((le_add_of_nonneg_right (norm_nonneg _)).trans hsmall')
  have hTreal : ∀ x y, (T x y).im = 0 := by
    intro x y
    have h1 : (cellAverage 𝒢 x y).im = 0 := by
      rw [QD.Lib.cellAverage_eq_cplx, cplx, Matrix.map_apply, Complex.ofReal_im]
    have h2 : ((1 : Matrix Λ Λ ℂ) x y).im = 0 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    rw [hTeq, Matrix.add_apply, Matrix.diagonal_mul, Complex.add_im, Complex.im_ofReal_mul, h1, h2, mul_zero,
      add_zero]
  have hTu : IsUnit T := by
    have h1 := isUnit_one_sub_of_norm_lt_one (x := 1 - T) (by rw [norm_sub_rev]; linarith)
    rwa [sub_sub_cancel] at h1
  obtain ⟨-, hM⟩ := hM1 cstar hc0 hc12 Λ hbox c hc hdeg τ hτ
  obtain ⟨-, hUeq, -, -, -, -, hup, hlow⟩ := hM T hTreal hTu
  have hUr : U = refU S τ T := by
    change realU S 𝒬 s E g = _
    rw [hUeq, realU, hsτ]
  have hΦ : energyForm S τ 0 = phi J S := energyForm_eq_phi hS hJ0
  rw [hUr] at hrel
  have hnorm : matOpNorm (T - 1) = ‖T - 1‖ := (Matrix.cstar_norm_def _).symm
  rw [hnorm, hΦ] at hup hlow
  set F := transfer S (1 - s) (twoRes G Gᴴ) with hFdef
  have hCF : C = comparisonC T F := rfl
  have hform := form_bound hS J hup hlow hε0.le hε14 hd hrel
  have hN : IsUnit (1 + ((1 - s : ℝ) : ℂ) • (twoRes G Gᴴ * (1 - cplx S))) := by
    rw [hsτ]
    exact hfac
  have hgap := QD.Lib.WardContinuation.transfer_mulVec_gap (cplx_transpose hS) (ward_pair hHerm hbr) hN
  have hkill : ∀ A : Matrix Λ Λ ℂ, A *ᵥ ((0 : ℂ) • 1 + ((1 - s : ℝ) : ℂ) • fun x => (((g x).im : ℝ) : ℂ)) =
      (0 : ℂ) • 1 → A *ᵥ (fun x => (((g x).im : ℝ) : ℂ)) = 0 := by
    intro A hA
    rw [zero_smul, zero_add, Matrix.mulVec_smul] at hA
    refine (smul_eq_zero.1 hA).resolve_left ?_
    rw [hsτ]
    exact_mod_cast hτ.ne'
  have hT1 : T *ᵥ (fun _ => 1) =
      (((√(4 - E ^ 2) / 2 : ℝ)) : ℂ)⁻¹ • fun x => (((g x).im : ℝ) : ℂ) := by
    have h1 : cellAverage 𝒢 *ᵥ (fun _ => 1) = fun _ => 1 := QD.Lib.cellAverage_mulVec_one 𝒢
    funext x
    rw [hTeq, Matrix.add_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, h1, Pi.add_apply,
      Matrix.mulVec_diagonal, mul_one, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_one, add_sub_cancel, div_eq_inv_mul]
  have hF1 : ∀ A : Matrix Λ Λ ℂ, A *ᵥ (fun x => (((g x).im : ℝ) : ℂ)) = 0 →
      comparisonC T A *ᵥ (fun _ => 1) = 0 := fun A hA =>
    comparison_one hT1 (by rw [Matrix.mulVec_smul, hA, smul_zero])
  have hY1 : (C - phi J S) *ᵥ (fun _ => 1) = 0 := by
    rw [Matrix.sub_mulVec, hCF, hF1 F (hkill _ hgap.1), phi_one hS, sub_zero]
  have hY1t : (C - phi J S)ᵀ *ᵥ (fun _ => 1) = 0 := by
    rw [Matrix.transpose_sub, Matrix.sub_mulVec, hCF, comparison_transpose, hF1 Fᵀ (hkill _ hgap.2),
      phi_transpose hS, phi_one hS, sub_zero]
  exact ⟨hTreal, by rw [hnorm]; exact hd, hform, hY1, hY1t⟩

end QD.Lib.Smooth
