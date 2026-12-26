module

public import QD.Proofs.M9Tails.G2Concrete
public import QD.Lib.RealTEq
public import QD.Lib.GridTerm
public import QD.Lib.GridBoxCells
public import QD.Lib.RealFactors

/-!
# Lemma 14.18: the change of the real transform

"The same root mean square bound on the new cells gives `‖T - T̃‖ ≤ CJ^{-0.4+γ₁}`": `T - T̃ = v_*⁻¹ diag(Im g - Im g̃) 𝒬`, and
on a cell `Q` (at least `J^{1.8}` sites) the mean of `|Im g - Im g̃|²` is at most `Ω²/J^{1.8}`.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.L2Operator

namespace QD.M9Tails

variable {Λ : Finset (Fin 3 → ℤ)}

/-- **The change of the real transform** on a grid of level `ℓ_J`. -/
theorem norm_realT_sub_le {J : ℝ} (hJ : 1 ≤ J) {𝒢 : Finpartition Λ} (h𝒢 : IsGridOfLevel (ellOf J) Λ 𝒢)
    {s E A r Ω : ℝ} (hs : s < 1) (hE : |E| ≤ A) (hA : A < 2) (hr : 0 ≤ r) (hΩ : Ω ^ 2 ≤ r ^ 2 * J ^ (1.8 : ℝ))
    {g gt : Λ → ℂ} (hgg : ∑ x, ‖g x - gt x‖ ^ 2 ≤ Ω ^ 2) :
    ‖realT (cellAverage 𝒢) s E g - realT (cellAverage 𝒢) s E gt‖ ≤ r / (√(4 - A ^ 2) / 2) := by
  have hJ0 : 0 < J := by linarith only [hJ]
  obtain ⟨hv0, hv, -⟩ := QD.Lib.RealFactors.msc_im_lower hE hA
  have hvpos : 0 < vStarReal E := hv0.trans_le hv
  have hτ : (1 - s) ≠ 0 := by
    have : 0 < 1 - s := by linarith only [hs]
    exact this.ne'
  set w : Λ → ℂ := fun x => (((g x).im - (gt x).im : ℝ) : ℂ) with hw
  have hc : ((1 - s : ℝ) : ℂ) / (0 + ((1 - s : ℝ) : ℂ) * ((vStarReal E : ℝ) : ℂ)) = ((vStarReal E : ℝ) : ℂ)⁻¹ := by
    rw [zero_add, div_mul_eq_div_div, div_self (by exact_mod_cast hτ), one_div]
  have hT : realT (cellAverage 𝒢) s E g - realT (cellAverage 𝒢) s E gt =
      ((vStarReal E : ℝ) : ℂ)⁻¹ • (Matrix.diagonal w * cellAverage 𝒢) := by
    rw [QD.Lib.RealTEq.realT_eq, QD.Lib.RealTEq.realT_eq, transformT, transformT, hc, add_sub_add_left_eq_sub,
      ← smul_sub, ← Matrix.sub_mul, Matrix.diagonal_sub]
    congr 3
    funext x
    rw [hw]
    push_cast
    ring
  have hℓ : 0 < ellOf J := Nat.ceil_pos.2 (Real.rpow_pos_of_pos hJ0 _)
  have h1 : ‖Matrix.diagonal w * cellAverage 𝒢‖ ≤ r := by
    refine QD.Lib.GridTerm.norm_diagonal_mul_cellAverage_le 𝒢 w hr fun Q hQ => ?_
    have hbox := QD.Lib.GridBoxCells.isBoxWithSidesAtLeast_of_mem_parts hℓ h𝒢 hQ
    have hcard := rpow_le_card_of_isBox hJ0.le hbox
    have hcpos : (0 : ℝ) < Q.card := (Real.rpow_pos_of_pos hJ0 _).trans_le hcard
    have hpt : ∀ x, ‖w x‖ ^ 2 ≤ ‖g x - gt x‖ ^ 2 := fun x => by
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      rw [hw, Complex.norm_real, Real.norm_eq_abs, ← Complex.sub_im]
      exact Complex.abs_im_le_norm _
    rw [boxMean, div_le_iff₀ hcpos]
    calc ∑ x ∈ Finset.univ.filter (fun x : Λ => x.1 ∈ Q), ‖w x‖ ^ 2 ≤ ∑ x, ‖w x‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun x _ _ => sq_nonneg _
      _ ≤ ∑ x, ‖g x - gt x‖ ^ 2 := Finset.sum_le_sum fun x _ => hpt x
      _ ≤ Ω ^ 2 := hgg
      _ ≤ r ^ 2 * J ^ (1.8 : ℝ) := hΩ
      _ ≤ r ^ 2 * Q.card := mul_le_mul_of_nonneg_left hcard (sq_nonneg _)
  rw [hT, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le, inv_mul_eq_div]
  exact div_le_div₀ hr h1 hv0 hv

end QD.M9Tails
