module

public import QD.Proofs.M9Removal.Final

/-!
# Removing a correction: the bounds at the fixed point (proof of Lemma 14.17)

Given the outputs of Steps 1-3 with constants that are powers of one number `W ≥ 10⁴` with `W^{200} ≤ √J`, the solution
`g` is a positive branch and satisfies (14.28) with these powers, and `Im G ⪰ t Im G⁰` for `t ≤ W^{-200}`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Removal

open QD.Lib.M9RemovalBlocks QD.Lib.M9RemovalWeighted QD.Lib.M9RemovalShift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The bounds at the fixed point.** -/
theorem finish (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gt g : Λ → ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ}
    {z0 : ℂ} {Cpr q J Kt D₀ W lam t ρ : ℝ}
    (hH : H.IsHermitian) (hJ0 : 0 < J) (hτJ : (1 - s) * J ^ 2 = 1)
    (hS0 : ∀ x y, 0 ≤ S x y) (hSd : ∀ x, 1 / 2 ≤ S x x) (hSrow : ∀ x, ∑ y, S x y = 1) (hSn : ‖cplx S‖ ≤ 1)
    (hC : 0 < Cpr) (hq : 40 ≤ q) (hL : 1 ≤ Cpr * q * J) (hLc : Cpr * q ≤ W)
    (hz0lo : (1 - s) / W ≤ z0.im) (hz0hi : z0.im ≤ 2 * (1 - s)) (hz0E : ‖(E : ℂ) - z0‖ ≤ 2 * (1 - s))
    (hlam : 1 / W ≤ lam) (hDir : ∀ x, (block (matImPart (H - z0 • 1)⁻¹) x x - ((lam : ℝ) : ℂ) • 1).PosSemidef)
    (hD₀ : 0 < D₀) (hD₀W : D₀ ≤ W) (hKt0 : 0 ≤ Kt) (hKtW : Kt ≤ W)
    (hW : 10 ^ 4 ≤ W) (hJW : W ^ 200 ≤ √J) (ht0 : 0 < t) (ht : t * W ^ 200 ≤ 1)
    (hrev : (matImPart (shiftedArg H S s E gt)⁻¹ - ((((1 - s) * D₀⁻¹ / 2) /
      (z0.im * (1 + z0.im⁻¹ * ((1 - s) * (2 + Kt))) ^ 2) : ℝ) : ℂ) • matImPart (H - z0 • 1)⁻¹).PosSemidef)
    (hKG : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) (W ^ 35) (shiftedArg H S s E gt)⁻¹)
    (hFix : √(∑ x : Λ, ‖block ((shiftedArg H S s E gt)⁻¹ - shiftedResolvent (H - V) S s E gt) x x‖ ^ 2) ≤
      W ^ 16 * √J)
    (hXdpp : (1 - s) * ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ -
      twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)‖ ≤ W ^ 53 / √J)
    (hXdpm : (1 - s) * ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ᴴ -
      twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)ᴴ‖ ≤ W ^ 53 / √J)
    (hρ0 : 0 ≤ ρ) (hρW : ρ ≤ W ^ 54 / √J)
    (hU : IsUnit (shiftedArg H S s E g)) (htr : ∀ x, g x = siteTrace (shiftedArg H S s E g)⁻¹ x)
    (hGb : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) (2 * W ^ 35) (shiftedArg H S s E g)⁻¹)
    (hGd : ProfBound (fun u v : Λ => profile Cpr q J u.1 v.1) (2 * ρ * W ^ 35)
      ((shiftedArg H S s E g)⁻¹ - (shiftedArg H S s E gt)⁻¹))
    (htw : (1 - s) * ‖twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹‖ ≤ 1 / 2)
    (hdd : √(∑ x : Λ, ‖block ((shiftedArg H S s E g)⁻¹ - (shiftedArg H S s E gt)⁻¹) x x‖ ^ 2) ≤
      2 * (W ^ 35) ^ 2 * (54 * (Cpr * q * J) ^ 2) * ((1 - s) * (2 * (W ^ 16 * √J)))) :
    IsPositiveBranch H S s E g ∧
      (∀ x y, ‖block (shiftedResolvent H S s E g) x y‖ ≤ W ^ 36 * profile Cpr q J x.1 y.1) ∧
      (∀ x, (matImPart (block (shiftedResolvent H S s E g) x x) - (((W ^ 9)⁻¹ : ℝ) : ℂ) • 1).PosSemidef) ∧
      √(∑ x : Λ, ‖block (shiftedResolvent H S s E g) x x - block (shiftedResolvent (H - V) S s E gt) x x‖ ^ 2) ≤
        W ^ 91 * √J ∧
      (1 - s) * ‖twoRes (shiftedResolvent H S s E g) (shiftedResolvent H S s E g)ᴴ -
        twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)ᴴ‖ ≤ W ^ 128 / √J ∧
      (1 - s) * ‖twoRes (shiftedResolvent H S s E g) (shiftedResolvent H S s E g) -
        twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)‖ ≤ W ^ 128 / √J ∧
      (matImPart (shiftedResolvent H S s E g) - ((t : ℝ) : ℂ) • matImPart (H - z0 • 1)⁻¹).PosSemidef := by
  set τ := 1 - s with hτdef
  have hsJ : 0 < √J := Real.sqrt_pos.2 hJ0
  have hτ0 : 0 < τ := by
    have h : 0 < τ * J ^ 2 := by rw [hτJ]; exact one_pos
    exact (mul_pos_iff_of_pos_right (pow_pos hJ0 2)).1 h
  have hW1 : 1 ≤ W := by linarith only [hW]
  have hWc : ∀ c : ℝ, c ≤ 10 ^ 4 → c ≤ W := fun c hc => hc.trans hW
  have hW0 : 0 < W := by linarith only [hW]
  have hpw : ∀ m n : ℕ, m ≤ n → W ^ m ≤ W ^ n := fun m n h => pow_le_pow_right₀ hW1 h
  have hWJ : ∀ k m : ℕ, k + m ≤ 200 → W ^ k / √J ≤ 1 / W ^ m := by
    intro k m hkm
    rw [div_le_div_iff₀ hsJ (by positivity), one_mul, ← pow_add]
    exact (hpw _ _ hkm).trans hJW
  have hP0 : ∀ x y : Fin 3 → ℤ, 0 ≤ profile Cpr q J x y := fun x y =>
    (QD.Lib.M9RemovalProfile.profile_pos (one_pos.trans_le hL) _ _).le
  have hz0 : 0 < z0.im := (div_pos hτ0 hW0).trans_le hz0lo
  have hLc0 : 0 ≤ Cpr * q := (mul_pos hC (by linarith only [hq])).le
  have hτL2 : τ * (Cpr * q * J) ^ 2 = (Cpr * q) ^ 2 := by
    calc τ * (Cpr * q * J) ^ 2 = (Cpr * q) ^ 2 * (τ * J ^ 2) := by ring
      _ = (Cpr * q) ^ 2 := by rw [hτJ, mul_one]
  have hδ : τ / (2 * W) ≤ τ * D₀⁻¹ / 2 := by
    have : W⁻¹ ≤ D₀⁻¹ := inv_anti₀ hD₀ hD₀W
    have h2 : τ * W⁻¹ ≤ τ * D₀⁻¹ := mul_le_mul_of_nonneg_left this hτ0.le
    rw [mul_comm 2 W, ← div_div, div_eq_mul_inv τ W]
    exact div_le_div_of_nonneg_right h2 (by norm_num)
  have hP1 : ∀ x : Λ, profile Cpr q J x.1 x.1 = 1 := fun x => QD.Lib.M9RemovalProfile.profile_self _
  have hblk : ∀ x y : Λ, ‖block (shiftedArg H S s E g)⁻¹ x y‖ ≤ W ^ 36 * profile Cpr q J x.1 y.1 := fun x y =>
    (hGb x y).trans (mul_le_mul_of_nonneg_right (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 35) (hP0 _ _))
  have hgB : ∀ x, ‖g x‖ ≤ W ^ 36 := fun x => by
    rw [htr x]
    refine (norm_siteTrace_le _ x).trans ?_
    have := hblk x x
    rwa [hP1, mul_one] at this
  have hη : 2 * ρ * W ^ 35 ≤ 1 / W ^ 110 := by
    calc 2 * ρ * W ^ 35 ≤ 2 * (W ^ 54 / √J) * W ^ 35 := by gcongr
      _ = 2 * W ^ 89 / √J := by ring
      _ ≤ W ^ 90 / √J := div_le_div_of_nonneg_right (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 89) hsJ.le
      _ ≤ 1 / W ^ 110 := hWJ 90 110 (by norm_num)
  -- the reverse constant of Step 1
  have hzi : z0.im⁻¹ * (τ * (2 + Kt)) ≤ 3 * W ^ 2 := by
    rw [inv_mul_le_iff₀ hz0]
    calc τ * (2 + Kt) ≤ τ * (3 * W) := mul_le_mul_of_nonneg_left (by linarith only [hKtW, hW1]) hτ0.le
      _ = τ / W * (3 * W ^ 2) := by rw [div_mul_eq_mul_div, eq_div_iff hW0.ne']; ring
      _ ≤ z0.im * (3 * W ^ 2) := mul_le_mul_of_nonneg_right hz0lo (by positivity)
  have hcst0 : 0 ≤ τ * D₀⁻¹ / 2 / (z0.im * (1 + z0.im⁻¹ * (τ * (2 + Kt))) ^ 2) :=
    div_nonneg (div_nonneg (mul_nonneg hτ0.le (inv_nonneg.2 hD₀.le)) (by norm_num)) (mul_nonneg hz0.le (sq_nonneg _))
  have hcstW : 1 / W ^ 7 ≤ τ * D₀⁻¹ / 2 / (z0.im * (1 + z0.im⁻¹ * (τ * (2 + Kt))) ^ 2) := by
    have hX0 : 0 ≤ 1 + z0.im⁻¹ * (τ * (2 + Kt)) :=
      add_nonneg zero_le_one (mul_nonneg (inv_nonneg.2 hz0.le) (mul_nonneg hτ0.le (add_nonneg zero_le_two hKt0)))
    have hden : z0.im * (1 + z0.im⁻¹ * (τ * (2 + Kt))) ^ 2 ≤ 2 * τ * (4 * W ^ 2) ^ 2 := by
      have h1 : 1 + z0.im⁻¹ * (τ * (2 + Kt)) ≤ 4 * W ^ 2 :=
        (add_le_add (one_le_pow₀ (n := 2) hW1) hzi).trans_eq (by ring)
      exact mul_le_mul hz0hi (pow_le_pow_left₀ hX0 h1 2) (sq_nonneg _) (mul_nonneg zero_le_two hτ0.le)
    have h2 : τ / (2 * W) / (2 * τ * (4 * W ^ 2) ^ 2) ≤
        τ * D₀⁻¹ / 2 / (z0.im * (1 + z0.im⁻¹ * (τ * (2 + Kt))) ^ 2) :=
      div_le_div₀ (div_nonneg (mul_nonneg hτ0.le (inv_nonneg.2 hD₀.le)) zero_le_two) hδ
        (mul_pos hz0 (pow_pos (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
          (mul_nonneg (inv_nonneg.2 hz0.le) (mul_nonneg hτ0.le (add_nonneg zero_le_two hKt0))))) 2)) hden
    have h3 : τ / (2 * W) / (2 * τ * (4 * W ^ 2) ^ 2) = 1 / (64 * W ^ 5) := by
      rw [div_div, div_eq_div_iff (by positivity) (by positivity)]; ring
    rw [h3] at h2
    refine le_trans ?_ h2
    refine one_div_le_one_div_of_le (by positivity) ?_
    calc 64 * W ^ 5 ≤ W ^ 6 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 5
      _ ≤ W ^ 7 := hpw 6 7 (by norm_num)
  have hcl : 1 / W ^ 8 ≤ τ * D₀⁻¹ / 2 / (z0.im * (1 + z0.im⁻¹ * (τ * (2 + Kt))) ^ 2) * lam := by
    calc 1 / W ^ 8 = 1 / W ^ 7 * (1 / W) := by rw [one_div_mul_one_div, ← pow_succ]
      _ ≤ _ := mul_le_mul hcstW hlam (by positivity) hcst0
  have h98 : (W ^ 9)⁻¹ + 1 / W ^ 110 ≤ 1 / W ^ 8 := by
    have h1 : 1 / W ^ 110 ≤ 1 / W ^ 9 := one_div_le_one_div_of_le (by positivity) (hpw 9 110 (by norm_num))
    have h2 : 2 * (1 / W ^ 9) ≤ 1 / W ^ 8 := by
      rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul, pow_succ,
        mul_comm 2]
      exact mul_le_mul_of_nonneg_left (by linarith only [hW]) (by positivity)
    rw [inv_eq_one_div]
    linarith only [h1, h2]
  have hIm : ∀ x, (matImPart (block (shiftedArg H S s E g)⁻¹ x x) - (((W ^ 9)⁻¹ : ℝ) : ℂ) • 1).PosSemidef := by
    intro x
    refine posSemidef_im_block (η := 2 * ρ * W ^ 35) x hrev (hDir x) hcst0 ((hGd x x).trans_eq ?_) ?_
    · simp only [hP1, mul_one]
    · linarith only [hcl, hη, h98]
  have hgim : ∀ x, (W ^ 36)⁻¹ ≤ (g x).im := by
    intro x
    refine (QD.Lib.SiteFacts.im_g_bounds hM (R := W ^ 36) htr (fun y => ⟨?_, ?_⟩) x).1
    · have h936 : (W ^ 36)⁻¹ ≤ (W ^ 9)⁻¹ := inv_anti₀ (by positivity) (hpw 9 36 (by norm_num))
      have e : matImPart (block (shiftedArg H S s E g)⁻¹ y y) - (((W ^ 36)⁻¹ : ℝ) : ℂ) • 1 =
          (matImPart (block (shiftedArg H S s E g)⁻¹ y y) - (((W ^ 9)⁻¹ : ℝ) : ℂ) • 1) +
            ((((W ^ 9)⁻¹ - (W ^ 36)⁻¹ : ℝ)) : ℂ) • 1 := by
        push_cast
        rw [sub_smul]
        abel
      rw [e]
      exact (hIm y).add (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 h936))
    · set B := block (shiftedArg H S s E g)⁻¹ y y with hB
      have hsa : IsSelfAdjoint (matImPart B) := QD.Lib.ImaginaryTools.isHermitian_matImPart B
      have h := hsa.le_algebraMap_norm_self
      rw [Matrix.le_iff, Algebra.algebraMap_eq_smul_one, RCLike.real_smul_eq_coe_smul (K := ℂ)] at h
      have hn : ‖matImPart B‖ ≤ W ^ 36 := by
        refine (QD.Lib.MatImPart.norm_matImPart_le B).trans ?_
        have := hblk y y
        rwa [hP1, mul_one] at this
      have e : (((W ^ 36 : ℝ) : ℂ)) • (1 : Matrix (Fin M) (Fin M) ℂ) - matImPart B =
          ((((‖matImPart B‖ : ℝ) : ℂ)) • 1 - matImPart B) + (((W ^ 36 - ‖matImPart B‖ : ℝ)) : ℂ) • 1 := by
        push_cast
        rw [sub_smul]
        abel
      rw [e]
      exact h.add (Matrix.PosSemidef.one.smul (by exact_mod_cast sub_nonneg.2 hn))
  have hgim0 : ∀ y, 0 ≤ (g y).im := fun y => (inv_nonneg.2 (by positivity)).trans (hgim y)
  have hSim : ∀ x, 0 < (S *ᵥ fun y => (g y).im) x := fun x => by
    have h := half_le_mulVec hS0 hSd (v := fun y => (g y).im) hgim0 x
    have h2 := hgim x
    have : 0 < (W ^ 36)⁻¹ := by positivity
    linarith only [h, h2, this]
  have hτX : ‖((1 - s : ℝ) : ℂ) • (twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹ * cplx S)‖ ≤ 1 / 2 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ0.le]
    calc τ * ‖twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹ * cplx S‖
        ≤ τ * (‖twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹‖ * 1) :=
          mul_le_mul_of_nonneg_left ((Matrix.l2_opNorm_mul _ _).trans
            (mul_le_mul_of_nonneg_left hSn (norm_nonneg _))) hτ0.le
      _ ≤ 1 / 2 := by rw [mul_one]; exact htw
  have hpb : IsPositiveBranch H S s E g :=
    ⟨by linarith only [hτ0, hτdef], ⟨hU, htr⟩, hSim, (QD.Lib.ContinuationInverses.isUnit_one_sub_and_norm_le hτX (by norm_num)).1⟩
  have hXc : τ * (((2 * ρ * W ^ 35) * (2 * W ^ 35) + W ^ 35 * (2 * ρ * W ^ 35)) * (54 * (Cpr * q * J) ^ 2)) ≤
      W ^ 127 / √J := by
    have e : τ * (((2 * ρ * W ^ 35) * (2 * W ^ 35) + W ^ 35 * (2 * ρ * W ^ 35)) * (54 * (Cpr * q * J) ^ 2)) =
        324 * ρ * W ^ 70 * (τ * (Cpr * q * J) ^ 2) := by ring
    rw [e, hτL2]
    calc 324 * ρ * W ^ 70 * (Cpr * q) ^ 2 ≤ 324 * (W ^ 54 / √J) * W ^ 70 * W ^ 2 := by gcongr
      _ = 324 * W ^ 126 / √J := by ring
      _ ≤ W ^ 127 / √J := div_le_div_of_nonneg_right (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 126) hsJ.le
  have hsum2 : W ^ 127 / √J + W ^ 53 / √J ≤ W ^ 128 / √J := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hsJ.le
    have h1 : W ^ 53 ≤ W ^ 127 := hpw 53 127 (by norm_num)
    have h2 : 2 * W ^ 127 ≤ W ^ 128 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 127
    linarith only [h1, h2]
  refine ⟨hpb, hblk, hIm, ?_, ?_, ?_, ?_⟩
  · have hsplit := sqrt_sum_le_add
      (a := fun x => ‖block ((shiftedArg H S s E g)⁻¹ - (shiftedArg H S s E gt)⁻¹) x x‖)
      (b := fun x => ‖block ((shiftedArg H S s E gt)⁻¹ - shiftedResolvent (H - V) S s E gt) x x‖)
      (c := fun x => ‖block (shiftedResolvent H S s E g) x x - block (shiftedResolvent (H - V) S s E gt) x x‖)
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      (fun x => by
        simp only [block_sub]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _)
    refine hsplit.trans ?_
    have hdd' : 2 * (W ^ 35) ^ 2 * (54 * (Cpr * q * J) ^ 2) * (τ * (2 * (W ^ 16 * √J))) ≤ W ^ 90 * √J := by
      calc 2 * (W ^ 35) ^ 2 * (54 * (Cpr * q * J) ^ 2) * (τ * (2 * (W ^ 16 * √J)))
          = 216 * W ^ 86 * (τ * (Cpr * q * J) ^ 2) * √J := by ring
        _ = 216 * W ^ 86 * (Cpr * q) ^ 2 * √J := by rw [hτL2]
        _ ≤ 216 * W ^ 86 * W ^ 2 * √J := by gcongr
        _ = 216 * W ^ 88 * √J := by ring
        _ ≤ W ^ 89 * √J := mul_le_mul_of_nonneg_right (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 88) hsJ.le
        _ ≤ W ^ 90 * √J := mul_le_mul_of_nonneg_right (hpw 89 90 (by norm_num)) hsJ.le
    have h1 : W ^ 16 ≤ W ^ 90 := hpw 16 90 (by norm_num)
    have h2 : 2 * W ^ 90 ≤ W ^ 91 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 90
    have h3 : W ^ 90 * √J + W ^ 16 * √J ≤ W ^ 91 * √J := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [h1, h2]) hsJ.le
    exact (add_le_add (hdd.trans hdd') hFix).trans h3
  · have hc := twoRes_pair_close hC hq hJ0 hL (by positivity : (0 : ℝ) ≤ 2 * ρ * W ^ 35)
      (by positivity : (0 : ℝ) ≤ W ^ 35) (by positivity : (0 : ℝ) ≤ 2 * W ^ 35) hGd
      (by rw [← Matrix.conjTranspose_sub]; exact ProfBound.conjTranspose' hGd) hKG (ProfBound.conjTranspose' hGb)
    have e := norm_add_le
      (twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹ᴴ -
        twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ᴴ)
      (twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ᴴ -
        twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)ᴴ)
    rw [sub_add_sub_cancel] at e
    calc τ * ‖twoRes (shiftedResolvent H S s E g) (shiftedResolvent H S s E g)ᴴ -
          twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)ᴴ‖
        ≤ τ * (‖twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹ᴴ -
            twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ᴴ‖ +
          ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ᴴ -
            twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)ᴴ‖) :=
          mul_le_mul_of_nonneg_left e hτ0.le
      _ ≤ W ^ 127 / √J + W ^ 53 / √J := by
          rw [mul_add]
          exact add_le_add ((mul_le_mul_of_nonneg_left hc hτ0.le).trans hXc) hXdpm
      _ ≤ W ^ 128 / √J := hsum2
  · have hc := twoRes_pair_close hC hq hJ0 hL (by positivity : (0 : ℝ) ≤ 2 * ρ * W ^ 35)
      (by positivity : (0 : ℝ) ≤ W ^ 35) (by positivity : (0 : ℝ) ≤ 2 * W ^ 35) hGd hGd hKG hGb
    have e := norm_add_le
      (twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹ -
        twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹)
      (twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ -
        twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt))
    rw [sub_add_sub_cancel] at e
    calc τ * ‖twoRes (shiftedResolvent H S s E g) (shiftedResolvent H S s E g) -
          twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)‖
        ≤ τ * (‖twoRes (shiftedArg H S s E g)⁻¹ (shiftedArg H S s E g)⁻¹ -
            twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹‖ +
          ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ -
            twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)‖) :=
          mul_le_mul_of_nonneg_left e hτ0.le
      _ ≤ W ^ 127 / √J + W ^ 53 / √J := by
          rw [mul_add]
          exact add_le_add ((mul_le_mul_of_nonneg_left hc hτ0.le).trans hXc) hXdpp
      _ ≤ W ^ 128 / √J := hsum2
  · have hA₀u : IsUnit (H - z0 • 1) := QD.Lib.SchurComplement.isUnit_sub_smul hH hz0
    have hA₀d := QD.Lib.M9RemovalWard.sub_conj_of_hermitian hH z0
    have hg₀ : ‖(H - z0 • 1)⁻¹‖ ≤ z0.im⁻¹ := norm_inv_le_of_ward hA₀u hz0 (fun _ => le_rfl) hA₀d
    have hΥ := norm_sub_arg_le hS0 hSrow hτ0.le hz0E H (by positivity : (0 : ℝ) ≤ W ^ 36) hgB
    have hAd := QD.Lib.ShiftedArg.arg_sub_conj H hH S s (E : ℂ) g
    have hzi2 : z0.im⁻¹ * (τ * (2 + W ^ 36)) ≤ 3 * W ^ 37 := by
      rw [inv_mul_le_iff₀ hz0]
      have h1 : 2 + W ^ 36 ≤ 3 * W ^ 36 := by
        have : (1 : ℝ) ≤ W ^ 36 := one_le_pow₀ hW1
        linarith only [this]
      calc τ * (2 + W ^ 36) ≤ τ * (3 * W ^ 36) := mul_le_mul_of_nonneg_left h1 hτ0.le
        _ = τ / W * (3 * W ^ 37) := by rw [div_mul_eq_mul_div, eq_div_iff hW0.ne']; ring
        _ ≤ z0.im * (3 * W ^ 37) := mul_le_mul_of_nonneg_right hz0lo (by positivity)
    have hK2pos : 0 < z0.im * (1 + z0.im⁻¹ * (τ * (2 + W ^ 36))) ^ 2 := by positivity
    have hK2b : z0.im * (1 + z0.im⁻¹ * (τ * (2 + W ^ 36))) ^ 2 ≤ 2 * τ * (4 * W ^ 37) ^ 2 := by
      have h1 : 1 + z0.im⁻¹ * (τ * (2 + W ^ 36)) ≤ 4 * W ^ 37 := by
        have : (1 : ℝ) ≤ W ^ 37 := one_le_pow₀ hW1
        linarith only [this, hzi2]
      exact mul_le_mul hz0hi (pow_le_pow_left₀ (by positivity) h1 2) (by positivity) (by positivity)
    have ht' : t ≤ 1 / W ^ 200 := by rw [le_div_iff₀ (by positivity)]; exact ht
    have hd : ∀ x, t * (z0.im * (1 + z0.im⁻¹ * (τ * (2 + W ^ 36))) ^ 2) ≤
        (E : ℂ).im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by
      intro x
      have h1 := half_le_mulVec hS0 hSd (v := fun y => (g y).im) hgim0 x
      have h2 := hgim x
      have h3 : 32 / W ^ 126 ≤ (W ^ 36)⁻¹ / 2 := by
        have h64 : 64 * W ^ 36 ≤ W ^ 126 :=
          (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 36).trans (hpw 37 126 (by norm_num))
        rw [inv_eq_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        calc 32 * (W ^ 36 * 2) = 64 * W ^ 36 := by ring
          _ ≤ W ^ 126 := h64
      calc t * (z0.im * (1 + z0.im⁻¹ * (τ * (2 + W ^ 36))) ^ 2)
          ≤ 1 / W ^ 200 * (2 * τ * (4 * W ^ 37) ^ 2) := mul_le_mul ht' hK2b hK2pos.le (by positivity)
        _ = τ * (32 / W ^ 126) := by
          rw [one_div_mul_eq_div, mul_div_assoc', div_eq_div_iff (by positivity) (by positivity)]; ring
        _ ≤ τ * ((W ^ 36)⁻¹ / 2) := mul_le_mul_of_nonneg_left h3 hτ0.le
        _ ≤ τ * (S *ᵥ fun y => (g y).im) x := mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) hτ0.le
        _ = (E : ℂ).im + (1 - s) * (S *ᵥ fun y => (g y).im) x := by simp [hτdef]
    have hrev2 := QD.Lib.M9RemovalWard.reverse_comparison hA₀u hU hz0 (mul_pos ht0 hK2pos) (by positivity)
      hg₀ hA₀d hd hAd hΥ
    have e : t * (z0.im * (1 + z0.im⁻¹ * (τ * (2 + W ^ 36))) ^ 2) /
        (z0.im * (1 + z0.im⁻¹ * (τ * (2 + W ^ 36))) ^ 2) = t := mul_div_cancel_right₀ _ hK2pos.ne'
    rw [e] at hrev2
    exact hrev2

end QD.M9Removal
