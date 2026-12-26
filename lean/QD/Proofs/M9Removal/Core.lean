module

public import QD.Proofs.M9Removal.Finish

/-!
# Removing a correction: the deterministic theorem (Lemma 14.17 and its proof)

All the losses of Steps 1-3 are bounded by powers of one number `W ≥ 10⁴` with `W^{200} ≤ √J`. The positive branch at the fixed
point exists and satisfies (14.28) with these powers, and `Im G ⪰ t Im G⁰` for `t ≤ W^{-200}`.
-/

@[expose] public section

open Finset
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace QD.M9Removal

open QD.Lib.M9RemovalBlocks QD.Lib.M9RemovalWeighted QD.Lib.M9RemovalShift

variable {Λ : Finset (Fin 3 → ℤ)} {M : ℕ}

/-- **The deterministic core of Lemma 14.17.** -/
theorem core (hM : 0 < M) {H V : Matrix (Λ × Fin M) (Λ × Fin M) ℂ} {gt : Λ → ℂ} {S : Matrix Λ Λ ℝ} {s E : ℝ}
    {z0 : ℂ} {A : Finset (Fin 3 → ℤ)} {Cpr q J Cp κ Kt v D₀ W lam θ₀ t : ℝ}
    (hH : H.IsHermitian) (hJ1 : 1 ≤ J) (hτJ : (1 - s) * J ^ 2 = 1)
    (hS0 : ∀ x y, 0 ≤ S x y) (hSd : ∀ x, 1 / 2 ≤ S x x) (hSrow : ∀ x, ∑ y, S x y = 1) (hSn : ‖cplx S‖ ≤ 1)
    (hC : 0 < Cpr) (hq : 40 ≤ q) (hL : 1 ≤ Cpr * q * J) (hLc : Cpr * q ≤ W) (hCp0 : 0 ≤ Cp) (hCp : Cp ≤ W)
    (hprod : ∀ x u y : Fin 3 → ℤ, profile Cpr q J x u * profile Cpr q J u y ≤
      Cp * profile Cpr q J x y * (profile Cpr q J x u + profile Cpr q J u y))
    (hz0lo : (1 - s) / W ≤ z0.im) (hz0hi : z0.im ≤ 2 * (1 - s)) (hz0E : ‖(E : ℂ) - z0‖ ≤ 2 * (1 - s))
    (hκ0 : 0 ≤ κ) (hκ : κ ≤ W) (hG0 : ∀ x y, ‖block (H - z0 • 1)⁻¹ x y‖ ≤ κ)
    (hlam : 1 / W ≤ lam) (hDir : ∀ x, (block (matImPart (H - z0 • 1)⁻¹) x x - ((lam : ℝ) : ℂ) • 1).PosSemidef)
    (hgt : SolvesShifted (H - V) S s E gt) (hD₀ : 0 < D₀) (hD₀W : D₀ ≤ W) (hgtim : ∀ x, D₀⁻¹ ≤ (gt x).im)
    (hKt0 : 0 ≤ Kt) (hKtW : Kt ≤ W)
    (hKt : ∀ x y, ‖block (shiftedResolvent (H - V) S s E gt) x y‖ ≤ Kt * profile Cpr q J x.1 y.1)
    (hVA : ∀ x y : Λ, block V x y ≠ 0 → x.1 ∈ A ∧ y.1 ∈ A)
    (hVr : ∀ x y : Λ, block V x y ≠ 0 → supDist x.1 y.1 ≤ 1) (hv : ‖V‖ ≤ v) (hvW : v ≤ W)
    (hN : (A.card : ℝ) ≤ W) (hNe1 : (1 + 2 * (A.card : ℝ)) ^ ((q + 1) / 2) ≤ W)
    (hNe2 : (A.card : ℝ) ^ ((q + 1) / 2) ≤ W)
    (hθ : (1 - s) * ‖twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)‖ ≤ θ₀)
    (hθ₀ : θ₀ ≤ 1 / 4) (hW : 10 ^ 4 ≤ W) (hJW : W ^ 200 ≤ √J) (ht0 : 0 < t) (ht : t * W ^ 200 ≤ 1) :
    ∃ g, IsPositiveBranch H S s E g ∧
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
  have hJ0 : 0 < J := one_pos.trans_le hJ1
  have hsJ : 0 < √J := Real.sqrt_pos.2 hJ0
  have hsJ2 : √J ^ 2 = J := Real.sq_sqrt hJ0.le
  have hτ0 : 0 < τ := by
    have h : 0 < τ * J ^ 2 := by rw [hτJ]; exact one_pos
    exact (mul_pos_iff_of_pos_right (pow_pos hJ0 2)).1 h
  have hW1 : 1 ≤ W := by linarith
  have hWc : ∀ c : ℝ, c ≤ 10 ^ 4 → c ≤ W := fun c hc => hc.trans hW
  have hW0 : 0 < W := by linarith
  have hpw : ∀ m n : ℕ, m ≤ n → W ^ m ≤ W ^ n := fun m n h => pow_le_pow_right₀ hW1 h
  have hWJ : ∀ k m : ℕ, k + m ≤ 200 → W ^ k / √J ≤ 1 / W ^ m := by
    intro k m hkm
    rw [div_le_div_iff₀ hsJ (by positivity), one_mul, ← pow_add]
    exact (hpw _ _ hkm).trans hJW
  have hP0 : ∀ x y : Fin 3 → ℤ, 0 ≤ profile Cpr q J x y := fun x y =>
    (QD.Lib.M9RemovalProfile.profile_pos (one_pos.trans_le hL) _ _).le
  have hN0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hz0 : 0 < z0.im := (div_pos hτ0 hW0).trans_le hz0lo
  have hgtb : ∀ x, ‖gt x‖ ≤ Kt := fun x => by
    rw [hgt.2 x]
    refine (norm_siteTrace_le _ x).trans ?_
    have := hKt x x
    rwa [QD.Lib.M9RemovalProfile.profile_self, mul_one] at this
  have hυ := norm_sub_arg_le hS0 hSrow hτ0.le hz0E H hKt0 hgtb
  -- the constants of Steps 1 and 2
  have hδ : τ / (2 * W) ≤ τ * D₀⁻¹ / 2 := by
    have : W⁻¹ ≤ D₀⁻¹ := inv_anti₀ hD₀ hD₀W
    have h2 : τ * W⁻¹ ≤ τ * D₀⁻¹ := mul_le_mul_of_nonneg_left this hτ0.le
    rw [mul_comm 2 W, ← div_div, div_eq_mul_inv τ W]
    exact div_le_div_of_nonneg_right h2 (by norm_num)
  have hK1 := K1_le hτ0 hW1 hκ0 hκ hz0lo (by positivity) (by
    have : 2 + Kt ≤ 3 * W := by linarith
    calc τ * (2 + Kt) ≤ τ * (3 * W) := mul_le_mul_of_nonneg_left this hτ0.le
      _ = 3 * W * τ := by ring : τ * (2 + Kt) ≤ 3 * W * τ) hδ
  have hK1' : κ + √(κ / z0.im) * (τ * (2 + Kt)) * (√(2 * (κ / (τ * D₀⁻¹ / 2))) +
      √(κ / z0.im) * (τ * (2 + Kt)) / (τ * D₀⁻¹ / 2)) ≤ W ^ 6 :=
    hK1.trans (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 5)
  have hψb : v + v * ((A.card : ℝ) ^ 2 * W ^ 6) * v ≤ W ^ 11 := by
    have hv0 : 0 ≤ v := (norm_nonneg _).trans hv
    have hA2 : (A.card : ℝ) ^ 2 * W ^ 6 ≤ W ^ 8 := by
      calc (A.card : ℝ) ^ 2 * W ^ 6 ≤ W ^ 2 * W ^ 6 :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hN0 hN 2) (pow_nonneg hW0.le 6)
        _ = W ^ 8 := by ring
    have h1 : v * ((A.card : ℝ) ^ 2 * W ^ 6) * v ≤ W * (W ^ 2 * W ^ 6) * W := by
      calc v * ((A.card : ℝ) ^ 2 * W ^ 6) * v ≤ W * W ^ 8 * W := by gcongr
        _ = W * (W ^ 2 * W ^ 6) * W := by ring
    have h2 : W ≤ W ^ 10 := le_self_pow₀ hW1 (by norm_num)
    have h3 : W * (W ^ 2 * W ^ 6) * W = W ^ 10 := by ring
    have h4 : 2 * W ^ 10 ≤ W ^ 11 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 10
    linarith
  have hNe10 : 0 ≤ (1 + 2 * (A.card : ℝ)) ^ ((q + 1) / 2) := Real.rpow_nonneg (by linarith) _
  have hNe20 : 0 ≤ (A.card : ℝ) ^ ((q + 1) / 2) := Real.rpow_nonneg hN0 _
  have hKψb : W ^ 11 * (1 + 2 * (A.card : ℝ)) ^ ((q + 1) / 2) + (W ^ 11) ^ 2 * ((A.card : ℝ) ^ 2 * (Kt * (A.card : ℝ) ^ ((q + 1) / 2))) ≤ W ^ 27 := by
    have h1 : W ^ 11 * (1 + 2 * (A.card : ℝ)) ^ ((q + 1) / 2) ≤ W ^ 11 * W := mul_le_mul_of_nonneg_left hNe1 (by positivity)
    have h2 : (W ^ 11) ^ 2 * ((A.card : ℝ) ^ 2 * (Kt * (A.card : ℝ) ^ ((q + 1) / 2))) ≤ (W ^ 11) ^ 2 * (W ^ 2 * (W * W)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ hN0 hN 2) (mul_le_mul hKtW hNe2 hNe20 hW0.le)
        (mul_nonneg hKt0 hNe20) (by positivity)) (by positivity)
    have e1 : W ^ 11 * W = W ^ 12 := by ring
    have e2 : (W ^ 11) ^ 2 * (W ^ 2 * (W * W)) = W ^ 26 := by ring
    have h3 : W ^ 12 ≤ W ^ 26 := hpw 12 26 (by norm_num)
    have h4 : 2 * W ^ 26 ≤ W ^ 27 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 26
    linarith
  have hKGb : Kt + 2 * Cp * (A.card : ℝ) * (2 * Cp * (A.card : ℝ) * Kt * W ^ 27) * Kt ≤ W ^ 35 := by
    have h2C : 2 * Cp * (A.card : ℝ) ≤ 2 * W * W := mul_le_mul (by linarith) hN hN0 (by positivity)
    have h2C0 : 0 ≤ 2 * Cp * (A.card : ℝ) := by positivity
    have h1 : 2 * Cp * (A.card : ℝ) * (2 * Cp * (A.card : ℝ) * Kt * W ^ 27) * Kt ≤ 2 * W * W * (2 * W * W * W * W ^ 27) * W :=
      mul_le_mul (mul_le_mul h2C (mul_le_mul_of_nonneg_right (mul_le_mul h2C hKtW hKt0 (by positivity))
        (by positivity)) (by positivity) (by positivity)) hKtW hKt0 (by positivity)
    have e : 2 * W * W * (2 * W * W * W * W ^ 27) * W = 4 * W ^ 33 := by ring
    have h3 : W ≤ W ^ 33 := le_self_pow₀ hW1 (by norm_num)
    have h4 : 5 * W ^ 33 ≤ W ^ 34 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 33
    have h5 := hpw 34 35 (by norm_num)
    linarith
  have h12 := step12 (A := A) (υ := τ * (2 + Kt)) (δ₀ := D₀⁻¹) hH hτ0 hS0 hSd hC hq hJ0 hL hCp0 hprod hz0 hκ0
    hG0 (by positivity) hυ hgt (inv_pos.2 hD₀) hgtim hKt0 hKt hVA hVr hv hK1' hψb hKψb hKGb
  dsimp only at h12
  obtain ⟨hA'u, hKG, -, hdiag, hXpp, hXpm, hrev⟩ := h12
  -- numbers
  have hL0 : 0 ≤ Cpr * q * J := by linarith
  have hLW : Cpr * q * J ≤ W * J := mul_le_mul_of_nonneg_right hLc hJ0.le
  have hLc0 : 0 ≤ Cpr * q := by
    have := mul_pos hC (by linarith : (0 : ℝ) < q)
    exact this.le
  have hτL2 : τ * (Cpr * q * J) ^ 2 = (Cpr * q) ^ 2 := by
    calc τ * (Cpr * q * J) ^ 2 = (Cpr * q) ^ 2 * (τ * J ^ 2) := by ring
      _ = (Cpr * q) ^ 2 := by rw [hτJ, mul_one]
  have hτJ1 : τ * J = 1 / J := by
    rw [eq_div_iff hJ0.ne']
    calc τ * J * J = τ * J ^ 2 := by ring
      _ = 1 := hτJ
  have hJs : √J / J = 1 / √J := by
    rw [div_eq_div_iff hJ0.ne' hsJ.ne', one_mul, Real.mul_self_sqrt hJ0.le]
  have hKt2 : W ^ 11 * Kt * Kt ≤ W ^ 13 := by
    calc W ^ 11 * Kt * Kt ≤ W ^ 11 * W * W := by gcongr
      _ = W ^ 13 := by ring
  have hc4 : (A.card : ℝ) ^ 4 ≤ W ^ 4 := pow_le_pow_left₀ hN0 hN 4
  have h54 : 54 * (Cpr * q * J) ≤ W ^ 2 * J := by
    calc 54 * (Cpr * q * J) ≤ W * (W * J) := mul_le_mul (by linarith) hLW hL0 hW0.le
      _ = W ^ 2 * J := by ring
  have h54' : 54 * (Cpr * q * J) ^ 2 ≤ W ^ 3 * J ^ 2 := by
    calc 54 * (Cpr * q * J) ^ 2 ≤ W * (W * J) ^ 2 :=
          mul_le_mul (by linarith) (pow_le_pow_left₀ hL0 hLW 2) (sq_nonneg _) hW0.le
      _ = W ^ 3 * J ^ 2 := by ring
  -- the fixed shift
  have hF : (W ^ 11 * Kt * Kt) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))) ≤ (W ^ 16 * √J) ^ 2 := by
    calc (W ^ 11 * Kt * Kt) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J)))
        ≤ (W ^ 13) ^ 2 * (W ^ 4 * (W ^ 2 * J)) := by gcongr
      _ = (W ^ 16 * √J) ^ 2 := by rw [mul_pow, hsJ2]; ring
  have hFix : √(∑ x : Λ, ‖block ((shiftedArg H S s E gt)⁻¹ - shiftedResolvent (H - V) S s E gt) x x‖ ^ 2) ≤
      W ^ 16 * √J := by
    rw [Real.sqrt_le_left (by positivity)]
    exact hdiag.trans hF
  have h0 : nrm2 (fun x => siteTrace (shiftedArg H S s E gt)⁻¹ x - gt x) ≤ 2 * (W ^ 16 * √J) / 2 := by
    rw [mul_div_cancel_left₀ _ two_ne_zero]
    refine le_trans (nrm2_le_real fun x => ?_) hFix
    rw [hgt.2 x, ← siteTrace_sub']
    exact norm_siteTrace_le _ x
  have hX : (2 * (W ^ 11 * Kt * Kt) * W ^ 35) ^ 2 * (54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))))
      ≤ (W ^ 53 * (J * √J)) ^ 2 := by
    calc (2 * (W ^ 11 * Kt * Kt) * W ^ 35) ^ 2 * (54 * (Cpr * q * J) ^ 2 * ((A.card : ℝ) ^ 4 * (54 * (Cpr * q * J))))
        ≤ (2 * W ^ 13 * W ^ 35) ^ 2 * (W ^ 3 * J ^ 2 * (W ^ 4 * (W ^ 2 * J))) := by gcongr
      _ = 4 * W ^ 105 * (J ^ 2 * J) := by ring
      _ ≤ W * W ^ 105 * (J ^ 2 * J) := by gcongr; linarith
      _ = (W ^ 53 * (J * √J)) ^ 2 := by rw [mul_pow, mul_pow, hsJ2]; ring
  have hXdpp : τ * ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ -
      twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)‖ ≤ W ^ 53 / √J :=
    tau_mul_le hτJ hJ0 (by positivity) (hXpp.trans hX)
  have hXdpm : τ * ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ᴴ -
      twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt)ᴴ‖ ≤ W ^ 53 / √J :=
    tau_mul_le hτJ hJ0 (by positivity) (hXpm.trans hX)
  have hθ' : τ * ‖twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹‖ ≤ θ₀ + W ^ 53 / √J := by
    have e := norm_add_le (twoRes (shiftedArg H S s E gt)⁻¹ (shiftedArg H S s E gt)⁻¹ -
      twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt))
      (twoRes (shiftedResolvent (H - V) S s E gt) (shiftedResolvent (H - V) S s E gt))
    rw [sub_add_cancel] at e
    have := mul_le_mul_of_nonneg_left e hτ0.le
    rw [mul_add] at this
    linarith
  -- the trial ball
  have hLτr : Cpr * q * J * τ * (2 * (W ^ 16 * √J)) = 2 * (Cpr * q) * W ^ 16 / √J := by
    calc Cpr * q * J * τ * (2 * (W ^ 16 * √J)) = 2 * (Cpr * q) * W ^ 16 * ((τ * J) * √J) := by ring
      _ = 2 * (Cpr * q) * W ^ 16 * (√J / J) := by rw [hτJ1]; ring
      _ = 2 * (Cpr * q) * W ^ 16 / √J := by rw [hJs]; ring
  set ρ := 2 * Cp * (8 * (Cpr * q * J) * τ * (2 * (W ^ 16 * √J))) * W ^ 35 with hρdef
  have hρW : ρ ≤ W ^ 54 / √J := by
    have e : ρ = 32 * Cp * (Cpr * q) * W ^ 51 / √J := by
      rw [hρdef, (by ring : 8 * (Cpr * q * J) * τ * (2 * (W ^ 16 * √J)) =
        8 * (Cpr * q * J * τ * (2 * (W ^ 16 * √J)))), hLτr]
      ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ hsJ.le
    calc 32 * Cp * (Cpr * q) * W ^ 51 ≤ 32 * W * W * W ^ 51 := by gcongr
      _ = 32 * W ^ 53 := by ring
      _ ≤ W ^ 54 := const_mul_pow_le (hWc _ (by norm_num)) hW0.le 53
  have hρ0 : 0 ≤ ρ := by positivity
  have hW54 : W ^ 54 / √J ≤ 1 / W ^ 146 := hWJ 54 146 (by norm_num)
  have hWinv : ∀ n : ℕ, 1 / W ^ (n + 1) ≤ 1 / 8 := fun n => by
    rw [div_le_div_iff₀ (by positivity) (by norm_num), one_mul, one_mul]
    calc (8 : ℝ) ≤ W := by linarith
      _ = W ^ 1 := (pow_one W).symm
      _ ≤ W ^ (n + 1) := hpw 1 (n + 1) (by omega)
  have hρ : ρ ≤ 1 / 2 := by linarith [hWinv 145]
  have hcontr : θ₀ + W ^ 53 / √J + τ * ((2 * ρ * W ^ 35) * (2 * W ^ 35) + W ^ 35 * (2 * ρ * W ^ 35)) *
      (54 * (Cpr * q * J) ^ 2) ≤ 1 / 2 := by
    have e : τ * ((2 * ρ * W ^ 35) * (2 * W ^ 35) + W ^ 35 * (2 * ρ * W ^ 35)) * (54 * (Cpr * q * J) ^ 2) =
        324 * ρ * W ^ 70 * (τ * (Cpr * q * J) ^ 2) := by ring
    rw [e, hτL2]
    have h1 : 324 * ρ * W ^ 70 * (Cpr * q) ^ 2 ≤ 324 * (W ^ 54 / √J) * W ^ 70 * W ^ 2 := by gcongr
    have h2 : 324 * (W ^ 54 / √J) * W ^ 70 * W ^ 2 = 324 * W ^ 126 / √J := by ring
    have h3 : 324 * W ^ 126 / √J ≤ W ^ 127 / √J :=
      div_le_div_of_nonneg_right (const_mul_pow_le (hWc _ (by norm_num)) hW0.le 126) hsJ.le
    have h4 : W ^ 127 / √J ≤ 1 / W ^ 73 := hWJ 127 73 (by norm_num)
    have h5 : W ^ 53 / √J ≤ 1 / W ^ 147 := hWJ 53 147 (by norm_num)
    linarith [hWinv 72, hWinv 146]
  obtain ⟨w, -, hU, htr, hGb, hGd, htw, hdd, -⟩ := step3 (H := H) (gt := gt) (S := S) (s := s) (E := E)
    (KG := W ^ 35) (θ := θ₀ + W ^ 53 / √J) (r := 2 * (W ^ 16 * √J)) hτ0 hSn hC hq hJ0 hL hCp0 hprod hA'u
    (by positivity) hKG (by positivity) h0 hθ' hρ hcontr
  exact ⟨gt + w, finish hM hH hJ0 hτJ hS0 hSd hSrow hSn hC hq hL hLc hz0lo hz0hi hz0E hlam hDir hD₀ hD₀W hKt0 hKtW
    hW hJW ht0 ht hrev hKG hFix hXdpp hXdpm hρ0 hρW hU htr hGb hGd htw hdd⟩

end QD.M9Removal
